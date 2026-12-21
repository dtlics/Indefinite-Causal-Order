#!/usr/bin/env python3
"""Compile and recheck the proof package. Python 3.10+, Lean 4.30.0, Mathlib v4.30.0."""

import argparse
import collections
import hashlib
import json
import os
import re
import subprocess as sp
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import build_vendor as vendor
from scan import sources

ROOT = TOOLS.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def write(p, value):
    p.parent.mkdir(exist_ok=True, parents=True)
    p.write_text(
        json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
        encoding="utf8",
    )


def fail(message):
    raise RuntimeError(message)


def lines(p):
    with p.open(encoding="utf8") as f:
        for row in f:
            if row.strip():
                yield json.loads(row)


def invoke(cmd, env, log, require=True):
    start = time.monotonic()
    log.parent.mkdir(exist_ok=True, parents=True)
    with log.open("w", encoding="utf8") as dest:
        r = sp.run(cmd, env=env, stdout=dest, stderr=sp.STDOUT, cwd=ROOT)
    text = log.read_text(encoding="utf8", errors="replace")
    ok = r.returncode == 0 and not re.search(
        r"\buses .?sorry\b|:\s+error(?:[:(])|declaration has metavariables|PANIC|lean_panic_fn",
        text,
    )
    if not ok and require:
        print(text[-2200:], flush=True)
        fail("Failed " + str(log))
    return ok, round(time.monotonic() - start, 3)


def compile_all(a, env, records, logs):
    graph = {k: set(v["imports"]) for k, v in records.items()}
    order = vendor.order(records, graph)
    done, pending, active, errors = {}, set(records), {}, []
    used = 0

    def compile_one(n, cpu):
        p = ROOT / records[n]["path"]
        obj = a.out / (n.replace(".", "/") + ".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        cmd = [
            a.lean,
            "-j" + str(cpu),
            "-s65536",
            "-R",
            str(ROOT),
            "-o",
            str(obj),
            "-i",
            str(obj.with_suffix(".ilean")),
            str(p),
        ]
        ok, duration = invoke(cmd, env, logs / (n + ".log"), False)
        return dict(
            ok=ok and obj.exists(),
            seconds=duration,
            cpu=cpu,
            source=records[n]["sha256"],
            object=vendor.fingerprint(obj) if ok and obj.exists() else None,
        )

    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while active or pending:
            ready = [n for n in order if n in pending and graph[n] <= done.keys()]
            while ready and used < a.jobs:
                n = ready.pop(0)
                size = records[n]["bytes"]
                cpu = min(
                    a.jobs - used,
                    10
                    if size >= 750000
                    else 6
                    if size >= 200000
                    else 4
                    if size >= 65000
                    else 2
                    if size >= 16000
                    else 1,
                )
                used += cpu
                pending.remove(n)
                active[pool.submit(compile_one, n, cpu)] = (n, cpu)
            if not active:
                break
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                n, cpu = active.pop(task)
                used -= cpu
                result = task.result()
                if result["ok"]:
                    done[n] = result
                else:
                    errors.append(n)
                print(
                    f"[{len(done) + len(errors)}/{len(records)}] {n} {'ok' if result['ok'] else 'FAILED'} {result['seconds']}s -j{cpu}",
                    flush=True,
                )
    write(logs.parent / "objects.json", done)
    if errors or pending:
        fail("Build errors " + str(errors) + " blocked " + str(sorted(pending)))


def check_reports(dest, records):
    def log(name):
        return (dest / "checks" / (name + ".log")).read_text(encoding="utf8")

    results = {}

    def named_report(stem):
        expected = re.findall(
            r"^#print axioms (\S+)\s*$",
            (ROOT / "Checks" / (stem + ".lean")).read_text(encoding="utf-8-sig"),
            re.M,
        )
        reports = {}
        # Lean wraps the axiom list of a long declaration over several lines.
        report_text = re.sub(r",\r?\n[ \t]+", ", ", log(stem))
        for row in report_text.splitlines():
            m = re.match(r"^'(.+)' depends on axioms: \[(.*)\]$", row)
            z = re.match(r"^'(.+)' does not depend on any axioms", row)
            if m:
                reports[m[1]] = [v.strip() for v in m[2].split(",") if v.strip()]
            if z:
                reports[z[1]] = []
        if (
            not expected
            or set(reports) != set(expected)
            or len(expected) != len(reports)
        ):
            fail(
                "Missing or unexpected named outputs in "
                + stem
                + " "
                + str(set(reports) ^ set(expected))
            )
        if any(set(value) - ALLOWED for value in reports.values()):
            fail("Unexpected named axiom in " + stem)
        return reports

    # These are graph checks over elaborated Lean declarations, including proof terms.
    # The correspondence between a mathematical statement and a Lean type
    # remains a reviewed judgment.
    details = {}
    for file, counts in [("Alignment", (86, 12, 19, 13)), ("Paths", (240, 99, 41, 37))]:
        output = log(file)
        summary = "TOTAL transfer_direct=0 transfer_type_or_data=0 public_defs_affected=0 transfer_proof_only=0 finite_carrier_in_haar=0 failed_positive_controls=0 failed_exclusions=0"
        if summary not in output.splitlines():
            fail("Missing dependency check summary in " + file)
        rows = output.splitlines()
        actual = tuple(
            sum(row.startswith(tag) for row in rows)
            for tag in ["CONTROL ", "EXCLUSION ", "ENDPOINT ", "HAAR "]
        )
        if actual != counts:
            fail("Unexpected dependency check inventory " + file + " " + str(actual))
        if any("present=true" not in row for row in rows if row.startswith("CONTROL ")):
            fail("Missing required path in " + file)
        if any(
            "absent=true" not in row for row in rows if row.startswith("EXCLUSION ")
        ):
            fail("Forbidden dependency in " + file)
        if any(
            "finite_carrier_type_or_data=false" not in row
            for row in rows
            if row.startswith("HAAR ")
        ):
            fail("Finite data in Haar endpoint " + file)
        if (
            file == "Paths"
            and "CONTROL_IDENTITY target=.zero,.bot rotations=both selectors=mark,first,second weights=sampled,short-list"
            not in rows
        ):
            fail("Missing projection identity")
        details[file] = {
            "required": actual[0],
            "excluded": actual[1],
            "endpoints": actual[2],
            "haar": actual[3],
            "script": vendor.fingerprint(ROOT / "Checks" / (file + ".lean")),
        }
    proof = log("Lineage").splitlines()
    if "LINEAGE required=66 excluded=30 failures=0" not in proof:
        fail("Missing proof-path summary")
    if (
        sum(row.startswith("REQUIRED ") and "present=true" in row for row in proof)
        != 66
    ):
        fail("Missing proof dependency")
    if sum(row.startswith("EXCLUDED ") and "absent=true" in row for row in proof) != 30:
        fail("Unexpected proof dependency")
    details["Lineage"] = dict(
        required=66,
        excluded=30,
        script=vendor.fingerprint(ROOT / "Checks/Lineage.lean"),
    )
    results["dependencies"] = details
    reports = named_report("Audit")
    if len(reports) != 646:
        fail("Expected 646 named project statements")
    results["helperReports"] = {
        stem: named_report(stem) for stem in ["NonVacuous", "PathZero"]
    }
    results["named"] = len(reports)
    write(dest / "named.json", reports)
    results["helperFiles"] = {
        stem: vendor.fingerprint(ROOT / "Checks" / (stem + ".lean"))
        for stem in results["helperReports"]
    }
    permod = {
        n: (int(k), int(t))
        for n, k, t in re.findall(
            r"^MODULE (\S+) CONSTANTS (\d+) THEOREMS (\d+)", log("AllChecked"), re.M
        )
    }
    if set(permod) != set(records):
        fail("Missing or extra modules " + str(set(permod) ^ set(records)))
    summary = re.search(
        r"ALL_MODULES (\d+) CONSTANTS (\d+) THEOREMS (\d+) VIOLATIONS (\d+)",
        log("AllChecked"),
    )
    if not summary or int(summary[4]):
        fail("Missing or failed axiom census")
    seen = set()
    thms = set()
    counts = collections.Counter()
    tc = collections.Counter()
    union = set()
    for row in lines(dest / "axioms.jsonl"):
        n = row["name"]
        seen.add(n)
        m = row["module"]
        counts[m] += 1
        union.update(row["axioms"])
        if n in reports and set(row["axioms"]) != set(reports[n]):
            fail("Named axiom discrepancy " + n)
        if row["theorem"]:
            thms.add(n)
            tc[m] += 1
    if union - ALLOWED or not thms:
        fail("Invalid axiom union or empty theorem census")
    if set(reports) - seen:
        fail("Missing inventoried names " + str(set(reports) - seen))
    if any(permod[m] != (counts[m], tc[m]) for m in permod):
        fail("Module count discrepancy")
    if tuple(map(int, summary.groups())) != (
        len(records),
        sum(counts.values()),
        sum(tc.values()),
        0,
    ):
        fail("Axiom audit totals differ")
    if f"DISTINCT_CONSTANTS {len(seen)} DISTINCT_THEOREMS {len(thms)}" not in log(
        "AllChecked"
    ):
        fail("Distinct declarations differ")
    whole = re.search(
        r"AXIOM-AUDIT: (\d+) constants .*constants using other axioms: (\d+)",
        log("AxiomsAll"),
    )
    if not whole or int(whole[2]) or "AXIOM-AUDIT BAD" in log("AxiomsAll"):
        fail("Environment audit failed")
    results.update(
        modules=len(records),
        sourceLines=sum(v["lines"] for v in records.values()),
        moduleEntries=sum(counts.values()),
        theoremEntries=sum(tc.values()),
        constants=len(seen),
        theorems=len(thms),
        environmentNames=int(whole[1]),
        allowed=sorted(union),
        violations=0,
    )
    types = {}
    public = 0
    for r in lines(dest / "types.jsonl"):
        public += 1
        types[(r["module"], r["name"])] = r
    if not public or f"PUBLIC_CONSTANTS {public} " not in log("TypesChecked"):
        fail("Type inventory mismatch")
    results["publicRows"] = public
    results["publicNames"] = len({n for _, n in types})

    def digest(text):
        return hashlib.sha256(text.encode("utf8")).hexdigest()

    manifest = vendor.read(ROOT / "audit/statements.json")
    claims = manifest["statements"]
    if [item["n"] for item in claims] != list(range(1, 22)) or len(
        {item["label"] for item in claims}
    ) != 21:
        fail("Expected 21 distinct numbered manuscript statements")
    names = set()
    matches = 0
    for claim in claims:
        if not claim["refs"]:
            fail("No Lean references " + claim["label"])
        for ref in claim["refs"]:
            key = ("Indefinite." + ref["file"], ref["decl"])
            if key not in types or key[1] not in reports:
                fail("No type or axiom record " + str(key))
            row = types[key]
            if row["line"] is None or row["end"] is None:
                fail("No source range " + key[1])
            for field in ["kind", "type", "typeHash", "bodyHash", "line", "end"]:
                if ref[field] != row[field]:
                    fail("Statement mismatch for " + ref["decl"] + " (" + field + ")")
            source = (
                (ROOT / records[key[0]]["path"])
                .read_text(encoding="utf-8-sig")
                .splitlines()
            )
            excerpt = "\n".join(source[row["line"] - 1 : row["end"]])
            if ref["decl"].split(".")[-1] not in excerpt:
                fail("Source range mismatch " + ref["decl"])
            if ref["sourceSha256"] != digest(excerpt):
                fail("Source digest differs " + ref["decl"])
            if set(ref["axioms"]) != set(reports[key[1]]):
                fail("Axioms differ " + ref["decl"])
            names.add(ref["decl"])
            matches += 1
    if (matches, len(names)) != (531, 522):
        fail("Unexpected number of map references")
    results.update(manuscript=len(claims), matched=matches, mappedNames=len(names))
    return results


def checks(a, env, records):
    dest = a.logs
    d = dest / "checks"
    d.mkdir(exist_ok=True, parents=True)
    files = [
        "tools/TypesChecked",
        "tools/Signatures",
        "Checks/Paths",
        "Checks/Lineage",
        "Checks/AllChecked",
        "Checks/AxiomsAll",
        "Checks/Audit",
        "Checks/NonVacuous",
        "Checks/PathZero",
        "Checks/Alignment",
    ]
    env = dict(
        env,
        TYPES_OUT=str(dest / "types.jsonl"),
        AXIOMS_OUT=str(dest / "axioms.jsonl"),
        SIGS_OUT=str(dest / "sigs-final.txt"),
    )

    def check_one(stem):
        log = d / (stem.split("/")[-1] + ".log")
        _, elapsed = invoke(
            [a.lean, "-j1", "-s65536", "-R", str(ROOT), str(ROOT / (stem + ".lean"))],
            env,
            log,
        )
        print("CHECK", stem, "ok", elapsed, flush=True)

    with ThreadPoolExecutor(max_workers=min(a.jobs, len(files))) as pool:
        list(pool.map(check_one, files))
    results = check_reports(dest, records)
    from sigdiff import compare

    results["interfaces"] = compare(
        ROOT / "audit/interfaces.txt", dest / "sigs-final.txt"
    )
    write(dest / "summary.json", results)
    print(json.dumps(results, ensure_ascii=False), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=os.environ.get("LEANBIN", "lean"))
    ap.add_argument(
        "--mathlib-root", type=Path, default=ROOT / ".lake/packages/mathlib"
    )
    ap.add_argument("--out", type=Path, default=ROOT / ".build/proof")
    ap.add_argument("--vendor-out", type=Path, default=ROOT / ".build/vendor")
    ap.add_argument("--logs", type=Path, default=ROOT / ".build/verification")
    ap.add_argument(
        "--jobs", type=int, default=int(os.environ.get("SLURM_CPUS_PER_TASK", 1))
    )
    ap.add_argument(
        "--prebuilt-vendor",
        action="store_true",
        help="Use an existing complete vendor compilation at --vendor-out.",
    )
    ap.add_argument(
        "--audit-only",
        action="store_true",
        help="Audit a completed project build at --out with the selected library path.",
    )
    ap.add_argument(
        "--skip-replay",
        action="store_true",
        help="For running kernel replay as a separate batch.",
    )
    a = ap.parse_args()
    for var in ["out", "vendor_out", "logs", "mathlib_root"]:
        setattr(a, var, getattr(a, var).resolve())
    if a.jobs < 1 or a.jobs > int(os.environ.get("SLURM_CPUS_PER_TASK", a.jobs)):
        fail("Invalid CPU allocation")
    records = sources()
    a.logs.mkdir(exist_ok=True, parents=True)
    write(a.logs / "sources.json", records)
    _, _, prov = vendor.closure()
    paths = [a.vendor_out] + vendor.search_paths(a.mathlib_root, prov)
    if not a.prebuilt_vendor:
        cmd = [
            sys.executable,
            "-u",
            "-I",
            "-X",
            "utf8",
            str(TOOLS / "build_vendor.py"),
            "--out",
            str(a.vendor_out),
            "--mathlib-root",
            str(a.mathlib_root),
            "--lean",
            a.lean,
            "--jobs",
            str(a.jobs),
        ]
        sp.run(cmd, check=True, cwd=ROOT)
    for n in vendor.read(ROOT / "vendor/dependencies.json")["modules"]:
        if not (a.vendor_out / (n.replace(".", "/") + ".olean")).is_file():
            fail("Missing dependency " + n)
    env = dict(
        os.environ,
        LEANBIN=a.lean,
        OUT=str(a.out),
        LEAN_PATH=os.pathsep.join(map(str, [a.out] + paths)),
    )
    version = sp.check_output(
        [a.lean, "--version"], env=env, cwd=ROOT, encoding="utf8"
    ).strip()
    print("COMPILER", version, flush=True)
    if "version 4.30.0," not in version:
        fail("Expected Lean 4.30.0")
    if not a.audit_only:
        if a.out.exists() and any(a.out.iterdir()):
            fail("Choose a new, empty --out directory.")
        a.out.mkdir(parents=True, exist_ok=True)
        compile_all(a, env, records, a.logs / "build")
    for n in records:
        if not (a.out / (n.replace(".", "/") + ".olean")).is_file():
            fail("Missing object " + n)
    checks(a, env, records)
    if not a.skip_replay:
        cmd = [
            sys.executable,
            "-u",
            "-I",
            "-X",
            "utf8",
            str(TOOLS / "replay.py"),
            "--jobs",
            str(a.jobs),
            "--logdir",
            str(a.logs / "replay"),
        ]
        sp.run(cmd, env=env, cwd=ROOT, check=True)
        summary = vendor.read(a.logs / "replay.json")
        if sorted(records) != summary["checked"] or set(summary["entries"]) != set(
            records
        ):
            fail("Incomplete replay coverage")
        if sources() != records:
            fail("Project sources changed during verification")
        for n, row in summary["entries"].items():
            if (
                row["source"] != records[n]["sha256"]
                or row["imports"] != records[n]["imports"]
            ):
                fail("Source record differs " + n)
        print("VERIFICATION COMPLETE", flush=True)
    else:
        print("AUDITS COMPLETE. Kernel replay must be checked separately.", flush=True)


if __name__ == "__main__":
    main()
