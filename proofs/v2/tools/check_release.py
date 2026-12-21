#!/usr/bin/env python3
"""Inspect the distributed v2.0 source and verification record without invoking Lean.

Optionally cross-check an independent full build using --run .build/verification.
"""

import argparse
import collections
import re
import shutil
import sys
import tempfile
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from build_vendor import closure, fingerprint, order, read
from replay import canonical, sha
from scan import IMPORT, erase, sources
from sigdiff import compare, parse
from verify import check_reports

ROOT = TOOLS.parent
AUDIT = ROOT / "audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEX = r"[0-9a-f]{64}"


def require(ok, message):
    if not ok:
        raise SystemExit("Check failed: " + message)


def text(p):
    return p.read_text(encoding="utf-8-sig")


def integrity():
    manifest = ROOT / "SHA256SUMS"
    expected = {}
    for line in text(manifest).splitlines():
        m = re.fullmatch("(" + HEX + ")  (.+)", line)
        require(m is not None and m[2] not in expected, "checksum format or duplicate")
        expected[m[2]] = m[1]
    actual = set()
    for folder in ("Indefinite", "Checks", "tools", "vendor", "audit"):
        for p in (ROOT / folder).rglob("*"):
            if "__pycache__" in p.parts or p.suffix == ".pyc":
                continue
            require(not p.is_symlink(), str(p) + " is a symlink")
            if p.is_file():
                actual.add(p.relative_to(ROOT).as_posix())
    actual.update(
        p.name
        for p in ROOT.iterdir()
        if p.is_file()
        and (
            p.suffix in {".md", ".lean", ".toml", ".json"} or p.name == "lean-toolchain"
        )
    )
    require(
        actual == set(expected),
        "release file inventory " + str(sorted(actual ^ set(expected))),
    )
    for rel, digest in expected.items():
        p = ROOT / rel
        require(
            not p.is_symlink()
            and p.resolve().is_relative_to(ROOT)
            and fingerprint(p) == digest,
            "SHA-256 for " + rel,
        )
    print("RELEASE", len(expected), "file digests matched")


def reference_checks(records, vendor, named, summary):
    claims = read(AUDIT / "statements.json")["statements"]
    require(
        [t["n"] for t in claims] == list(range(1, 22))
        and len({t["label"] for t in claims}) == 21,
        "statement numbering",
    )
    paper = re.findall(r"^#check (\S+)$", text(ROOT / "Paper.lean"), re.MULTILINE)
    require(len(paper) == len(set(paper)) == 38, "Lean index")
    guide = text(ROOT / "THEOREMS.md")
    occurrences = 0
    catalogue = {}
    lines = {}

    def source(path):
        if path not in lines:
            lines[path] = text(ROOT / path).splitlines()
        return lines[path]

    for t in claims:
        require(
            t["entry"] in paper
            and t["refs"]
            and re.fullmatch(HEX, t["statementSha256"]),
            "missing entry for " + t["label"],
        )
        require(
            f'id="entry-{t["n"]}"' in guide and "`" + t["label"] + "`" in guide,
            "guide entry for " + t["label"],
        )
        main = False
        for ref in t["refs"]:
            name = ref["decl"]
            if ref["kind"] == "theorem" and name == t["entry"]:
                main = True
            require(
                name in named and set(ref["axioms"]) == set(named[name]),
                "axioms for " + name,
            )
            mod = "Indefinite." + ref["file"]
            require(mod in records, "module for " + name)
            file = records[mod]["path"]
            start, end = ref["line"], ref["end"]
            code = source(file)
            require(1 <= start <= end <= len(code), "range for " + name)
            block = "\n".join(code[start - 1 : end])
            require(
                sha(block.encode()) == ref["sourceSha256"]
                and name.split(".")[-1] in block,
                "excerpt for " + name,
            )
            require(ref["type"] and ref["typeHash"].isdigit(), "type for " + name)
            require(
                "[" + "`" + name + "`" + "](" + file + f"#L{start}-L{end})" in guide,
                "guide link for " + name,
            )
            require(
                catalogue.setdefault(name, ref) == ref,
                "inconsistent repeated name " + name,
            )
            occurrences += 1
        require(main, "missing main theorem in " + t["label"])
    require(set(paper) <= catalogue.keys(), "editor references")
    require(
        (len(claims), occurrences, len(catalogue))
        == (summary["manuscript"], summary["matched"], summary["mappedNames"])
        == (21, 531, 522),
        "statement totals",
    )
    excerpts = read(AUDIT / "library-excerpts.json")
    require(
        len({r["name"] for r in excerpts}) == len(excerpts) == 14, "library excerpts"
    )
    for row in excerpts:
        v = vendor[row["module"]]
        require(
            v["path"] == row["file"] and v["sha256"] == row["fileSha256"],
            "library " + row["module"],
        )
        code = "\n".join(source(v["path"])[row["first"] - 1 : row["last"]])
        require(
            row["code"] == code and sha(code.encode()) == row["sourceSha256"],
            "library excerpt " + row["name"],
        )
        require(
            row["name"].split(".")[-1] in code and 1 <= row["stmt"] <= len(claims),
            "library declaration",
        )
    print(
        "INDEX",
        len(claims),
        "results,",
        occurrences,
        "references,",
        len(catalogue),
        "distinct declarations,",
        len(excerpts),
        "library excerpts",
    )


def recorded_checks(records, vendor):
    summary = read(AUDIT / "verification.json")
    named = read(AUDIT / "named-axioms.json")
    details = read(AUDIT / "modules.json")
    require(
        set(details) == set(records) and summary["modules"] == len(records) == 630,
        "project modules",
    )
    require(
        summary["sourceLines"] == sum(v["lines"] for v in records.values()),
        "source line count",
    )
    for name, row in records.items():
        check = details[name]
        require(
            row["sha256"] == check["source"] and check["replayed"] is True,
            "build or replay for " + name,
        )
        require(
            re.fullmatch(HEX, check["object"])
            and 0 <= check["theorems"] <= check["constants"],
            "compiled record for " + name,
        )
    for key, total in [("constants", "moduleEntries"), ("theorems", "theoremEntries")]:
        require(
            sum(v[key] for v in details.values()) == summary[total],
            "entry count for " + key,
        )
    require(
        summary["environmentNames"] == summary["constants"] == 38368
        and summary["theorems"] == 30658,
        "merged inventory",
    )
    require(
        set(summary["allowed"]) == ALLOWED and summary["violations"] == 0,
        "axiom policy",
    )
    expected = re.findall(
        r"^#print axioms (\S+)\s*$", text(ROOT / "Checks/Audit.lean"), re.MULTILINE
    )
    require(
        set(named) == set(expected)
        and len(expected) == len(named) == summary["named"] == 646,
        "named reports",
    )
    require(all(set(vals) <= ALLOWED for vals in named.values()), "named axiom union")
    require(
        len(parse(AUDIT / "interfaces.txt")) == summary["interfaces"] == 1690,
        "interface baseline",
    )
    required = excluded = 0
    for stem, counts in summary["dependencies"].items():
        require(
            stem in ("Lineage", "Alignment", "Paths")
            and fingerprint(ROOT / "Checks" / (stem + ".lean")) == counts["script"],
            "audit program " + stem,
        )
        rows = text(AUDIT / (stem + ".txt")).splitlines()
        positive = [s for s in rows if s.startswith(("CONTROL ", "REQUIRED "))]
        negative = [s for s in rows if s.startswith(("EXCLUDED ", "EXCLUSION "))]
        require(
            len(positive) == counts["required"]
            and all("present=true" in s for s in positive),
            "required paths " + stem,
        )
        require(
            len(negative) == counts["excluded"]
            and all("absent=true" in s for s in negative),
            "excluded paths " + stem,
        )
        required += len(positive)
        excluded += len(negative)
    require((required, excluded) == (392, 141), "path inventory")
    require(
        sorted(vendor) == text(AUDIT / "library-replay.txt").splitlines(),
        "library replay coverage",
    )
    compiled = read(AUDIT / "library-objects.json")
    require(compiled.keys() == vendor.keys(), "bundled object inventory")
    for n, row in compiled.items():
        base = n.split(".")[-1] + ".olean"
        require(
            row["source"] == vendor[n]["sha256"] and base in row["lake"],
            "library source " + n,
        )
        require(
            row["standalone"] == row["lake"]
            and all(re.fullmatch(HEX, x) for x in row["lake"].values()),
            "library build comparison " + n,
        )
    print(
        "AUDIT",
        summary["theorems"],
        "distinct theorem names,",
        len(named),
        "named checks,",
        required,
        "required and",
        excluded,
        "excluded dependency checks",
    )
    print("REPLAY RECORD", len(records), "project and", len(vendor), "library modules")
    reference_checks(records, vendor, named, summary)
    return summary


def export_hashes():
    """Expected public files, with names interpreted relative to the evidence folder."""
    expected = {}
    for line in text(AUDIT / "evidence.sha256").splitlines():
        match = re.fullmatch("(" + HEX + ")  ([A-Za-z0-9_./-]+)", line)
        require(
            match is not None and match[2] not in expected,
            "evidence manifest format or duplicate",
        )
        name = match[2]
        require(
            all(p not in {"", ".", ".."} for p in name.split("/")),
            "unsafe evidence path",
        )
        expected[name] = match[1]
    return expected


def check_export(run):
    """Compare all exported bytes to the inventory in the selected Git checkout."""
    expected = export_hashes()
    root = run.resolve()
    for name, digest in expected.items():
        p = root / name
        require(
            p.is_file()
            and not p.is_symlink()
            and p.resolve().is_relative_to(root)
            and fingerprint(p) == digest,
            "evidence SHA-256 for " + name,
        )
    print("EVIDENCE", len(expected), "files matched the release checkout")


def compare_run(run, records, baseline, exported=False):
    if exported:
        check_export(run)
    # Object bytes can vary with build options and source locations. Check each
    # replay against the object of that run, and compare the semantic reports.
    # Repeat the audit from the raw logs, without rewriting the supplied run.
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        shutil.copytree(run / "checks", tmp / "checks")
        for filename in ("types.jsonl", "axioms.jsonl"):
            shutil.copyfile(run / filename, tmp / filename)
        rebuilt = check_reports(tmp, records)
        rebuilt["interfaces"] = compare(
            AUDIT / "interfaces.txt", run / "sigs-final.txt"
        )
        require(rebuilt == baseline, "recomputed reports differ")
        require(
            read(tmp / "named.json") == read(AUDIT / "named-axioms.json"),
            "recomputed named axiom sets",
        )
    summary = read(run / "summary.json")
    require(summary == baseline, "new audit summary differs")
    require(
        read(run / "named.json") == read(AUDIT / "named-axioms.json"),
        "new named reports",
    )
    require(read(run / "sources.json") == records, "new source inventory")
    objects = read(run / "objects.json")
    report = read(run / "replay.json")
    cfg = report["config"]
    require(
        cfg["runner"] == fingerprint(TOOLS / "replay.py")
        and cfg["driver"] == fingerprint(TOOLS / "ReplayOne.lean"),
        "replay tools",
    )
    require(
        set(records) == set(objects) == set(report["entries"])
        and report["checked"] == sorted(records),
        "new build or replay coverage",
    )
    require("version 4.30.0," in cfg["lean"], "compiler version")
    if exported:
        # The public export omits the absolute search path. Its original
        # configuration digest still binds every transitive replay record.
        require(
            "path" not in cfg
            and cfg["originalConfigSha256"]
            == text(AUDIT / "replay-config.sha256").strip(),
            "export configuration digest",
        )
        config_hash = cfg["originalConfigSha256"]
        saved = read(AUDIT / "modules.json")
    else:
        require(
            "path" in cfg,
            "expected a complete local build, use --evidence for the release export",
        )
        config_hash = sha(canonical(cfg).encode())
    for n in order(records, {k: set(r["imports"]) for k, r in records.items()}):
        rec = read(run / "replay" / (n + ".json"))
        entry = report["entries"][n]
        require(
            entry == rec["entry"]
            and rec["config"] == cfg
            and rec["exit"] == 0
            and rec["outcome"] == "ok",
            n,
        )
        require(
            {"REPLAY " + n, "CHECKED " + n} <= set(rec["log"].splitlines()),
            "completion markers for " + n,
        )
        require(
            objects[n]["ok"]
            and objects[n]["source"] == entry["source"] == records[n]["sha256"],
            "source for " + n,
        )
        require(
            entry["object"] == entry["parts"][""] == objects[n]["object"],
            "object for " + n,
        )
        require(
            entry["module"] == n and entry["imports"] == records[n]["imports"],
            "dependencies for " + n,
        )
        if exported:
            require(entry["object"] == saved[n]["object"], "released object " + n)
        deps = {k: report["entries"][k]["closure"] for k in entry["imports"]}
        fields = {k: v for k, v in entry.items() if k != "closure"}
        require(
            entry["closure"] == sha(canonical([config_hash, fields, deps]).encode()),
            "closure for " + n,
        )
    print(
        "BUILD",
        len(records),
        "project builds and replays match the source and reports",
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument(
        "--evidence",
        type=Path,
        help="Check the extracted public verification export for this release.",
    )
    mode.add_argument(
        "--run",
        type=Path,
        help="Compare a complete tools/verify.py run in the given verification log directory.",
    )
    args = ap.parse_args()
    integrity()
    records = sources()
    order(records, {k: set(r["imports"]) for k, r in records.items()})
    vendor, graph, _ = closure()
    order(vendor, graph)
    require(
        collections.Counter(k.split(".")[0] for k in vendor) == {"ICO": 189, "QIT": 47},
        "library inventory",
    )
    roots = {
        m
        for row in records.values()
        for m in IMPORT.findall(erase(text(ROOT / row["path"])))
        if m.partition(".")[0] in ("ICO", "QIT")
    }
    require(
        roots == set(read(ROOT / "vendor/dependencies.json")["roots"]),
        "direct library imports",
    )
    payload = {
        "README.md",
        "summary.json",
        "named.json",
        "objects.json",
        "sources.json",
        "types.jsonl",
        "axioms.jsonl",
        "sigs-final.txt",
        "replay.json",
    }
    payload.update("replay/" + n + ".json" for n in records)
    payload.update(
        "checks/" + p.stem + ".log" for p in (ROOT / "Checks").glob("*.lean")
    )
    payload.update({"checks/Signatures.log", "checks/TypesChecked.log"})
    require(set(export_hashes()) == payload, "release evidence inventory")
    summary = recorded_checks(records, vendor)
    if args.run:
        compare_run(args.run, records, summary)
    if args.evidence:
        compare_run(args.evidence, records, summary, exported=True)
    print("PASS. Source and audit records agree. This command does not invoke Lean.")


if __name__ == "__main__":
    main()
