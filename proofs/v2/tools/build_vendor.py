#!/usr/bin/env python3
"""Verify and, optionally, compile the bundled ICO and Lean-QIT sources.

The bundled closure suffices for the project.
For a clean build use a new output directory. The script never removes files.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess as sp
import time
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBS = {"ICO": "vendor/October", "QIT": "vendor/Lean-QIT"}
BUILD = Path(".lake/build/lib/lean")
IMPORT = re.compile(
    r"(?m)^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)\s*$"
)


def read(p):
    return json.loads(p.read_text(encoding="utf-8"))


def fingerprint(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024**2), b""):
            h.update(chunk)
    return h.hexdigest()


def library(n):
    return n.partition(".")[0]


def closure():
    files = ["vendor/dependencies.json"]
    records = {}
    roots = set()
    provenance = read(ROOT / "vendor/provenance.json")
    pins = read(ROOT / "lake-manifest.json")
    if {
        p["name"]: {"rev": p["rev"], "url": p["url"]} for p in pins["packages"]
    } != provenance["packages"]:
        raise SystemExit("Lake dependency pins differ from the source snapshot")
    for name in files:
        p = ROOT / name
        if not p.is_file():
            raise SystemExit("Missing " + name + "")
        doc = read(p)
        if (
            doc["mathlib"] != provenance["packages"]["mathlib"]["rev"]
            or doc["lean"] != provenance["lean"]
        ):
            raise SystemExit("Version mismatch in " + name)
        if records.keys() & doc["modules"].keys():
            raise SystemExit("Duplicate module records")
        records.update(doc["modules"])
        roots.update(doc["roots"])
    graph = {}
    for n, row in records.items():
        rel = LIBS[library(n)] + "/" + n.replace(".", "/") + ".lean"
        if row["path"] != rel or not re.fullmatch(r"(?:QIT|ICO)(?:\.\w+)+", n):
            raise SystemExit("Invalid module path " + n)
        src = ROOT / rel
        if not src.is_file() or src.is_symlink() or fingerprint(src) != row["sha256"]:
            raise SystemExit("Missing or changed source " + rel)
        imports = set(IMPORT.findall(src.read_text(encoding="utf-8-sig")))
        if imports != set(row["imports"]):
            raise SystemExit("Unrecognized imports in " + rel)
        graph[n] = {x for x in imports if library(x) in LIBS}
    seen = set()
    todo = list(roots)
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        if n not in graph:
            raise SystemExit("Unresolved vendor module " + n)
        seen.add(n)
        todo.extend(graph[n])
    if seen != set(graph):
        raise SystemExit("Unreachable vendor modules " + str(set(graph) - seen))
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT / "vendor").rglob("*.lean")}
    if actual != {r["path"] for r in records.values()}:
        raise SystemExit("Unexpected vendor source inventory")
    if (ROOT / "lean-toolchain").read_text(encoding="utf8").strip() != provenance[
        "lean"
    ]:
        raise SystemExit("Toolchain pin differs")
    print(
        "SOURCES",
        len(records),
        dict(Counter(map(library, records))),
        "SHA256 verified",
        flush=True,
    )
    return records, graph, provenance


def order(records, graph):
    rev = defaultdict(set)
    indeg = {n: len(deps) for n, deps in graph.items()}
    for n, deps in graph.items():
        for d in deps:
            rev[d].add(n)
    ready = sorted(n for n, c in indeg.items() if c == 0)
    ordered = []
    while ready:
        n = ready.pop()
        ordered.append(n)
        for y in sorted(rev[n]):
            indeg[y] -= 1
            if indeg[y] == 0:
                ready.append(y)
    if len(ordered) != len(records):
        raise SystemExit("Cycle in vendor imports")
    priority = {}
    for n in reversed(ordered):
        priority[n] = (
            12000 + records[n]["bytes"] + max((priority[y] for y in rev[n]), default=0)
        )
    return sorted(ordered, key=lambda n: (-priority[n], n))


def search_paths(mathlib, provenance):
    # Standalone Mathlib checkouts keep dependencies inside the Mathlib
    # package. A Lake workspace instead keeps them beside the Mathlib package.
    libs = [mathlib / BUILD]
    for n in provenance["packages"]:
        if n == "mathlib":
            continue
        options = [mathlib / ".lake/packages" / n / BUILD, mathlib.parent / n / BUILD]
        path = next((p for p in options if p.is_dir()), None)
        if path is None and n == "Cli":
            # Cli is a command-line dependency. Mathlib may have no compiled Cli
            # modules if they are unused by this import closure.
            continue
        if path is None:
            raise SystemExit(f"Missing prebuilt Mathlib dependency {n}")
        libs.append(path)
    if not libs[0].is_dir():
        raise SystemExit("Expected prebuilt Mathlib at " + str(libs[0]))
    return libs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--verify-only",
        action="store_true",
        help="Check all supplied sources and exit without running Lean.",
    )
    ap.add_argument(
        "--mathlib-root", type=Path, default=ROOT / ".lake/packages/mathlib"
    )
    ap.add_argument("--out", type=Path, default=ROOT / ".build/vendor")
    ap.add_argument("--lean", default=os.environ.get("LEANBIN", "lean"))
    ap.add_argument(
        "--jobs", type=int, default=int(os.environ.get("SLURM_CPUS_PER_TASK", "1"))
    )
    ap.add_argument(
        "--resume",
        action="store_true",
        help="Reuse only matched results from a previous run in this build directory.",
    )
    args = ap.parse_args()
    records, graph, provenance = closure()
    ranked = order(records, graph)
    if args.verify_only:
        return
    if args.jobs < 1:
        raise SystemExit("Choose a positive number of cores")
    if (
        "SLURM_CPUS_PER_TASK" in os.environ
        and int(os.environ["SLURM_CPUS_PER_TASK"]) < args.jobs
    ):
        raise SystemExit("Requested worker count exceeds this Slurm allocation")
    libs = search_paths(args.mathlib_root.resolve(), provenance)
    out = args.out.resolve()
    if out.exists() and any(out.iterdir()) and not args.resume:
        raise SystemExit(
            "Use a fresh --out, or --resume for this project with unchanged Mathlib."
        )
    out.mkdir(exist_ok=True, parents=True)
    logs = out / "vendor-build-logs"
    logs.mkdir(exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out] + libs)
    version = sp.check_output(
        [args.lean, "--version"], env=env, encoding="utf-8"
    ).strip()
    expected = provenance["lean"].split(":v", 1)[1]
    if not re.search(r"\bversion " + re.escape(expected) + r"(?:,|\s)", version):
        raise SystemExit("Expected Lean " + expected + ", found " + version)
    config = {
        "compiler": version,
        "paths": env["LEAN_PATH"],
        "packages": provenance["packages"],
        "runner": fingerprint(Path(__file__)),
    }
    print("COMPILER", version, flush=True)
    print("LEAN_PATH", env["LEAN_PATH"], flush=True)
    done = {}
    pending = set(ranked)
    failed = []
    running = {}
    used = 0
    started = time.monotonic()

    def build(n, cpu):
        src = ROOT / records[n]["path"]
        base = out / n.replace(".", "/")
        base.parent.mkdir(exist_ok=True, parents=True)
        obj = base.with_suffix(".olean")
        metadata = logs / (n + ".json")
        inputs = {
            "config": config,
            "module": n,
            "source": records[n]["sha256"],
            "dependencies": {x: done[x] for x in sorted(graph[n])},
        }

        def artifacts():
            return {
                p.name: fingerprint(p)
                for p in sorted(base.parent.glob(base.name + ".*"))
                if p.is_file()
            }

        if args.resume and metadata.is_file() and obj.is_file():
            row = read(metadata)
            if row.get("inputs") == inputs and row.get("artifacts") == artifacts():
                return "reused", fingerprint(metadata), 0.0
        cmd = [
            args.lean,
            "-j" + str(cpu),
            "-s65536",
            "-R",
            str(ROOT / LIBS[library(n)]),
        ]
        if library(n) == "QIT":
            cmd.append("-DautoImplicit=false")
        cmd += ["-o", str(obj), "-i", str(base.with_suffix(".ilean")), str(src)]
        t = time.monotonic()
        result = sp.run(cmd, env=env, cwd=ROOT, stdout=sp.PIPE, stderr=sp.STDOUT)
        (logs / (n + ".log")).write_bytes(result.stdout)
        secs = round(time.monotonic() - t, 2)
        if (
            result.returncode
            or not obj.is_file()
            or b"declaration uses 'sorry'" in result.stdout
            or fingerprint(src) != inputs["source"]
        ):
            return (
                "failed",
                result.stdout.decode("utf8", errors="replace")[-3500:],
                secs,
            )
        entry = {"inputs": inputs, "artifacts": artifacts()}
        tmp = metadata.with_suffix(".part")
        tmp.write_text(
            json.dumps(entry, sort_keys=True, ensure_ascii=False) + "\n",
            encoding="utf8",
        )
        tmp.replace(metadata)
        return "compiled", fingerprint(metadata), secs

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            candidates = [n for n in ranked if n in pending and graph[n] <= done.keys()]
            while candidates and used < args.jobs:
                n = candidates.pop(0)
                size = records[n]["bytes"]
                cpu = min(
                    args.jobs - used, 4 if size >= 60000 else 2 if size >= 16000 else 1
                )
                if not candidates and size >= 25000:
                    cpu = min(args.jobs - used, 6)
                pending.remove(n)
                running[pool.submit(build, n, cpu)] = (n, cpu)
                used += cpu
            if not running:
                break
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                n, cpu = running.pop(f)
                used -= cpu
                status, value, seconds = f.result()
                if status == "failed":
                    failed.append(n)
                    print(value, flush=True)
                else:
                    done[n] = value
                print(
                    f"[{len(done) + len(failed)}/{len(records)}] {status} {n} {seconds:.2f}s -j{cpu}",
                    flush=True,
                )
    print(
        f"VENDOR OK {len(done)} FAILED {len(failed)} BLOCKED {len(pending)} TIME {time.monotonic() - started:.2f}s",
        flush=True,
    )
    if failed or pending:
        raise SystemExit("Inspect " + str(logs) + " for failures " + str(failed))


if __name__ == "__main__":
    main()
