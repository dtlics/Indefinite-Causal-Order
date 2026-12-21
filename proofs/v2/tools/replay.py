#!/usr/bin/env python3
"""Recheck compiled declarations using LeanChecker in a clean process for each module.

Run in the project directory after building into OUT, the first directory on LEAN_PATH.
Persist one record per module. --resume reuses only records with identical source,
object, transitive project imports, replay driver, search path and compiler version.
--available allows verification during an ongoing build. A final invocation without
that flag must pass before considering a tree complete.
"""

import argparse
import concurrent.futures as cf
import functools
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fp(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--available", action="store_true")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--logdir", type=Path, default=Path(".build/verification/replay"))
    ap.add_argument("--only", nargs="+")
    a = ap.parse_args()
    out = Path(os.environ["OUT"]).resolve()
    if out != Path(os.environ["LEAN_PATH"].split(os.pathsep)[0]).resolve():
        raise SystemExit("LEAN_PATH must start with the project build output.")
    lean = os.environ.get("LEANBIN", "lean")
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    driver = Path("tools/ReplayOne.lean")
    config = dict(
        lean=version,
        path=os.environ["LEAN_PATH"],
        driver=fp(driver),
        runner=fp(__file__),
    )
    config_hash = sha(canonical(config).encode())
    print("CHECKER", canonical(config), flush=True)
    log = a.logdir
    log.mkdir(exist_ok=True, parents=True)
    names = {"Indefinite." + p.stem: p for p in Path("Indefinite").glob("*.lean")}
    names["Indefinite"] = Path("Indefinite.lean")
    imports = {}
    entries = {}
    for n, p in names.items():
        obj = out / (n.replace(".", "/") + ".olean")
        src = p.read_bytes()
        imports[n] = sorted(
            set(
                re.findall(
                    r"(?m)^import\s+(Indefinite(?:\.[\w]+)?)\s*$",
                    src.decode("utf-8-sig"),
                )
            )
        )
        if not obj.is_file() or (a.available and time.time() - obj.stat().st_mtime < 3):
            continue
        pieces = {
            ext: fp(Path(str(obj) + ext))
            for ext in ["", ".server", ".private"]
            if Path(str(obj) + ext).is_file()
        }
        entries[n] = dict(
            module=n,
            source=sha(src),
            object=pieces[""],
            parts=pieces,
            imports=imports[n],
        )
    if not a.available and set(entries) != set(names):
        raise SystemExit(
            "Absent build products " + str(sorted(set(names) - set(entries)))
        )
    if not a.available and set(imports["Indefinite"]) != set(names) - {"Indefinite"}:
        raise SystemExit("Root must directly import every project module.")

    @functools.lru_cache(None)
    def digest(n):
        if n not in entries:
            return None
        deps = {m: digest(m) for m in imports[n]}
        if any(v is None for v in deps.values()):
            return None
        x = entries[n]
        x["closure"] = sha(canonical([config_hash, x.copy(), deps]).encode())
        return x["closure"]

    targets = [n for n in names if digest(n) and (a.only is None or n in a.only)]
    if not targets:
        raise SystemExit("No eligible modules.")
    if a.only and set(a.only) != set(targets):
        raise SystemExit("Requested target missing")
    targets.sort(key=lambda n: -names[n].stat().st_size)
    tasks = []
    ok = []
    for n in targets:
        record = log / (n + ".json")
        if a.resume and record.is_file():
            old = json.loads(record.read_text())
            if (
                old.get("entry") == entries[n]
                and old.get("outcome") == "ok"
                and old.get("config") == config
                and ("CHECKED " + n) in old.get("log", "").splitlines()
            ):
                ok.append(n)
                continue
        tasks.append(n)
    print(
        f"TARGETS {len(targets)} CACHED {len(ok)} NEW {len(tasks)} NAMES {len(names)}",
        flush=True,
    )

    def replay(n):
        start = time.monotonic()
        env = dict(os.environ, INDEFINITE_TARGET=n)
        r = subprocess.run(
            [lean, "-j1", "-s65536", "-R", ".", str(driver)],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf8",
            errors="replace",
        )
        good = (
            r.returncode == 0
            and not re.search(
                r"PANIC|lean_panic_fn|declaration has metavariables|uses .?sorry\b",
                r.stdout,
            )
            and ("CHECKED " + n) in r.stdout.splitlines()
            and ("REPLAY " + n) in r.stdout.splitlines()
        )
        row = dict(
            entry=entries[n],
            config=config,
            seconds=round(time.monotonic() - start, 2),
            exit=r.returncode,
            log=r.stdout,
            outcome="ok" if good else "failed",
        )
        target = log / (n + ".json")
        tmp = target.with_suffix(".partial")
        tmp.write_text(canonical(row) + "\n", encoding="utf8")
        tmp.replace(target)
        return row

    bad = []
    with cf.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as pool:
        todo = {pool.submit(replay, n): n for n in tasks}
        for f in cf.as_completed(todo):
            row = f.result()
            n = todo[f]
            if row["outcome"] == "ok":
                ok.append(n)
            else:
                bad.append(n)
                print(row["log"][-2500:], flush=True)
            print(
                f"{len(ok) + len(bad)}/{len(targets)} {n} {row['outcome']} {row['seconds']}s",
                flush=True,
            )
    print(f"REPLAYED {len(ok)} ERRORS {len(bad)} TOTAL {len(names)}", flush=True)
    if bad:
        raise SystemExit("failed " + str(bad))
    if not a.available and not a.only:
        (log.parent / "replay.json").write_text(
            canonical(dict(config=config, entries=entries, checked=sorted(ok))) + "\n",
            encoding="utf-8",
        )


if __name__ == "__main__":
    main()
