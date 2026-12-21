#!/usr/bin/env python3
"""Check the Lean import graph and scan the project sources, excluding comments."""

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(
    r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)\s*$"
)
BAD = re.compile(
    r"\b(?:admit|sorry|sorryAx|axiom|native_decide|implemented_by|unsafe|ofReduceBool|ofReduceNat|skipKernelTC)\b|@\[\s*extern\b|(?m:^\s*(?:run_cmd|run_tac|#eval|#run|#exit)\b)"
)


def erase(s):
    # Nested Lean block comments and line comments. Retain string literals
    # conservatively for the proof-token scan.
    out = []
    depth = 0
    start = 0
    i = 0
    while True:
        j = s.find("/-", i)
        if depth:
            k = s.find("-/", i)
            if k < 0:
                raise ValueError("unclosed Lean block comment")
            if j < 0 or k < j:
                depth -= 1
                i = k + 2
                if not depth:
                    out.append(" " + "\n" * s.count("\n", start, i))
                    start = i
            else:
                depth += 1
                i = j + 2
        else:
            k = s.find("--", i)
            if k < 0 and j < 0:
                out.append(s[start:])
                break
            if k >= 0 and (j < 0 or k < j):
                out.append(s[start:k])
                i = s.find("\n", k)
                if i < 0:
                    break
                start = i
            else:
                out.append(s[start:j])
                start = j
                depth = 1
                i = j + 2
    return "".join(out)


def sources(root=ROOT):
    fs = [root / "Indefinite.lean", *sorted((root / "Indefinite").glob("*.lean"))]
    if set(fs) != {root / "Indefinite.lean", *(root / "Indefinite").rglob("*.lean")}:
        raise ValueError("Unexpected project module layout")
    records = {}
    bad = []
    for f in fs:
        if f.is_symlink() or not f.is_file():
            raise ValueError(str(f))
        rel = f.relative_to(root).as_posix()
        b = f.read_bytes()
        s = b.decode("utf-8-sig")
        c = erase(s)
        name = rel[:-5].replace("/", ".")
        for m in BAD.finditer(c):
            bad.append([rel, c.count("\n", 0, m.start()) + 1, m.group(0)])
        imports = IMPORT.findall(c)
        relevant = sorted(set(x for x in imports if x.split(".")[0] == "Indefinite"))
        records[name] = dict(
            path=rel,
            lines=len(s.splitlines()),
            bytes=len(b),
            sha256=hashlib.sha256(b).hexdigest(),
            imports=relevant,
        )
    for n, row in records.items():
        if set(row["imports"]) - set(records):
            raise ValueError("Missing import in " + n)
    if set(records["Indefinite"]["imports"]) != set(records) - {"Indefinite"}:
        raise ValueError("Incomplete project root")
    print(
        f"PROJECT {len(records)} MODULES {sum(r['lines'] for r in records.values())} LINES PROHIBITED {len(bad)}",
        flush=True,
    )
    if bad:
        raise ValueError(str(bad[:50]))
    return records


if __name__ == "__main__":
    rows = sources()
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(
            json.dumps(rows, indent=2, sort_keys=True) + "\n", encoding="utf8"
        )
