#!/usr/bin/env python3
"""Compare public module, kind, type and definition body hashes with the baseline."""

import sys


def parse(path):
    decls = {}
    with open(path, encoding="utf-8") as fh:
        lines = fh.read().split("\n")
    i = 0
    while i < len(lines):
        head = lines[i]
        if not head.strip():
            i += 1
            continue
        ty = lines[i + 1].strip() if i + 1 < len(lines) else ""
        parts = [p.strip() for p in head.split(" | ")]
        name, kind, module = parts[0], parts[1], parts[2]
        body = parts[3] if len(parts) > 3 else ""
        if name in decls:
            raise ValueError("Duplicate entry " + name)
        decls[name] = (kind, module, body, ty)
        i += 2
    return decls


def compare(baseline, observed):
    before, after = parse(baseline), parse(observed)
    if not before:
        raise ValueError("Empty signature baseline")
    mismatches = [n for n, x in before.items() if after.get(n) != x]
    if mismatches:
        raise ValueError("Missing or changed signatures: " + str(mismatches))
    print("MATCHED INTERFACES", len(before), flush=True)
    return len(before)


if __name__ == "__main__":
    compare(*sys.argv[1:])
