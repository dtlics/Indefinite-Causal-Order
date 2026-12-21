#!/usr/bin/env python3
"""Build a self-contained explorer from the v2.0 release tree. Python 3.10+."""

import argparse
import hashlib
import json
import re
from functools import lru_cache
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
GITHUB = "https://github.com/dtlics/Indefinite-Causal-Order/blob/"
DEFAULT_REF = "release/v2.0"


def safe_ref(ref):
    """Allow a commit ID or simple, unambiguous ASCII branch and tag names."""
    if (
        len(ref) > 160
        or ".." in ref
        or not all(
            re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", part)
            and not part.lower().endswith((".", ".lock"))
            for part in ref.split("/")
        )
    ):
        raise argparse.ArgumentTypeError("Supply a simple branch, tag or commit ID.")
    return ref


def verify(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8-sig")


def strip_docstring(source, start):
    """Keep the declaration and proof, excluding a leading /-- docstring."""
    if not source.startswith("/--"):
        return source, start
    depth = 0
    for delimiter in re.finditer(r"/-|-/", source):
        depth += 1 if delimiter[0] == "/-" else -1
        if depth == 0:
            tail = source[delimiter.end() :].lstrip(" \t\n")
            return tail, start + source[: len(source) - len(tail)].count("\n")
    raise ValueError("Unclosed documentation comment")


def collect(root, ref=DEFAULT_REF):
    source_base = GITHUB + safe_ref(ref) + "/proofs/v2/"

    @lru_cache(maxsize=16)
    def source(rel):
        parts = PurePosixPath(rel).parts
        verify(
            parts[0] in ("Indefinite", "vendor")
            and ".." not in parts
            and rel.endswith(".lean")
            and "\\" not in rel,
            "Invalid source path",
        )
        path = root / rel
        verify(path.resolve().is_relative_to(root), "Invalid source location")
        raw = path.read_bytes()
        return digest(raw), raw.decode("utf-8-sig").splitlines()

    def excerpt(rel, start, last, row):
        sha, lines = source(rel)
        verify(1 <= start <= last <= len(lines), "Invalid range in " + rel)
        text = "\n".join(lines[start - 1 : last])
        verify(
            digest(text.encode()) == row["sourceSha256"], "Changed excerpt in " + rel
        )
        verify(sha == row.get("fileSha256", sha), "Changed library file " + rel)
        verify(text == row.get("code", text), "Different library text in " + rel)
        return text

    doc = json.loads(read(root / "audit/statements.json"))
    library = json.loads(read(root / "audit/library-excerpts.json"))
    statements, definitions, declarations = [], [], {}
    for item in doc["statements"]:
        s = {
            k: item[k]
            for k in ("n", "kind", "title", "label", "review", "scopeNote", "entry")
        }
        s["refs"] = []
        for row in item["refs"]:
            name = row["decl"]
            rel = f"Indefinite/{row['file']}.lean"
            start, last = row["line"], row["end"]
            code, begin = strip_docstring(excerpt(rel, start, last, row), start)
            verify(name.split(".")[-1] in code, f"Declaration missing in {rel}")
            verify(code.count("\n") == last - begin, "Incorrect line numbers in " + rel)
            entry = dict(
                name=name,
                kind=row["kind"],
                file=rel,
                first=start,
                last=last,
                begin=begin,
                code=code,
                type=row["type"],
                axioms=row["axioms"],
            )
            verify(bool(entry["type"]), "Missing type for " + name)
            verify(
                declarations.setdefault(name, entry) == entry,
                "Conflicting declaration " + name,
            )
            s["refs"].append(name)
        verify(
            s["entry"] in s["refs"] and declarations[s["entry"]]["kind"] == "theorem",
            "Missing principal theorem",
        )
        s["refs"].remove(s["entry"])
        s["refs"].insert(0, s["entry"])
        statements.append(s)
    for n, row in enumerate(library, 1):
        d = {
            k: row[k]
            for k in ("group", "topic", "name", "why", "stmt", "file", "first", "last")
        }
        d["code"] = excerpt(row["file"], row["first"], row["last"], row)
        d.update(n=n, begin=row["first"])
        verify(row["name"].split(".")[-1] in d["code"], "Invalid library excerpt")
        verify(1 <= d["stmt"] <= len(statements), "Invalid statement link")
        definitions.append(d)
    verify(
        [s["n"] for s in statements] == list(range(1, 22)),
        "Unexpected statement numbers",
    )
    verify(
        (sum(len(t["refs"]) for t in statements), len(declarations), len(definitions))
        == (531, 522, 14),
        "Unexpected release inventory",
    )
    verify(
        len({d["name"] for d in definitions}) == len(definitions),
        "Repeated library declaration",
    )
    return dict(
        statements=statements,
        declarations=declarations,
        definitions=definitions,
        base=source_base,
    )


def build(root, dest, ref=DEFAULT_REF):
    data = collect(root.resolve(), ref)
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    payload = (
        payload.replace("&", r"\u0026").replace("<", r"\u003c").replace(">", r"\u003e")
    )
    template = read(HERE / "index.html")
    for tag, replacement in (
        ("{{style}}", read(HERE / "reader.css")),
        ("{{script}}", read(HERE / "reader.js")),
        ("{{payload}}", payload),
    ):
        verify(template.count(tag) == 1, "Invalid template marker")
        template = template.replace(tag, replacement)
    verify("</script" not in payload.lower(), "Invalid embedded JSON")
    verify(dest.suffix.lower() in (".html", ".htm"), "Use an HTML output filename")
    verify(
        dest.resolve() != (HERE / "index.html").resolve(),
        "Choose a separate output file",
    )
    dest.write_bytes(template.encode())
    print("Validated 21 results, 531 links, 522 declarations and 14 library excerpts.")
    print(
        f"{dest.name}  {dest.stat().st_size:,} bytes  SHA-256 {digest(dest.read_bytes())}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("html", type=Path)
    parser.add_argument(
        "--ref",
        type=safe_ref,
        default=DEFAULT_REF,
        help="GitHub source revision, default %(default)s",
    )
    args = parser.parse_args()
    build(args.project, args.html, args.ref)
