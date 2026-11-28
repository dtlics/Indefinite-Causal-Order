"""Replay the numerical examples and exact certificates listed in this library."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
SUPPORT = ROOT / "supporting"


def scientific_inputs(root):
    """Find serialized witnesses and experimental data used by the numerical checks."""
    return sorted(path for pattern in ("*.json", "*.npz", "*.csv") for path in root.rglob(pattern))


def verifier_files(root):
    return sorted(path for path in root.rglob("*.py")
                  if path == root / "supporting/response/spin-orientation-jumps/ordinary.py"
                  or path.name.startswith(("check_", "verify_")) or path.name in {
                      "check.py", "symmetry_checks.py", "spin_dephasing.py", "heat_moment.py",
                      "audit_hidden_phase.py", "finite_verify.py", "exact_bounds.py"})


def requires_scientific_python(path):
    for statement in ast.walk(ast.parse(path.read_text(encoding="utf-8-sig"))):
        if isinstance(statement, ast.Import):
            names = [item.name for item in statement.names]
        elif isinstance(statement, ast.ImportFrom):
            names = [statement.module or ""]
        else:
            continue
        if any(name.split(".")[0] in {"numpy", "scipy"} for name in names):
            return True
    return False


def run_script(path, arguments=()):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    result = subprocess.run([sys.executable, path.name, *arguments], cwd=path.parent,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace", env=env)
    status = "PASS" if result.returncode == 0 else "FAIL"
    name = path.relative_to(ROOT).as_posix()
    return name, status, sha256(path.read_bytes()).hexdigest(), result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdlib-only", action="store_true",
                        help="Run the checks that use only Python's standard library.")
    parser.add_argument("--report", type=Path,
                        help="Write an optional local text report with script hashes.")
    parser.add_argument("--optical-archive", type=Path, metavar="FILE",
                        help="Also replay the Sagnac data audit using the supplied Zenodo archive and h5py.")
    options = parser.parse_args()
    if options.optical_archive and (options.stdlib_only or not options.optical_archive.is_file()):
        parser.error("--optical-archive requires an existing file and the full scientific Python environment.")
    files = verifier_files(ROOT)
    helpers = sorted(set(ROOT.rglob("*.py")) - set(files) -
                     {Path(__file__).resolve(), ROOT / "04-comparators/optical-sign-data/audit_optical_counts.py"})
    if options.stdlib_only:
        files = [path for path in files if not requires_scientific_python(path)]
    if (not files or not list((SUPPORT / "symmetry").glob("cert-spin*.json")) or
            not list((SUPPORT / "finite-dephasing").glob("finite*.json"))):
        parser.error("Keep checks/ and supporting/ together with the spin certificate files.")
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(run_script, files))
    lines = [f"Python {sys.version.split()[0]}.  {len(results)} checks.", ""]
    for name, status, digest, output in results:
        print(f"{status}  {name}")
        if status == "FAIL":
            print(output)
        lines.extend((f"{status}  {name}", f"    SHA-256 {digest}"))
        lines.extend("    " + line for line in output.rstrip().splitlines())
        lines.append("")
    archive_failed = False
    if options.optical_archive:
        archive_script = ROOT / "04-comparators/optical-sign-data/audit_optical_counts.py"
        name, status, digest, output = run_script(archive_script, [str(options.optical_archive.resolve())])
        archive_failed = status == "FAIL"
        print(f"EXTERNAL {status}  {name}")
        if archive_failed:
            print(output)
        lines.extend((f"EXTERNAL {status}  {name}", f"    SHA-256 {digest}"))
        lines.extend("    " + line for line in output.rstrip().splitlines())
        lines.append("")
    lines.extend(["Scientific input files", ""])
    for path in scientific_inputs(ROOT):
        name = path.relative_to(ROOT).as_posix()
        lines.append(f"INPUT  {name}  {sha256(path.read_bytes()).hexdigest()}")
    for helper in helpers:
        name = helper.relative_to(ROOT).as_posix()
        lines.append(f"HELPER  {name}  {sha256(helper.read_bytes()).hexdigest()}")
    if options.report:
        options.report.write_text("\n".join(lines), encoding="utf-8")
    return int(archive_failed or any(status == "FAIL" for _, status, _, _ in results))


if __name__ == "__main__":
    raise SystemExit(main())
