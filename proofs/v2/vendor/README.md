# Quantum library sources

The project imports 189 modules from the ICO project and 47 modules
from Lean-QIT. The bundled files preserve their original bytes. The source
index in [dependencies.json](dependencies.json) records their imports, paths,
sizes and SHA-256 digests. [provenance.json](provenance.json) lists the
dependency pins and digests of the original package configurations.

The Lean-QIT snapshot identifies itself as version 0.1.0 in its
[citation](Lean-QIT/CITATION.cff). Its [license](Lean-QIT/LICENSE) applies to
the Lean-QIT files. The 47 Lean-QIT modules, license, citation and three
build configuration files match the Git objects at
[commit c1d59b1](https://github.com/QuAIR/Lean-QIT/tree/c1d59b133b56e3d79efb11ee46a728d290f761f5)
after Windows line endings are converted to LF for comparison. The ICO snapshot shares 187 module files with the
[v1 proof tree](https://github.com/dtlics/Indefinite-Causal-Order/tree/v1.0/proofs/lean/ICO).
This release uses its own [continuity argument](October/ICO/BudgetContinuity.lean)
and adds [pure sequential semantics](October/ICO/SequentialPureSemantics.lean).
Use the copies in this directory when building v2.0.

## Checking the sources

From the project root, this command verifies the indexed bytes and import graph
without running Lean.

```sh
python3 -I tools/build_vendor.py --verify-only
```

## Building

The main Lake default target is `Indefinite`. Lake builds the local ICO and
Lean-QIT imports and uses the Mathlib version recorded in the manifest.
Their Lean toolchain is 4.30.0.

With an existing build of the pinned Mathlib workspace,
the following command builds the two libraries directly. Set `MATHLIB_ROOT`
to the Mathlib checkout and `LEANBIN` to the Lean 4.30.0 executable.

```sh
python3 -u -I -X utf8 tools/build_vendor.py \
  --mathlib-root "$MATHLIB_ROOT" --lean "$LEANBIN" \
  --out .build/vendor --jobs 8
```

Use a fresh output directory for an independent build. The script checks the
Lean version and expects the caller to supply matching Mathlib binaries.
For an interrupted run with unchanged external binaries, `--resume` checks the
source hashes, dependency records, tool configuration and existing artifacts.
The output directory goes first on `LEAN_PATH` ahead of Mathlib. The script
prints the complete search path and records each build in
`.build/vendor/vendor-build-logs/`.
