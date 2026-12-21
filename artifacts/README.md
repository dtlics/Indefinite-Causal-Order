# Quantum switch · v2.0 downloads

These files accompany [the v2.0 source revision](https://github.com/dtlics/Indefinite-Causal-Order/commit/6b5bcb709c5f3ad5ec1a47e662ee9d72aa018808) of Dantong Li's Lean formalization of *Infinite or indefinite: the query cost of simulating the quantum switch*. This branch adds the downloads to that source tree. The December 2026 statement numbering is explained in the [release history](../CHANGELOG.md).

| Download | Contents |
| --- | --- |
| [Offline explorer](https://github.com/dtlics/Indefinite-Causal-Order/raw/refs/heads/artifacts/v2.0/artifacts/Quantum-switch-v2.0.html) | Open the saved HTML file in a browser. Search all 21 numbered results, read Lean types and proofs, and inspect 14 library definitions. Source links refer to the exact verified commit. |
| [Evidence ZIP](https://github.com/dtlics/Indefinite-Causal-Order/raw/refs/heads/artifacts/v2.0/artifacts/Quantum-switch-v2.0-evidence.zip) | The Lean reports, axiom inventory, public signatures, source and build records, and 630 per-module LeanChecker results. |
| [Checksums](SHA256SUMS) | SHA-256 digests of both downloads. The source tree also pins all [649 files inside the evidence archive](../proofs/v2/audit/evidence.sha256). |

## Verify the files

[Download this branch as a single ZIP](https://github.com/dtlics/Indefinite-Causal-Order/archive/refs/heads/artifacts/v2.0.zip) to get the Lean source, evidence and explorer together. Extract the ZIP and open its top-level directory.

From the root of this branch on Linux, run the following commands. The Python checker uses the standard library and requires Python 3.10 or newer.

```sh
(cd artifacts && sha256sum --check SHA256SUMS)
python3 -m zipfile -e artifacts/Quantum-switch-v2.0-evidence.zip artifacts
python3 -I -X utf8 proofs/v2/tools/check_release.py --evidence artifacts/evidence
```

The last command checks the reports against the published sources. For a new Lean build and kernel replay, follow the [verification instructions](../proofs/v2/README.md#verification).

[Theorem index](../proofs/v2/THEOREMS.md) · [Definitions and assumptions](../proofs/v2/ALIGNMENT.md) · [Verification record](../proofs/v2/audit/README.md)
