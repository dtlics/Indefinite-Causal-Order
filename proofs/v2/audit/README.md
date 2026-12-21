# Verification of v2.0

The [reproduction guide](../README.md#verification) describes the full Lean run and the separate offline integrity check. This directory records the results for the sources in this release.

## Coverage

| Check | Result | Record |
| --- | ---: | --- |
| Project modules compiled and replayed, including the root | 630 of 630 | [Per-module record](modules.json) |
| Bundled quantum library modules compiled and replayed | 189 ICO and 47 Lean-QIT | [Replay list](library-replay.txt) · [Source hashes and imports](../vendor/dependencies.json) |
| Distinct project declarations | 38,368 | [Audit summary](verification.json) |
| Distinct project theorem names | 30,658 | [Full inventory check](../Checks/AllChecked.lean) |
| Named declarations with individual axiom reports | 646 | [Axioms by name](named-axioms.json) |
| Numbered statements | 21 | [Guide](../THEOREMS.md) · [Typed index](statements.json) |
| Lean references in the index | 531 references to 522 distinct declarations | [Type and source extraction](../tools/TypesChecked.lean) |
| Public interfaces compared | 1,690 | [Baseline](interfaces.txt) · [Comparison](../tools/sigdiff.py) |

The project-wide axiom union is `propext`, `Classical.choice` and `Quot.sound`. The audit detected no new project axiom and no declaration depending on an axiom outside this set. The full module tables contain 38,640 entries and 30,930 theorem entries. The merged counts above identify repeated names only once. Generated declarations are included. The [statement guide](../THEOREMS.md) separately identifies the 21 numbered results.

## What the records contain

**Build and kernel replay.** The project was checked on Linux with [Lean 4.30.0](../lean-toolchain), compiler commit `d024af099ca4bf2c86f649261ebf59565dc8c622`, and [Mathlib](../lake-manifest.json) at `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The project and the two quantum libraries were compiled from source in empty output directories. The Lean distribution and the pinned Mathlib packages provided compiled dependencies. [LeanChecker](../tools/ReplayOne.lean) replays declarations against the imported environment. It uses Lean's own kernel. Each project module ran in a separate process. A second build in a Lake workspace checked the bundled libraries with `leanchecker --verbose ICO QIT`. The [compiled library hashes](library-objects.json) agree byte for byte between the two builds for all 236 modules.

The per-module record reports the SHA-256 values of the source and main `.olean` from the recorded build. Object hashes identify one build and may differ with build options or paths. Use the source hashes for comparison between machines. The [release manifest](../SHA256SUMS) covers this directory, the proof sources, the bundled libraries, the checking tools and the project documentation. A checksum comparison checks consistency with a particular checkout. Its origin is the Git revision you select.

**Statement correspondence.** The typed index stores the declaration name, kind, source location, printed Lean type, Lean expression hashes, excerpt SHA-256 and axiom dependencies. The expression hashes are Lean's internal comparisons. The digest of each manuscript statement uses its source lines joined with LF, excluding the last line ending. The manuscript sources are separate. The [model guide](../ALIGNMENT.md) describes the human mathematical interpretation of the formal types. Lean checks the implications for those types. It cannot establish that a prose statement was translated as intended.

**Interfaces.** The baseline unifies two sets of completed public interfaces and the reviewed statement lists. Earlier lists overlapped. Of the 174 distinct names in the early lists, all preserved their kind, module and printed type. Six definition body hashes changed between those lists and completed versions. Each matches its completed baseline. The current test compares kind, module, printed type and available definition body hash against the completed baseline.

## Which constructions enter the proofs?

The following reports come from traversing elaborated declarations. A required dependency must be reachable. An excluded dependency must be absent in the graph specified by the check. Type, computational and proof dependencies play different roles.

| Check | Required | Excluded | Output |
| --- | ---: | ---: | --- |
| [Definitions](../Checks/Alignment.lean) | 86 | 12 | [Alignment.txt](Alignment.txt) |
| [Paths and projections](../Checks/Paths.lean) | 240 | 99 | [Paths.txt](Paths.txt) |
| [Dependencies of the bounds](../Checks/Lineage.lean) | 66 | 30 | [Lineage.txt](Lineage.txt) |
| **Total checks** | **392** | **141** | |

The [lineage report](Lineage.txt) gives explicit paths from the principal theorems to their supporting results. For example, the total-cost lower bound reaches the full-control score estimate and the small-dimension argument. The unequal-budget result uses the separate short-list inverse. These tests exercise specific dependencies. They leave the mathematical interpretation of the model to the reader.

## Public verification export

The companion evidence archive carries the Lean audit output, printed signatures, axiom and type inventories, source hashes and all 630 replay records. To check it, extract the archive and point the following command at the directory containing `summary.json`.

```sh
python3 -I -X utf8 tools/check_release.py --evidence /path/to/evidence
```

Run the command in `proofs/v2`. The checker first compares every exported file with the [evidence checksums](evidence.sha256) in this checkout. It then reconstructs the audit summary from the logs and inventories, compares the named reports, checks the recorded object hashes and recomputes the transitive project digests. For portability the export replaces two absolute log destinations by filenames and omits the machine-specific library search path. The [original configuration digest](replay-config.sha256) supplies the input used in the transitive hashes. Local runs retain their own configuration and can be checked directly.

## Rechecking a run

After the [full verification](../README.md#verification) succeeds, inspect its locally generated reports with

```sh
python3 -I -X utf8 tools/check_release.py --run .build/verification
```

Run this from `proofs/v2`. The command checks the new source inventory, build records, named axioms, summary, replay completion markers and transitive project digests against one another. Keep the output directory of that run until it finishes.

To replay the bundled libraries using a Lake workspace with the pinned dependencies and a completed vendor build, run the following on Linux.

```sh
export LEAN_PATH="$PWD/.build/vendor:$(lake env printenv LEAN_PATH)"
LEAN_NUM_THREADS=6 leanchecker --verbose ICO QIT
```

The [toolchain](../lean-toolchain) includes `leanchecker`. If the executable is outside the current shell's search path, use `"$(lean --print-prefix)/bin/leanchecker"`.
