# Quantum switch proofs · v2.0

[Numbered results](THEOREMS.md) · [Lean declarations](Paper.lean) · [Model and assumptions](ALIGNMENT.md) · [Library definitions](LIBRARIES.md) · [Verification record](audit/README.md)

This directory is the Lean project for the December 2026 manuscript of *Infinite or indefinite: the query cost of simulating the quantum switch*. All paths and commands below are relative to `proofs/v2`. The earlier [November proofs](../lean/README.md) have their own build.

## Reading the proofs

Open [Paper.lean](Paper.lean) in a Lean editor to jump to the 21 numbered results. [Indefinite.lean](Indefinite.lean) imports every proof module. The [theorem guide](THEOREMS.md) describes the hypotheses and links to the source of each supporting declaration. Older comments and Lean names sometimes follow earlier numbering.

| Question | Start here |
| --- | --- |
| What is an ordinary simulator? | [Tree with a query budget](vendor/October/ICO/BudgetQueryTree.lean) · [Channels, Kraus invariance and the metric](Indefinite/V2Interface.lean) · [Reachable histories](Indefinite/V2RecordMinimumReachable.lean) |
| Why is exact simulation impossible? | [Exact obstruction](Indefinite/ExactSimulation.lean) · [Minimum cost at zero error](Indefinite/V2RecordMinimum.lean#L80-L84) · [Fixed-instance witnesses](Checks/NonVacuous.lean) |
| Where does the total query cost come from? | [Theorem 2](Indefinite/V2MainTwo.lean#L125-L152) · [Identical channels](Indefinite/V2HaarCostPath.lean) · [Small dimensions](Indefinite/LCSmallDim.lean) · [Three batches](Indefinite/QueryCost.lean#L162-L177) |
| What if the two boxes have different budgets? | [Minimax definition](Indefinite/V2RecordMinimumSeparate.lean) · [Theorem 3](Indefinite/V2SepEnd.lean#L162-L170) · [Low range](Indefinite/V2SepLow.lean) · [High range](Indefinite/V2SepHigh.lean) |
| How are the weighted tests measured? | [Projectors and corrections](Indefinite/V2HaarFullDefs.lean) · [Lemma 16](Indefinite/V2HaarLowFullBell.lean#L100-L111) · [Lemma 17](Indefinite/V2HaarManuscript17.lean#L32-L87) · [Outcome law](Indefinite/V2HaarFullJointLaw.lean) |
| What changes for noisy measurements? | [Theorem 4](Indefinite/V2QualifiedHM.lean#L2291-L2333) · [Block-switch optimum](Indefinite/V2SwitchTree.lean#L222-L226) · [Two devices](Indefinite/V2RecordPairTreesResult.lean#L55-L72) · [Ordinary test](Indefinite/V2RecordVisibility.lean#L61-L111) |

The definition guide distinguishes the ordinary circuit model from the process assumptions used in the measurement lower bounds. The ordinary circuit may have arbitrarily large finite memory. Its instruments have finitely many outcomes. The continuous Haar measurements appear in the analysis.

## Offline explorer

The [reader generator](tools/explorer/generate.py) creates a single HTML file with the statement summaries, elaborated Lean types, proof excerpts and library definitions. From this directory run

```sh
python3 -I -X utf8 tools/explorer/generate.py . quantum-switch-v2.0.html
```

Open `quantum-switch-v2.0.html` in a browser. Use `/` to search by title or declaration name. Select **Browse** to find the supporting declarations for a result, then switch between **Lean type** and **Source**. Only links to the complete GitHub files require a connection. To point those links at a particular commit, add `--ref` followed by its SHA.

## Verification

### 1. Inspect the saved record

Run with Python 3.10 or newer. The verification tools use only the Python standard library.

```sh
python3 -I -X utf8 tools/check_release.py
```

This checks the recorded hashes, project and library import graphs, statement links and saved results. It can run without a Lean installation. To check the mathematics afresh, run the next two steps.

### 2. Prepare the pinned toolchain

Install [elan](https://github.com/leanprover/elan) and Git. With internet access, run these commands in this directory.

```sh
lean --version
lake exe cache get
```

[lean-toolchain](lean-toolchain) selects Lean 4.30.0. [lake-manifest.json](lake-manifest.json) pins Mathlib and its eight dependencies. Keep the manifest when reproducing this release. The [quantum libraries](vendor/README.md) are included.

### 3. Build, audit and replay

Start with a clean checkout or empty output directories. The following command uses the Mathlib cache prepared in step 2.

```sh
python3 -u -I -X utf8 tools/verify.py --jobs 8
```

The driver compiles the 236 bundled library modules in dependency order and then all 630 project modules. It checks the recorded Lean types, the named and project-wide axiom reports, the proof dependencies and the interface baseline. Finally, it invokes LeanChecker in a separate Lean process for every project module. A successful run ends with `VERIFICATION COMPLETE`.

The release was checked on Linux. The build is substantial. Set `--jobs` to fit the CPU and memory available. Lower values trade time for memory. The driver creates `.build/vendor`, `.build/proof` and `.build/verification`. For an independent rerun, supply fresh paths with `--vendor-out`, `--out` and `--logs`. Lean may report linter or deprecation warnings during compilation.

If an existing build of the pinned Mathlib revision is available, step 2 can be replaced by giving the driver the matching compiler and Mathlib checkout. This is the route used for the recorded project build.

```sh
python3 -u -I -X utf8 tools/verify.py \
  --lean "$LEANBIN" --mathlib-root "$MATHLIB_ROOT" --jobs 8
```

The driver checks the Lean version and the manifest against the library pins. It relies on the supplied Mathlib binaries. The [record](audit/README.md) identifies the inputs and the limits of the checks.

### Editor workflow

For a conventional Lake workspace, run these commands after step 2. Lake uses `.lake/build`, separately from the verification driver's output.

```sh
lake build Indefinite
lake env lean Paper.lean
```

Open the directory containing [lakefile.toml](lakefile.toml) in the editor. Use “Go to Definition” on a name in `Paper.lean` to inspect the corresponding proof.

## What is checked

* [AllChecked](Checks/AllChecked.lean) enumerates declarations by defining module, including generated and private declarations. [AxiomsAll](Checks/AxiomsAll.lean) checks the merged environment. [Audit](Checks/Audit.lean) reports named results individually.
* [Alignment](Checks/Alignment.lean), [Paths](Checks/Paths.lean) and [Lineage](Checks/Lineage.lean) inspect the elaborated declarations. They test required and excluded dependencies, including proof terms, and the action on each returned control value.
* [NonVacuous](Checks/NonVacuous.lean) shows why the order of quantifiers matters for the exact obstruction. [PathZero](Checks/PathZero.lean) checks the record-space reduction.
* [statements.json](audit/statements.json) contains the declaration ranges, printed types and assumptions for the numbered results. The accompanying [definition review](ALIGNMENT.md) explains the correspondence between the manuscript and the mathematics checked in Lean.
