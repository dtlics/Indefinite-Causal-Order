# Infinite or indefinite: the query cost of simulating the quantum switch

**Dantong Li** · Lean 4.30.0 · [Paper on arXiv](https://arxiv.org/abs/2611.16229) · [Citation](CITATION.cff)

The quantum switch uses two unknown channels once each in a coherent superposition of their two orders. How many calls does an ordinary adaptive circuit need to reproduce that channel? The answer depends on both the input dimension and the error tolerance.

**[Download v2.0 with proofs, verification data and offline explorer](https://github.com/dtlics/Indefinite-Causal-Order/archive/812bf87bcefa11966d8cf380f76af5164dd4cda5.zip)**

Extract the ZIP and open `artifacts/Quantum-switch-v2.0.html` in a browser to search the results and read their Lean types and proof excerpts. No Lean installation is needed to use the explorer. The [downloads and checksums](https://github.com/dtlics/Indefinite-Causal-Order/tree/812bf87bcefa11966d8cf380f76af5164dd4cda5/artifacts) accompany the [verified source revision](https://github.com/dtlics/Indefinite-Causal-Order/tree/6b5bcb709c5f3ad5ec1a47e662ee9d72aa018808).

[All 21 results](proofs/v2/THEOREMS.md) · [Lean index](proofs/v2/Paper.lean) · [Definitions and assumptions](proofs/v2/ALIGNMENT.md) · [Verification](proofs/v2/README.md#verification)

## Main results

An ordinary circuit can use arbitrary finite memory and choose its next call from the outcomes of finite instruments. A budget counts calls on the worst execution path. The error is half the diamond norm of the channel difference.

For general channels of dimension $d\ge 2$ and $0<\varepsilon\le\varepsilon_0<1/2$, the **least total number of queries** satisfies

$$
Q_{\varepsilon}(d)=\Theta\!\left(\frac{d^2}{\varepsilon^{1/3}}\right).
$$

Only the lower-bound constant may depend on $\varepsilon_0$. The lower bound holds even when the same channel fills both slots and the input control is fixed to the plus state. Three equal batches in the order $A,B,A$ give the upper bound, using at most $70d^2/\varepsilon^{1/3}$ calls. [Two calls suffice at error one half](proofs/v2/Indefinite/V2RecordMinimum.lean#L87).

| Result | What the proof establishes |
| --- | --- |
| [Theorem 1 · Exact simulation](proofs/v2/Indefinite/V2RecordMinimum.lean#L80-L84) | No finite budget works at zero error. The obstruction already occurs for the same uniform mixture of two unitaries in both slots. |
| [Theorem 2 · Total cost](proofs/v2/Indefinite/V2MainTwo.lean#L125-L152) | The minimum is attained at positive error in the range above. The theorem supplies the identical-channel lower bound and a circuit realizing the upper bound. |
| [Theorem 3 · Separate budgets](proofs/v2/Indefinite/V2SepEnd.lean#L162-L170) | For $1\le M_A\le M_B$, the minimax error is within absolute constant factors of $\min(1,d^2/M_A)\min(1,d^2/M_B)^2$. |
| [Theorem 4 · Noise models](proofs/v2/Indefinite/V2QualifiedHM.lean#L2291-L2333) | Distinguishing dephasing in a fixed unknown basis from depolarizing noise (a fresh Haar basis on each call) with success at least $2/3$ requires $\Omega(\sqrt d/p)$ ordinary calls for noise strength $0<p\le 1$. The [optimal block-switch cost](proofs/v2/Indefinite/V2SwitchTree.lean#L222-L226) is $\Theta(1/p)$. |
| [Theorem 5 · Construction](proofs/v2/Indefinite/QueryCost.lean#L162-L177) | For $d^2\le m\le N$, batches of $m,N,m$ calls give error $O((d^2/m)(d^2/N)^2)$ for every channel pair. |

The [model guide](proofs/v2/ALIGNMENT.md) explains the order of quantifiers and the role of continuous Haar observations. To follow the lower bound, start with the [Bell test](proofs/v2/Indefinite/V2HaarLowFullBell.lean#L100-L111) and the [measured-record test](proofs/v2/Indefinite/V2HaarManuscript17.lean#L32-L87). Both retain the full returned control. [Proof dependency checks](proofs/v2/Checks/Lineage.lean) trace the steps used by the final cost bounds.

## Versions

See the [release history](CHANGELOG.md) for changes in the bounds and theorem numbering. In particular, the noise experiment is Theorem 3 in November and Theorem 4 in December.

| Software version | Scope | Where to start |
| --- | --- | --- |
| **v2.0** | December 2026 manuscript, with the optimal cost and separate budgets above | [Current project](proofs/v2/README.md) · [Statement index](proofs/v2/THEOREMS.md) |
| [v1.0](https://github.com/dtlics/Indefinite-Causal-Order/releases/tag/v1.0) | [November arXiv v1](https://arxiv.org/abs/2611.16229v1), including its original lower bounds and finite certificates | [Original project](proofs/lean/README.md) · [Statement index](proofs/lean/THEOREMS.txt) · [Exact certificates](proofs/lean/certificates/README.md) |

The version numbers above refer to the software. The December numbering follows the revised manuscript. Use the v1.0 index when reading the November preprint. Both projects have their own dependency snapshots and build instructions.

## Verification

From the repository root, check the source hashes, import graph, declaration links and saved audit record using Python 3.10 or newer.

```sh
python3 -I -X utf8 proofs/v2/tools/check_release.py
```

For a fresh Lean build and kernel replay, follow the [reproduction instructions](proofs/v2/README.md#verification). The [verification record](proofs/v2/audit/README.md) covers 630 project modules, 189 ICO modules and 47 Lean-QIT modules. The project-wide axiom audit found only `propext`, `Classical.choice` and `Quot.sound`.

## Citation and license

Please cite the paper and identify the software version used. The formalization was developed with AI assistance under the author's direction. Lean checks the formal statements and their proofs. The [definition guide](proofs/v2/ALIGNMENT.md) records the mathematical interpretation of those statements.

```bibtex
@misc{li2026infinite,
  author        = {Li, Dantong},
  title         = {Infinite or indefinite: the query cost of simulating the quantum switch},
  year          = {2026},
  eprint        = {2611.16229},
  archivePrefix = {arXiv},
  doi           = {10.48550/arXiv.2611.16229}
}
```

The project uses [Lean-QIT](https://github.com/QuAIR/Lean-QIT/tree/c1d59b133b56e3d79efb11ee46a728d290f761f5) by Chengkai Zhu and collaborators. See its [citation file](proofs/v2/vendor/Lean-QIT/CITATION.cff) and [library definitions](proofs/v2/LIBRARIES.md). The repository is distributed under the [Apache License 2.0](LICENSE). [NOTICE](NOTICE) lists third-party attributions.
