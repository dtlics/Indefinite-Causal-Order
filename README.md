# Infinite or indefinite: the query cost of simulating the quantum switch

Lean 4 formalization and exact certificates for the paper

> Dantong Li, *Infinite or indefinite: the query cost of simulating the quantum switch*,
> [arXiv:2611.16229](https://arxiv.org/abs/2611.16229) (2026).

The quantum switch applies two black-box operations in a superposition of the
two orders, using each once. The paper asks how many calls to the boxes an
ordinary quantum circuit needs to do the same, where an ordinary circuit calls
the boxes in a definite order and may use classical feed-forward and an
ancillary quantum memory of any size. This repository contains the
machine-checked proofs.

## What is proved

All statements are for general quantum channels. "Ordinary strategy" is the
adaptive circuit model of Definition 4 of the paper; a strategy has budget `q`
if it makes at most `q` calls in total on every run.

| Result of the paper | Lean theorem (explicit form) |
| --- | --- |
| **Theorem 1.** For every dimension `d >= 2` and every finite budget, no ordinary strategy simulates the switch exactly on all pairs of channels. | `ICO.BoundedSwitchObstruction.no_bounded_circuit` (control input fixed to `\|+>`), `ICO.PolarizationOrderedArbitraryControl.no_bounded_full_switch_circuit` (arbitrary control inputs) |
| **Theorem 2.** Simulation to any fixed error below 1/2, in half the diamond norm, needs `Omega(d^(1/4))` calls. | `ICO.C4PhysicalEnsemble.exists_full_switch_error_bound`: error at least `1/2 - 13 r^2/(3d) - q(q-1)/(2r)` on some pair of mixtures of `r` unitaries; `full_switch_fixed_accuracy_constant` (the asymptotic form); `full_switch_one_over_48` (error at most 1/48 and `d >= 64` force `d < 4096 q^4`) |
| **Theorem 3.** Deciding whether a device with dephasing noise of strength `p` in an unknown basis is described by its depolarizing model needs `Omega(d^(1/16)/p)` ordinary calls for `d = 2^n`, and `O(1/p)` calls with the switch. | `ICO.Section54Validation.validation_ordinary_query_lower_bound` (budget greater than `d^(1/16)/(1400 p)`), `ICO.Section54Validation.validation_switch_block_power_upper_bound` (seven uses of the switch, each slot filled by `m >= 3/(2p)` consecutive uses of the device) |

The paper states Theorems 2 and 3 asymptotically; the Lean theorems carry
explicit constants and imply them. [`proofs/lean/THEOREMS.txt`](proofs/lean/THEOREMS.txt)
maps every numbered statement of the paper, by number and LaTeX label, to its
Lean declarations and lists the hypotheses of each. Its second part lists
audited results that are not statements of the paper.

## Verification record

- Lean 4.30.0 with a pinned Mathlib; 1,663 source modules (1,615 in `ICO/`, 48
  vendored from [Lean-QIT](https://github.com/QuAIR/Lean-QIT)), compiled from
  source.
- A kernel audit of 221 selected theorems, including the ones above, reports
  the axioms each proof depends on: `propext`, `Classical.choice` and
  `Quot.sound`, the standard axioms of Lean, and no others. The sources contain
  no `sorry`.
- The record is in [`proofs/lean/audit/`](proofs/lean/audit/README.md). The
  build was run on Windows; a separate Unix build was not run.

## Layout

```
proofs/lean/
  ICO/              the formalization (entry file ICO.lean)
  vendor/Lean-QIT/  the part of Lean-QIT that the proofs import, unchanged
  Audit.lean        prints the type and axioms of each selected theorem
  THEOREMS.txt      paper statement -> Lean declaration
  DEPENDENCIES.txt  pinned versions of Lean, Mathlib and Lean-QIT
  audit/            recorded verification state (hashes, kernel audit log)
  certificates/     exact data for Appendix B of the paper and verify_all.py
  verify.sh, verify.ps1, verify_integrity.py, prepare_verification.py
```

## Reproducing

The finite certificate of Appendix B (integer and rational arithmetic, Python
standard library only, a few seconds):

```sh
python proofs/lean/certificates/verify_all.py
```

Source identity against the recorded verification state (no Lean needed):

```sh
python proofs/lean/verify_integrity.py
```

The full Lean build and kernel audit (install
[elan](https://github.com/leanprover/elan); the build is long):

```sh
cd proofs/lean
lake exe cache get
sh verify.sh          # Windows: powershell -ExecutionPolicy Bypass -File verify.ps1
```

Details are in [`proofs/lean/README.md`](proofs/lean/README.md).

## Approximate simulation bounds on this branch

The `approx-switch-bounds` branch adds [refined approximate quantum-switch simulation bounds](research/approx-switch-bounds/README.md) (`ASB-01`–`ASB-41`)—including: (i) log-free, Bisio-free unrestricted adaptive $Q_\varepsilon(\mathcal S_d) = \Omega((\tfrac{1}{2}-\varepsilon)^2\,d) = \Omega((\tfrac{1}{2}-\varepsilon)^2\,2^n)$ and full closure of the asymmetric curve $q_A q_B \ge c_5 d^2 \min(\delta^6, \delta^4/\ln(2d))$ across all $1 \le q_A \le q_B$; (ii) zero-cutoff joint $(d, 1/\varepsilon)$ lower bounds for **all $d \ge 2, \varepsilon \in (0, 1/2)$**: unrestricted $Q_\varepsilon(\mathcal S_d) = \Omega(\min(\varepsilon^{-1/2}, d\,\varepsilon^{-1/4}))$ ($MN = \Omega(\min(1/\varepsilon, d^2/\sqrt{\varepsilon}))$ for $M,N\ge d^2$) and two-sided single-slot `QC-CC(1, N)` & 2-call weak sequential random dilation $N = \Omega(\max\{\delta^4 d^2, \min(1/\varepsilon, d^{3/2}/\sqrt{\varepsilon})\})$, plus a Woodbury resolvent witness attaining $\mathrm{SNR} = \Omega(d^2)$ at $K = d^2$; (iii) a zero-certificate, 1-Pauli, 8-pair precision lower bound $MN\sqrt{\varepsilon} \ge 0.11327445$ (`4.30×` tighter than `ASB-14`, `nnz=(1,1,4)`, plus exact 3-gate/axis impossibility with gap $4/9$) alongside exact rational JSON dual certificates; (iv) depth-1 / $L \le 1$ exact matching $\Theta(d^2/\sqrt{\varepsilon})$, depth-2 / $L \le 2$ upgrades ($\Omega(\min\{\delta^3 d^2, \delta^{5/3} d^{5/3}\})$ conditionally; full collapse $\alpha \in [0, 3/2) \Rightarrow \beta = 2$), sharp $L = 3$ flagged cliff, and certified finite-grid qubit SDP separations where alternating `ABAB...` beats `(1, q-1)` at $q = 4, 5, 6$; (v) Werner–Holevo exponential quantum-vs-classical channel compression ($O(\min\{\frac{\log d}{\varepsilon}, \frac{d\log d}{\sqrt{\varepsilon}}\})$ qubits via `aPBT`/`Sym-PBT` vs $\Omega(\delta^2 d^2)$ classical bits) and unconditional entangled-parallel `CUE` conversion $q \ge \delta^2 d^2 / e$ via $\chi^2_{\mathbf{ad}}$; and (vi) one-branch asymmetric universal dPBT and Schur upper bounds cutting full half-diamond error to $0.60355\,e_N$ ($\mathcal S_+$) and $0.5\,e_N$ ($\bar{\mathcal Q}_N$, $\sqrt{2}\times$ fewer queries for all $d \ge 2$, achieving **`7/16 = 0.4375 < 1/2`** at $q = 2, d = 2$ inside fixed-split `QC-CC(1,1)`), plus an unflagged two-stage adaptive Bernoulli factory $O(\frac{1}{p}\log\frac{1}{\varepsilon})$—with [reproducible pure-NumPy Python checks](research/approx-switch-bounds/checks/verify_milestone2.py). These exploratory results are separate from the published paper (`arXiv:2611.16229`) and the Lean verification record above. Start with the [result-to-evidence index](research/approx-switch-bounds/RESULTS.md).

## History of this repository

The default branch contains the release. Earlier commits and other branches
hold working notes and drafts, on this paper and on other topics. They are kept
for the record, are not maintained, and are not part of the release.

## Use of AI

The formalization was developed with AI systems under the author's direction;
see the statement on the use of AI in the paper. Correctness rests on the Lean
kernel check described above.

## Citing

Please cite the paper; see also [`CITATION.cff`](CITATION.cff).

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

The formalization builds on Lean-QIT (C. Zhu et al., arXiv:2607.09632).

## License

The sources of this repository are released under the Apache License 2.0; see
[`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). The vendored Lean-QIT files keep
their own Apache-2.0 license and notices under `proofs/lean/vendor/Lean-QIT/`;
the licenses of Lean and Mathlib are reproduced under `proofs/lean/licenses/`.
