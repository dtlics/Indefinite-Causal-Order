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

The `approx-switch-bounds` branch adds [refined approximate quantum-switch simulation bounds](research/approx-switch-bounds/README.md) (`ASB-01`–`ASB-83`, across `proofs/01`–`21`)—including: (i) **100% log-free, cutoff-free, Bisio-free unrestricted adaptive bounds**: $Q_\varepsilon(\mathcal S_d) = \Omega((\tfrac{1}{2}-\varepsilon)^{3/2}\,d) = \Omega((\tfrac{1}{2}-\varepsilon)^{3/2}\,2^n)$, full closure of the asymmetric curve $q_A q_B = \Omega(\delta^3 d^2)$ (proved sharp in both $(d,\delta)$ on single-probe flagged product ensembles), upgraded joint zero-cutoff **$Q_\varepsilon(\mathcal S_d) = \Omega(\min(\varepsilon^{-1},\, d^{5/9}\varepsilon^{-1/2},\, d^{23/18}\varepsilon^{-1/4}))$** (`d^{1.2778}/ε^{1/4}`, via log-free two-sided Haar Gram concentration, coupled $17\times 17$ contraction, and elementary all-$c$ $4\times 4$ variance closure; plus two-sided $(c_K d, c_K d)$ $K$-oracle diluted switch $\Omega(\min(\varepsilon^{-1}, d/\sqrt{\varepsilon}, d^{3/2}\varepsilon^{-1/4}))$), while **unrestricted adaptive `QC-CC` $\Theta$ remains `OPEN`** ($\le O(d^2/\sqrt{\varepsilon})$); (ii) **two-sided single-slot `QC-CC(1, N)` & 2-call weak sequential random dilation**: exact Berezin–Toeplitz upper symbol & separability of the PBT resolvent ($R_t(c)^{\top_{A_O}} \preceq \frac{1+1/c}{c}I$, sharpening Kerov–Young $\frac{e^{1/c}}{c}I$), deterministic `SWAP`-compression & undamped hybrid-norm contraction, exact $\Theta(d^2/\sqrt{\varepsilon})$ for the dynamic-order $K$-oracle diluted switch, and single-oracle cap-free **$\Omega(\delta^2 d^{7/4}/\sqrt{\varepsilon})$** (all $d\ge 2, \varepsilon\in(0,1/2)$, Bisio-free), $4.5\times$ sharper $d^{9/5}/\sqrt{\varepsilon}$ onset ($\varepsilon \le d^{-4/5}$), small-$\varepsilon$ **$\Omega(\min(1/\varepsilon,\, d^{11/6}/\sqrt{\varepsilon}))$** (`d^{1.8333}/√ε`, lifting to Yoshida et al. `arXiv:2512.21260v2` Fig. 8), complete 5-piece phase diagram, & constant-$\varepsilon$ exact $\Theta(d^2)$; (iii) **depth hierarchy**: exact $\Theta(d^2/\sqrt{\varepsilon})$ for depth-1 / $L \le 1$, unconditional log-free exact $\Theta(d^2)$ for depth-2 / fixed & adaptive $L \le 2$, exact all-$d$ 1-slot weak unitary SAR converse ($L(\mathcal C) \ge \frac{d^2}{9} S(\mathcal C)^2$), first zero-floor two-sided depth-2 bound with both $q_1, q_A \gg d^2$ ($q = \Omega(d^{5/3}\varepsilon^{-1/6})$ for $\varepsilon \le d^{-2}$), upgraded linear adaptive-Layer-3 asymmetric **exact $\Theta(d^2/\sqrt{\varepsilon})$** ($q_1+q_2 \le c\varepsilon d^2, q_2 \le \lfloor d/2\rfloor+1$), universal unbiased full-rank interior emulation (`UB-1`, fixed $L=1$, $O(d^6\eta_0^{-2}\ln(d^5/\varepsilon))$), flagged repair simulators (`UB-2a` pre-call $O(r d^{8/5}\varepsilon^{-2/5})$), & sharp $L = 3$ cliff; (iv) **all-$d$ non-unital either-unitary $O(\varepsilon^{-1/3})$, unconditional separations & qubit precision**: lifts fixed-order `QC-FO(M, M)` to all-$d$ arbitrary **non-unital** $\mathcal B_{\mathrm{EU}}^{(d)}$ ($O(\min\{d/\varepsilon,\, d^{13/6}\varepsilon^{-1/3},\, d^2\ln d\,\varepsilon^{-1/3}\})$ in diamond; log-free $O(\min\{1/\varepsilon,\, d^2\varepsilon^{-1/3}\})$ with **dimension-free $O(1/\varepsilon)$** in Choi-TD) + pinch-free odd-$d$ unitary embedding strictly separating `QC-FO(M, M)` from `QC-CC(1, N)` for **all $a \ge 0$** in $\ln d$-diamond & log-free Choi-TD (and outside $(8/5, 11/5)$ in log-free diamond), discrete Riesz–Bernstein 1-Pauli LB $MN\sqrt{\varepsilon} \ge 0.14253695$ ($M=1: 0.21511291$), microscopic 8-/6-point corner LBs & 9 unreduced complex SDPs (asymptotic $\beta \in [0, 2]$ `OPEN`), hyperbolic cusp $\mathcal H_\kappa$ $O(\varepsilon^{-\max(1/3,1/(2+\kappa))}\ln(1/\varepsilon))$, & continuous-$\mathbb D^2$ $q=6$ `ABABAB < BBBBAB` (`27.94%` margin); (v) **Werner–Holevo**: arbitrary entangled-parallel `COE(d)` closed at $q \ge \frac{3}{14e}\delta^2 d(d+2)$, online-assisted `(q₁ off par) → (1 online)` `CUE(d)` $q \ge \delta^2 d^2/30$, depth-2 adaptive **true two-slot WH switch** $\mathcal S_d[\Psi_{W,+}, \Psi_{W^\top,+}]$ $\Omega((\delta_{\mathrm{sw}}-\varepsilon)^2 d^2)$ (incl. dynamic $W$-dependent routing $d \ge 9$), exact $q=1,2,3$ walled-Brauer SDPs, **exact zero-error ($\varepsilon = 0$) Hodge-star `Sym-PBT`** from $c = d - 1$ calls to $W$ (and exact $\varepsilon=0$ switch $\mathcal S_d[A, \Psi_{W,+}]$ from $d-1$ calls to $W$ + 1 call to arbitrary $A$), exponential/super-exponential `aPBT`, & universal non-port-based impossibility of exact parallel $\{\Psi_{W,-}\}$ programming; and (vi) **universal one-branch dPBT, Schur & full-control hybrid upper bounds** ($O(d^2/\sqrt{\varepsilon})$ in full half diamond norm; `~3.332 d²/√ε` non-asymp, `1.460 d²/√ε` asymp, `7/16 = 0.4375` at $q=2, d=2$, fixed-split $q=3$ hybrid `≤ 0.310148` on $\mathcal S_+$, and full-control $\mathcal S_2$ 3-way fixed-split hybrid beating `proofs/07` Table 3.1 for $q = 3\text{–}7$)—with [reproducible pure-NumPy Python checks](research/approx-switch-bounds/checks/verify_milestone4.py) (10/10 Milestone-4 checks). These exploratory results are separate from the published paper (`arXiv:2611.16229`) and the Lean verification record above. Start with the [result-to-evidence index](research/approx-switch-bounds/RESULTS.md).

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
