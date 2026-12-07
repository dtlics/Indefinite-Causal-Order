# Approximate Quantum-Switch Simulation Bounds

This branch preserves an exploratory, multi-round audited suite of analytical query-complexity lower bounds, upper bounds, exact rational dual certificates, and structural barriers for **approximate universal simulation of the two-channel quantum switch** $\mathcal S_d[A, B]$ (and sequential random channel dilations) using ordinary adaptive forward channel queries (`QC-CC`: definite or classically controlled causal order, arbitrary ancilla quantum memory, classical feed-forward; half diamond distance $\frac{1}{2}\|\mathcal C[A, B] - \mathcal S_d[A, B]\|_\diamond \le \varepsilon$, $\delta := \frac{1}{2} - \varepsilon$).

> **Why not $\Omega(d^2/\varepsilon)$?** While [arXiv:2611.16229](https://arxiv.org/abs/2611.16229) §4.4 obtains $O(d^2/\varepsilon)$ via Bell-pair PBT on both slots, the single-slot optimized deterministic PBT simulator (`ASB-06`, tightened here to $\sim \frac{3\pi}{2} d^2/\sqrt{\varepsilon}$ non-asymptotically and $2.065\,d^2/\sqrt{\varepsilon}$ asymptotically) achieves **$O(d^2/\sqrt{\varepsilon})$** in half diamond norm. An unrestricted $\Omega(d^2/\varepsilon)$ lower bound is therefore mathematically impossible in half diamond norm; the true matching target is $\Theta(d^2/\sqrt{\varepsilon})$ (whereas in Bures / purified distance $\delta_{\mathrm{B}} = \sqrt{\varepsilon}$, `ASB-06` reads $O(d^2/\delta_{\mathrm{B}})$).

## Headline Bounds Summary

| Regime / Model | Prior Published Baseline | Best Bound on This Branch | Proof |
| --- | --- | --- | --- |
| **Unrestricted adaptive `QC-CC` — dimension scaling** *($d \ge 2$, $\varepsilon \in [0, 1/2)$, uniform $SU(d)$ mixtures)* | $\Omega_\varepsilon(d^{1/4}) = \Omega_\varepsilon(2^{n/4})$ — Li ([2611.16229](https://arxiv.org/abs/2611.16229), Thm 2)<br>$\Omega_\varepsilon(d^{1/3}) = \Omega_\varepsilon(2^{n/3})$ — Goldin ([2611.04573](https://arxiv.org/abs/2611.04573), Cor. 7.2) | **$\Omega\!\big((\tfrac{1}{2}-\varepsilon)^3\, d\big) = \Omega\!\big((\tfrac{1}{2}-\varepsilon)^3\, 2^n\big)$** *(log-free, Bisio-free; also refines Goldin to $\Omega((1-2\varepsilon)\sqrt{d})$)* | [04](proofs/04-omega-d-unrestricted-lower-bound.md) · [01](proofs/01-sqrt-d-lower-bound.md) |
| **Unrestricted adaptive `QC-CC` — precision & joint $(d, 1/\varepsilon)$** | $Q_0 = \infty$ only (Li Thm 1; Cheng [2611.10615](https://arxiv.org/abs/2611.10615) Thm 1) | **$MN \ge 0.02634\,\varepsilon^{-1/2}$** *(exact $\mathbb Q$ cert, $\gamma_0 = \frac{7}{108}$; $Q_\varepsilon \ge 0.1623\,\varepsilon^{-1/4}$ var / $0.3246\,\varepsilon^{-1/4}$ fix)*;<br>**$MN = \Omega(\min(d^2, 1/\varepsilon))$** ($\varepsilon < 1/2$, $d\ge 4$);<br>**$MN = \Omega(d/\sqrt{\varepsilon})$** ($\varepsilon \le d^{-2}$ $\implies Q_\varepsilon = \Omega(\sqrt{d}\,\varepsilon^{-1/4})$) | [05](proofs/05-precision-and-joint-lower-bounds.md) |
| **Identical-channel self-switch $\mathcal S_+[A, A]$** *($d \ge 2$)* | Open for finite $q$ at $\varepsilon = 0$ | **Impossible at $\varepsilon = 0$**; **$q \ge (0.2160 - o(1))\,\varepsilon^{-1/4}$** *(exact $\mathbb Q$ cert)* | [05](proofs/05-precision-and-joint-lower-bounds.md) |
| **Two-sided adaptive single-slot `QC-CC(1, N)`** *($B^{q_1}\to A\to B^{q_2}$)* | $N \ge d$ exact ($\varepsilon = 0$) — Bavaresco et al. ([2409.18202](https://arxiv.org/abs/2409.18202), Thm 2) | **$\Omega\!\big(\max\{\delta^4 d^2,\; d/\sqrt{\varepsilon},\; \min(1/\varepsilon, d^{10/7}\varepsilon^{-3/7})/\sqrt{\ln d}\}\big)$** *(tight $\Theta(d^2)$ in $d$; tight $0.04312\,\varepsilon^{-1/2} \le N^* \le \pi\,\varepsilon^{-1/2}$ at $d=2$; breaks $(1,1)$ ceiling $d/\sqrt{\varepsilon}$ on $(d^{-6}, d^{-2})$)* | [04](proofs/04-omega-d-unrestricted-lower-bound.md) · [05](proofs/05-precision-and-joint-lower-bounds.md) |
| **Two weak sequential random-dilation calls** *(tester norm $\le \varepsilon$, $d = \min(d_{\mathrm{in}}, d_{\mathrm{out}})$)* | $\Omega_\varepsilon(d^{1/3})$ — Goldin ([2611.04573](https://arxiv.org/abs/2611.04573), Cor. 7.4); exact $N \ge d$ — Yoshida et al. ([2512.21260v2](https://arxiv.org/abs/2512.21260v2), Thm 8) | **Same as `QC-CC(1, N)`**: **$\Omega(\max\{\delta^4 d^2,\; d/\sqrt{\varepsilon},\; \min(1/\varepsilon, d^{10/7}\varepsilon^{-3/7})/\sqrt{\ln d}\})$** vs. $O(d_{\mathrm{in}}^2/\sqrt{\varepsilon})$ | [04](proofs/04-omega-d-unrestricted-lower-bound.md) · [02](proofs/02-optimized-pbt-upper-bound.md) |
| **Depth-1 parallel, $B^{q_B}\to A^\infty$, & 1-switch `QC-CC` ($L \le 1$)** | — | **EXACT MATCH $\Theta(d^2/\sqrt{\varepsilon})$**: $B^{q_B}\to A^\infty$ & depth-1 parallel $\ge 0.011\,d^2/\sqrt{\varepsilon}$ ($\varepsilon \le 1/2$); adaptive $L \le 1$ $\ge 0.0077\,d^2/\sqrt{\varepsilon}$ ($\varepsilon \le 1/4$) | [06](proofs/06-depth-parallel-and-dPBT-tightness.md) |
| **Depth-2 parallel & 2-switch `QC-CC` ($L \le 2$)** | — | **$\Omega(\min\{\delta^4 d^2,\; \delta^2 d^{3/2}\})$** log-free *(exact $\Omega(\delta^4 d^2)$ if $q_2 \le d$; $\delta' = \frac{1}{4}-\varepsilon$ for adaptive $L\le 2$)* | [06](proofs/06-depth-parallel-and-dPBT-tightness.md) |
| **Single observable $\operatorname{Tr}(O \mathcal S_D[\Phi_1, \Phi_2](\rho))$ & fixed-POVM binary tests** | $O(D^2/\sqrt{\delta})$ via state simulation | **$O(D/\delta^2)$ strictly depth-1 parallel estimator** *(no single-switch fixed-POVM binary test can beat $\Omega(D)$!)*; matched by `SYMPLECTIC-GOLDIN` parallel LB **$\Omega((1-2\varepsilon)D)$** | [06](proofs/06-depth-parallel-and-dPBT-tightness.md) |
| **Universal query upper bound** *(half diamond norm $\le \varepsilon$)* | $O(d^2/\varepsilon)$ — Li §4.4 | **$N+1 \sim \frac{3\pi}{2} d^2/\sqrt{\varepsilon}$** *(continuum $2.065\,d^2/\sqrt{\varepsilon}$; exact qubit $\sin^2(\frac{\pi}{N+2})$, $q=31$ at $\varepsilon=0.01$)*; **two-sided $M_N$ strictly beats $\sin^2(\frac{\pi}{q+1})$ for every $q \ge 3$** (`q=3: 0.31998 < 0.34549`) | [02](proofs/02-optimized-pbt-upper-bound.md) · [07](proofs/07-sharpened-upper-bounds-schur-and-wh.md) |
| **Known-basis Schur / dephasing slot $B$** *(arbitrary slot $A$)* | $O(d^2/\sqrt{\varepsilon})$ via general dPBT | **$N+1 \sim \pi d/\sqrt{\varepsilon}$ UB** vs. **$\Omega(\max\{\delta^4 d, \varepsilon^{-1/2}\})$ LB** for `QC-CC(1, N)` *(exact $\mathbb Q$ cert, $\gamma_0^{\mathrm{Schur}} = \frac{7}{48}$; exact impossible at $\varepsilon=0$)* | [07](proofs/07-sharpened-upper-bounds-schur-and-wh.md) |

> **Scope & verification disclaimer:** These results are **separate from the published Lean 4 release** of `arXiv:2611.16229` in `proofs/lean/` (which is untouched on this branch). No claim here is Lean-verified or externally peer-reviewed. All proofs in `proofs/04`–`07` underwent independent adversarial proof auditing and finite-dimensional numerical checks; exact dual certificates in `evidence/` are verified in exact rational ($\mathbb Q$) arithmetic by `checks/verify_rational_certs.py`. Upper bounds charge **only oracle queries** (known processor circuits and offline resource preparation are uncharged).

## Remaining Unrestricted Gap

Across all $d \ge 2$ and $\varepsilon \in (0, 1/2)$, unrestricted adaptive `QC-CC` simulation now sits at:

$$\Omega\!\left(\max\!\left\{\left(\tfrac{1}{2}-\varepsilon\right)^3 d,\;\; \min\!\left(d, \frac{1}{\sqrt{\varepsilon}}\right),\;\; \frac{\sqrt{d}}{\varepsilon^{1/4}}\right\}\right) \;\le\; Q_\varepsilon(\mathcal S_d) \;\le\; O\!\left(\frac{d^2}{\sqrt{\varepsilon}}\right).$$

Closing the remaining gap from $\Omega(d) \to \Omega(d^2)$ in dimension (for depth $\ge 3$ / alternation $L \ge 3$, bypassing both the fixed-POVM $O(D)$ barrier and the flagged mixed-unitary $O(d/\varepsilon^2)$ barrier) and from $\Omega(\varepsilon^{-1/4}) \to \Omega(\varepsilon^{-1/2})$ in precision (bypassing the constant-order $(a,b)$ dilution barrier) remains open.

## Start here

| Need | Entry point |
| --- | --- |
| Complete result-to-evidence index (`ASB-01` through `ASB-26`) | [RESULTS.md](RESULTS.md) |
| Baseline $\Omega(\sqrt{D})$ shared-Stinespring refinement of Goldin §7 | [proofs/01-sqrt-d-lower-bound.md](proofs/01-sqrt-d-lower-bound.md) |
| Baseline $O(d^2/\sqrt{\varepsilon})$ dPBT switch & sequential dilation upper bounds | [proofs/02-optimized-pbt-upper-bound.md](proofs/02-optimized-pbt-upper-bound.md) |
| Early proof-route boundaries & counterexamples | [proofs/03-boundaries-and-obstructions.md](proofs/03-boundaries-and-obstructions.md) |
| Log-free $\Omega(d)$ unrestricted LB, asymmetric curves, `QC-CC(1,N)` $\Omega(d^2)$, flagged barrier | [proofs/04-omega-d-unrestricted-lower-bound.md](proofs/04-omega-d-unrestricted-lower-bound.md) |
| Exact $\mathbb Q$ precision LBs, self-switch, $\min(d^2,1/\varepsilon)$, $d/\sqrt{\varepsilon}$, $d^{10/7}\varepsilon^{-3/7}$, dilution barriers | [proofs/05-precision-and-joint-lower-bounds.md](proofs/05-precision-and-joint-lower-bounds.md) |
| dPBT converses, depth-1 $\Theta(d^2/\sqrt{\varepsilon})$, depth-2 $\Omega(d^{3/2})$, $O(D/\delta^2)$ parallel estimator, `SYMPLECTIC-GOLDIN` | [proofs/06-depth-parallel-and-dPBT-tightness.md](proofs/06-depth-parallel-and-dPBT-tightness.md) |
| Sharpened UBs, two-sided $M_N$ beating dPBT, Schur channels, QFI no-go, Werner–Holevo SDPs | [proofs/07-sharpened-upper-bounds-schur-and-wh.md](proofs/07-sharpened-upper-bounds-schur-and-wh.md) |
| Verbatim archived 2026-12-03 / 2026-12-04 exploratory notes | [source-notes/README.md](source-notes/README.md) |
| Primary-source bibliography & pinned arXiv references | [SOURCES.md](SOURCES.md) |
| Exact rational dual certificates (zero-residual $\mathbb Q$) | [evidence/thm1_unital_rational_cert.json](evidence/thm1_unital_rational_cert.json) · [evidence/thm3_schur_rational_cert.json](evidence/thm3_schur_rational_cert.json) |
| Reproducible Python checks & outputs | [checks/verify_all.py](checks/verify_all.py) · [checks/verify_rational_certs.py](checks/verify_rational_certs.py) · [checks/verify_milestone1.py](checks/verify_milestone1.py) |
| SHA-256 import & curated file provenance | [provenance.json](provenance.json) |

## Reproducing the checks

Requires Python 3.10+ and NumPy only (see [`requirements.txt`](requirements.txt)); all three scripts finish in a few seconds total:

```sh
python research/approx-switch-bounds/checks/verify_all.py
python research/approx-switch-bounds/checks/verify_rational_certs.py
python research/approx-switch-bounds/checks/verify_milestone1.py
```
