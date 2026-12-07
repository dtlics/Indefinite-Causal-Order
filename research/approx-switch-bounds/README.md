# Approximate Quantum-Switch Simulation Bounds ($\Omega(\sqrt{d})$ / $\Omega(2^{n/2})$ and $O(d^2/\sqrt{\varepsilon})$)

This branch preserves an exploratory set of analytical query-complexity bounds and companion boundary checks for **approximate universal simulation of the quantum switch** (and sequential random channel dilations) using ordinary adaptive forward channel queries, improving both the lower-bound exponent and the precision scaling relative to the published baselines:

| Task / Model | Published Baseline | Refined Bound (This Branch) | Key Ingredient | Proof |
| --- | --- | --- | --- | --- |
| **Quantum-switch simulation lower bound** *(error $\varepsilon < 1/2$, identical $D$-dim / $n$-qubit channels)* | $\Omega_\varepsilon(D^{1/4}) = \Omega_\varepsilon(2^{n/4})$ — Li ([arXiv:2611.16229](https://arxiv.org/abs/2611.16229), Thm 2, mixed unitaries)<br>$\Omega_\varepsilon(D^{1/3}) = \Omega_\varepsilon(2^{n/3})$ — Goldin ([arXiv:2611.04573](https://arxiv.org/abs/2611.04573), Cor. 7.2, `SAME`/`DIFF`) | **$\Omega\!\big((1-2\varepsilon)\sqrt{D}\big) = \Omega\!\big((1-2\varepsilon)\,2^{n/2}\big)$**<br>Explicit: $q > \frac{1-2\varepsilon}{2}\sqrt{\lfloor(D-1)/2\rfloor}$ ($D \ge 3$) | Shared-Stinespring purification of Goldin's $\mathrm{Hyb}_1 \to \mathrm{Hyb}_2$: telescope inner product $h_t$ across queries *before* taking $\sqrt{2(1-\operatorname{Re} h_q)}$, replacing $4q^{3/2}/\sqrt{L}$ with $\sqrt{q(q-1)/L}$ | [01-sqrt-d-lower-bound.md](proofs/01-sqrt-d-lower-bound.md) |
| **Two sequential random-dilation calls lower bound** *(error $\varepsilon < 1/2$, env dim $D^2$)* | $\Omega_\varepsilon(D^{1/3})$ — Goldin ([arXiv:2611.04573](https://arxiv.org/abs/2611.04573), Cor. 7.4) | **$\Omega\!\big((1-2\varepsilon)\sqrt{D}\big)$** *(same explicit bound)* | Direct transfer from the same `SAME`/`DIFF` bound (Goldin Cor. 7.8) | [01-sqrt-d-lower-bound.md](proofs/01-sqrt-d-lower-bound.md#corollaries) |
| **$m$-instance hidden-string search** *($m$ switch uses / $2m$ dilation calls recover $z \in \{0,1\}^m$ exactly)* | $\Pr[\mathcal A^{C_z} = z] \le 2^{-m} + 4mq^{3/2}/\sqrt{L}$ — Goldin ([arXiv:2611.04573](https://arxiv.org/abs/2611.04573), Thm 7.10) | **$\Pr[\mathcal A^{C_z} = z] \le 2^{-m} + m\sqrt{q(q-1)/L}$** | Replaces Theorem 7.9 inside Goldin's $m$-step hybrid (lifts Cor. 7.5 exponent at $L = 2^{3n}$ from $c=1/4$ to $c=1/2$) | [01-sqrt-d-lower-bound.md](proofs/01-sqrt-d-lower-bound.md#corollaries) |
| **Quantum-switch simulation upper bound** *(query-only, half diamond norm $\le \varepsilon$)* | $O(d^2/\varepsilon)$ ($2M$ calls) — Li ([arXiv:2611.16229](https://arxiv.org/abs/2611.16229), §4.4, Bell-pair PBT on both slots) | **$O(d^2/\sqrt{\varepsilon})$** ($N + 1$ calls: $N$ offline to $B$, $1$ online to $A$) | Single-slot compilation $\mathcal S[A, B \circ T_N]$ with optimized deterministic PBT via Yang–Renner–Chiribella ([2007.10363](https://arxiv.org/abs/2007.10363)) + Yoshida et al. ([2408.11902v3](https://arxiv.org/abs/2408.11902)) + Christandl et al. ([1809.10751](https://arxiv.org/abs/1809.10751)) | [02-optimized-pbt-upper-bound.md](proofs/02-optimized-pbt-upper-bound.md) |
| **$m$ sequential random-dilation calls upper bound** *(forward isometry only, query-only)* | $O(m^2 d_{\mathrm{in}}^2/\varepsilon)$ (stronger reflection completion) — Yoshida et al. ([arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260), Thm 5) | **$O(m^{3/2} d_{\mathrm{in}}^2/\sqrt{\varepsilon})$** | $m$ independent optimized dPBT blocks fed in parallel through Yoshida et al. Thm 3 | [02-optimized-pbt-upper-bound.md](proofs/02-optimized-pbt-upper-bound.md#sequential-random-dilation-upper-bound) |

> **Scope & verification disclaimer:** These results are **separate from the published Lean 4 release** of `arXiv:2611.16229` in `proofs/lean/` (which is untouched on this branch). No claim here is Lean-verified or peer-reviewed. All algebraic proofs were audited directly against the cited primary preprints and checked on finite instances by [`checks/verify_all.py`](checks/verify_all.py). Note also that the upper bounds charge **only oracle queries** (known processor circuits and offline optimized PBT resource preparation are uncharged), and the $\Omega(\sqrt{D})$ lower bound uses Goldin's non-unitary `SAME`/`DIFF` ensemble rather than mixed-unitary channels (Li Thm 2's $\Omega(d^{1/4})$ applies specifically to uniform mixtures of Haar unitaries). Targeted novelty checks (arXiv / web search as of 2026-12-07) found no published improvement over Goldin's $D^{1/3}$ in the same setting, though no exhaustive literature audit is claimed.

## Open Gap

For universal approximate simulation of the quantum switch on arbitrary $d$-dimensional ($n$-qubit) channels at fixed half-diamond error $\varepsilon \in (0, 1/2)$, the known query complexity now sits at

$$\Omega(\sqrt{d}) = \Omega(2^{n/2}) \;\le\; Q_\varepsilon(\mathcal S_d) \;\le\; O(d^2 / \sqrt{\varepsilon}) = O(2^{2n} / \sqrt{\varepsilon}).$$

Closing the dimension exponent between $1/2$ and $2$—and improving the mixed-unitary lower bound past $\Omega(d^{1/4})$—remains open.

## Start here

| Need | Entry point |
| --- | --- |
| Quick table of every result, assumption, and evidence check | [RESULTS.md](RESULTS.md) |
| Complete self-contained $\Omega(\sqrt{D}) = \Omega(2^{n/2})$ lower-bound proof & corollaries | [proofs/01-sqrt-d-lower-bound.md](proofs/01-sqrt-d-lower-bound.md) |
| Complete $O(d^2/\sqrt{\varepsilon})$ switch & $O(m^{3/2}d_{\mathrm{in}}^2/\sqrt{\varepsilon})$ dilation upper bounds | [proofs/02-optimized-pbt-upper-bound.md](proofs/02-optimized-pbt-upper-bound.md) |
| Proof-route boundaries & counterexamples (coherence, Gram matrix, PBT code, gauge symmetry) | [proofs/03-boundaries-and-obstructions.md](proofs/03-boundaries-and-obstructions.md) |
| Verbatim archived 2026-12-03 / 2026-12-04 exploratory notes | [source-notes/README.md](source-notes/README.md) |
| Primary-source bibliography & pinned arXiv references | [SOURCES.md](SOURCES.md) |
| Reproducible Python checks & current output | [checks/verify_all.py](checks/verify_all.py) · [evidence/validation.json](evidence/validation.json) |
| SHA-256 import provenance of archived notes | [provenance.json](provenance.json) |

## Reproducing the numerical checks

Requires Python 3.10+ and NumPy (see [`requirements.txt`](requirements.txt)); finishes in ~1 second:

```sh
python research/approx-switch-bounds/checks/verify_all.py
```
