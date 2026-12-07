# Primary Sources

All theorem, lemma, section, and equation references used in `research/approx-switch-bounds/`.

## Quantum-switch simulation & random channel dilations

1. **Eli Goldin** (2026), *On Random Purifications of Isometries and Channels*, [arXiv:2611.04573](https://arxiv.org/abs/2611.04573) (Nov 4, 2026).
   - Used in `01-sqrt-d-lower-bound.md`: §7 (`Theorem 7.1`, `Corollary 7.2`, `Remark 7.3`, `Corollary 7.4`, `Corollary 7.5`, `Definition 7.6`, `Proposition 7.7`, `Corollary 7.8`, `Theorem 7.9`, `Claims 3–9`, and `Theorem 7.10`). Our refinement replaces only `Claim 4` (`4q^{3/2}/\sqrt{L}` $\to$ `\sqrt{q(q-1)/L}`).
2. **Dantong Li** (2026), *Infinite or indefinite: the query cost of simulating the quantum switch*, [arXiv:2611.16229](https://arxiv.org/abs/2611.16229).
   - Repository main paper. Cited for `Theorem 1` (infinite exact query cost), `Theorem 2` ($\Omega_\varepsilon(d^{1/4})$ lower bound for uniform mixtures of Haar unitaries), `§4` / `Eq. (10)` / `Lemma 10` / `Claim 14`, and `§4.4` ($O(d^2/\varepsilon)$ Bell-pair PBT upper bound and slot-wise diamond-norm contraction).
3. **Cheng** (2026), exact finite-query impossibility of simulating the quantum switch on arbitrary channels, [arXiv:2611.10615](https://arxiv.org/abs/2611.10615) (`Theorem 1`).
4. **Satoshi Yoshida et al.** (2025/2026), exact parallel random dilation & sequential unitary-extension simulation, [arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260v2) (`Theorems 3, 5, 8`, `§§III.4, IV, VI`, `Figs. 7–8`, `Appendix B`).
5. **Jessica Bavaresco, Mio Murao, Marco Túlio Quintino** (2024), *Simulating the quantum switch with quantum circuits is computationally hard* / unitary-promise exact simulation, [arXiv:2409.18202](https://arxiv.org/abs/2409.18202) (`Theorem 2`, `Fig. 4`, 3-call unitary-promise simulation).
6. **García del Toro et al.** (2026), exact three-slot sequential purification impossibility for qubit channels, [arXiv:2609.40218](https://arxiv.org/abs/2609.40218) (`Theorem 2`, `Corollary 3`).

## Deterministic port-based teleportation & unitary estimation

7. **Yuxiang Yang, Renato Renner, Giulio Chiribella** (2020), *Optimal Universal Programming of Unitary Gates*, [arXiv:2007.10363](https://arxiv.org/abs/2007.10363) (`Theorem 2`, `Eq. (5)`, `Appendix B`, `Eqs. (B1)–(B4)`: half-diamond error $\le 2 a_d^2 / n^2$ for $n \ge 2d(d-1)$ with $a_d = \pi(d-1)^2(3d-2)/d$).
8. **Satoshi Yoshida, Yuki Koizumi, Michał Studziński, Marco Túlio Quintino, Mio Murao** (2024, v3 Mar 2026), *One-to-One Correspondence between Deterministic Port-Based Teleportation and Unitary Estimation*, [arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3) (`Theorem 1`: $N = n + 1$ ports equals optimal $n$-call unitary estimation fidelity).
9. **Matthias Christandl, Felix Leditzky, Christian Majenz, Graeme Smith, Florian Speelman, Michael Walter** (2018), *Asymptotic performance of port-based teleportation*, [arXiv:1809.10751](https://arxiv.org/abs/1809.10751) (`Theorems 1.1–1.2`, `Proposition 1.7`: half-diamond error equals entanglement infidelity for covariant dPBT).

## Additional comparators cited inside verbatim `source-notes/`

10. **Martin J. Renner, Časlav Brukner** (2021), [arXiv:2112.14541](https://arxiv.org/abs/2112.14541) (recursive Hadamard promise problems).
11. **Mateus Araújo, Fabio Costa, Časlav Brukner** (2014), [arXiv:1401.8127](https://arxiv.org/abs/1401.8127); **Martin J. Renner, Časlav Brukner** (2021), [arXiv:2102.11293](https://arxiv.org/abs/2102.11293); **Adrien Feix et al. / rewiring bound** [arXiv:1405.5205](https://arxiv.org/abs/1405.5205).
12. **Anurag Anshu, Q. T. Nguyen** (2026), polylogarithmic-depth Bell-pair PBT circuit, [arXiv:2610.30761v2](https://arxiv.org/abs/2610.30761v2); **Grinko–Burchardt–Ozols** [arXiv:2312.03188v2](https://arxiv.org/abs/2312.03188v2); **Wills–Hsieh–Strelchuk** [arXiv:2311.12012v2](https://arxiv.org/abs/2311.12012v2).
13. **Anthropic Formal Math** (`lattices/papers/01–04`, pinned commit `487d55985d80f85f6b749248c513ec43eae38336`) and **Google DeepMind `superhuman`** (`cohen_lenstra`, pinned commit `cec5818b73529a492d37c2cdc09e45d21dd368a0`) — examined only as negative screen comparators in `source-notes/`; **none** of the positive bounds in `01-sqrt-d-lower-bound.md` or `02-optimized-pbt-upper-bound.md` depend on them.
