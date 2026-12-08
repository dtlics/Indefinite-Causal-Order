# Primary Sources

All theorem, lemma, section, and equation references used in `research/approx-switch-bounds/`.

## Quantum-switch simulation & random channel dilations

1. **Eli Goldin** (2026), *On Random Purifications of Isometries and Channels*, [arXiv:2611.04573](https://arxiv.org/abs/2611.04573) (Nov 4, 2026).
   - Used in `01-sqrt-d-lower-bound.md` (§7: `Theorem 7.1`, `Corollaries 7.2, 7.4, 7.5, 7.8`, `Definition 7.6`, `Proposition 7.7`, `Theorem 7.9`, `Claims 3–9`, `Theorem 7.10`) and `06-depth-parallel-and-dPBT-tightness.md` (matching $O(\sqrt{D\log(1/\delta)} + \log(1/\delta))$ algorithm at $d = 2$).
2. **Dantong Li** (2026), *Infinite or indefinite: the query cost of simulating the quantum switch*, [arXiv:2611.16229](https://arxiv.org/abs/2611.16229).
   - Repository main paper. Cited for `Definition 4` (ordinary adaptive `QC-CC` model), `Theorem 1` (infinite exact query cost, exact support matrix `E` and `short_dual_relations.json`), `Theorem 2` ($\Omega_\varepsilon(d^{1/4})$ mixed-unitary lower bound), `Theorem 3` ($\Omega(d^{1/16}/p)$ hidden-basis dephasing), `Lemma 11` / Lean `ICO.C4NamedClaims.causal_reverse_test_subcomb_bound`, `Claim 13`, and `§4.4` ($O(d^2/\varepsilon)$ Bell-pair PBT upper bound and slot-wise diamond-norm contraction).
3. **Cheng** (2026), exact finite-query impossibility of simulating the quantum switch on arbitrary channels, [arXiv:2611.10615](https://arxiv.org/abs/2611.10615) (`Theorem 1`, `Proposition S2.1`, `Proposition S2.5` pinching lift, causal-normalization operators `L_A, L_B`, `Eqs. (35), (47)`).
4. **Satoshi Yoshida, et al.** (2025/2026), *Random dilation superchannel*, [arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260v2) (`Theorems 3, 5, 8`, `Figs. 7–8`, `Appendix B`).
5. **Jessica Bavaresco, Hlér Kristjánsson, Mio Murao, Tatsuki Odake, Marco Túlio Quintino, Philip Taranto, Satoshi Yoshida** (2024/2025), *Nature Communications* 16, 10216, [arXiv:2409.18202](https://arxiv.org/abs/2409.18202) (`Theorem 2`, `Fig. 4`, 3-call unitary-promise simulation).
6. **García del Toro et al.** (2026), exact three-slot sequential purification impossibility for qubit channels, [arXiv:2609.40218](https://arxiv.org/abs/2609.40218) (`Theorem 2`, `Corollary 3`).

## Port-based teleportation, unitary storage-and-retrieval & estimation

7. **Alessandro Bisio, Giulio Chiribella, Giacomo Mauro D'Ariano, Stefano Facchini, Paolo Perinotti** (2010), *Optimal quantum learning of a unitary transformation*, *Phys. Rev. A* **81**, 032324, [arXiv:0903.0543](https://arxiv.org/abs/0903.0543) (adaptive $n \to 1$ deterministic unitary storage-and-retrieval equals parallel storage + measure-and-operate).
8. **Yuxiang Yang, Renato Renner, Giulio Chiribella** (2020), *Optimal Universal Programming of Unitary Gates*, [arXiv:2007.10363](https://arxiv.org/abs/2007.10363) (`Theorem 2`, `Eq. (5)`, `Appendix B`, `Eqs. (B1)–(B35)`).
9. **Satoshi Yoshida, Yuki Koizumi, Michał Studziński, Marco Túlio Quintino, Mio Murao** (2024, v3 Mar 2026), *One-to-One Correspondence between Deterministic Port-Based Teleportation and Unitary Estimation*, [arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3) (`Theorem 1`; exact $F_d^*(N) = N/d^2$ for $N \le d$).
10. **Satoshi Yoshida, Jisho Miyazaki, Mio Murao** (2025/2026), isometry & CPTP deterministic storage-and-retrieval, [arXiv:2507.10784v5](https://arxiv.org/abs/2507.10784v5) (`Eq. (5)`, `Theorem 1`, `Corollary 2`, `Appendix F`).
11. **Matthias Christandl, Felix Leditzky, Christian Majenz, Graeme Smith, Florian Speelman, Michael Walter** (2018), *Asymptotic performance of port-based teleportation*, [arXiv:1809.10751](https://arxiv.org/abs/1809.10751) (`Theorems 1.1–1.2, 1.4–1.5`, `Proposition 1.7`, `Corollaries 1.6, 3.5, 7.4`, `Eq. (3.8)`).
12. **Michal Sedlák, Alessandro Bisio, Mário Ziman** (2019), *Optimal probabilistic storage and retrieval of unitary channels*, [arXiv:1809.04552](https://arxiv.org/abs/1809.04552) ($p_d^*(N) = \frac{N}{N + d^2 - 1}$).
13. **Giulio Chiribella, Giacomo Mauro D'Ariano, Massimiliano F. Sacchi** (2005), optimal covariant $SU(2)$ estimation ($\cos^2(\frac{\pi}{n+3})$); **Jonas Kahn** (2007), [quant-ph/0603115](https://arxiv.org/abs/quant-ph/0603115).
14. **Jeongwan Haah, Robin Kothari, Ryan O'Donnell, Ewin Tang** (2023), *Query-optimal estimation of unitary channels in diamond distance*, [arXiv:2302.14066](https://arxiv.org/abs/2302.14066) ($\Theta(d^2/\varepsilon)$ single-estimate diamond tomography).

## Random matrix theory, Weingarten calculus, metrology & approximation theory

15. **Elizabeth S. Meckes** (2019), *The Random Matrix Theory of the Classical Compact Groups*, Cambridge University Press (`Theorems 5.16–5.17`: log-Sobolev / sub-Gaussian concentration on $SU(d)^m$ with $\mathrm{Ric} = \frac{d}{2} g_{\mathrm{HS}}$).
16. **Joel A. Tropp** (2015), *An Introduction to Matrix Concentration Inequalities*, *Found. Trends Mach. Learn.* **8**, 1–230 (`Theorem 6.1.1`, `Eq. (6.1.3)`: Matrix Bernstein expectation bound).
17. **A.-A. A. Jucys** (1974), *Symmetric polynomials and the center of the symmetric group ring*, *Rep. Math. Phys.* **5**, 107–112; **Jonathan Novak** (2008), [arXiv:0811.3595](https://arxiv.org/abs/0811.3595); **Sho Matsumoto, Jonathan Novak** (2009), [arXiv:0905.1992](https://arxiv.org/abs/0905.1992) (Jucys–Murphy expansion and unitary Weingarten $\ell^1$ identity $\sum_{\sigma\in S_k}|\mathrm{Wg}_d(\sigma)| = 1/d_{(k)}$).
18. **Richard P. Stanley** (1988), *Differential posets*, *J. Amer. Math. Soc.* **1**, 919–961 ($D_{k+1} U_k - U_{k-1} D_k = I$ on Young's lattice).
19. **Akio Fujiwara, Hiroshi Imai** (2008), *A fibre bundle over manifolds of quantum channels and its application to quantum statistics*, *J. Phys. A* **41**, 255304; **Rafał Demkowicz-Dobrzański, Lorenzo Maccone** (2014), *Phys. Rev. Lett.* **113**, 250801 (adaptive channel QFI SQL bound).
20. **Ryan O'Donnell, John Wright** (2015), *Quantum spectrum testing*, [arXiv:1501.05028](https://arxiv.org/abs/1501.05028); **Mary Beth Ruskai, Stanisław Szarek, Elisabeth Werner** (2002), *An analysis of completely-positive trace-preserving maps on $\mathcal M_2$*, *Linear Algebra Appl.* **347**, 159–187.
21. **A. A. Markov** (1889) / **V. A. Markov** (1892), Markov brothers' inequality ($\max_{[-1,1]} |p'| \le d^2 \max_{[-1,1]} |p|$).

## Additional comparators cited inside verbatim `source-notes/`

22. **Martin J. Renner, Časlav Brukner** (2021), [arXiv:2112.14541](https://arxiv.org/abs/2112.14541); [arXiv:2102.11293](https://arxiv.org/abs/2102.11293); **Mateus Araújo, Fabio Costa, Časlav Brukner** (2014), [arXiv:1401.8127](https://arxiv.org/abs/1401.8127); **Adrien Feix et al.** [arXiv:1405.5205](https://arxiv.org/abs/1405.5205).
23. **Anurag Anshu, Q. T. Nguyen** (2026), [arXiv:2610.30761v2](https://arxiv.org/abs/2610.30761v2); **Grinko–Burchardt–Ozols** [arXiv:2312.03188v2](https://arxiv.org/abs/2312.03188v2); **Wills–Hsieh–Strelchuk** [arXiv:2311.12012v2](https://arxiv.org/abs/2311.12012v2).
24. **Antonio Anna Mele, Lennart Bittel** (2025), channel tomography lower/upper bounds [arXiv:2512.10214](https://arxiv.org/abs/2512.10214).
25. **Satoshi Ishizaka, Tohya Hiroshima** (2008/2009), asymptotic teleportation scheme as a universal programmable quantum processor (*Phys. Rev. Lett.* **101**, 240501; *Phys. Rev. A* **79**, 042306); **Marek Mozrzymas, Michał Studziński, Sergii Strelchuk, Michał Horodecki** (2018), optimal port-based teleportation [arXiv:1802.08151](https://arxiv.org/abs/1802.08151); **Piotr Kopszak, Marek Mozrzymas, Michał Studziński** (2020), [arXiv:2008.11194](https://arxiv.org/abs/2008.11194).
26. **Aleksander M. Kubicki, Carlos Palazuelos, David Pérez-García** (2019), resource quantification for universal programmable quantum processors, *Phys. Rev. Lett.* **122**, 080505, [arXiv:1805.00756](https://arxiv.org/abs/1805.00756).
27. **Sitan Chen, Jordan Cotler, Hsin-Yuan Huang, Jerry Li** (2021), *Exponential separations between learning with and without quantum memory*, FOCS 2021, [arXiv:2111.05881](https://arxiv.org/abs/2111.05881).
28. **M. S. Keane, G. L. O'Brien** (1994), *A Bernoulli factory*, *ACM Trans. Model. Comput. Simul.* **4**(2), 213–219; **A. S. Holevo** (1982), *Probabilistic and Statistical Aspects of Quantum Theory* (covariant phase estimation).
29. **I. G. Macdonald** (1995), *Symmetric Functions and Hall Polynomials* (2nd ed., Oxford Univ. Press; zonal polynomials and Gelfand pair $(U(d), O(d))$); **S. V. Kerov** (2003), *Asymptotic Representation Theory of the Symmetric Group and its Applications in Analysis* (interlacing coordinates & transition measures).
30. **M. Riesz** (1914), *Formule d'interpolation pour la dérivée d'un polynôme trigonométrique*, *C. R. Acad. Sci. Paris* **158**, 1152–1154 (exact discrete $2M$-angle Riesz–Bernstein interpolation); **M. A. Nielsen, I. L. Chuang** (1997), *Programmable quantum gate arrays*, *Phys. Rev. Lett.* **79**, 321.
31. **Julian Wechs, Hippolyte Dourdent, Alastair A. Abbott, Cyril Branciard** (2021), *Quantum circuits with classical versus quantum control of causal order*, *PRX Quantum* **2**, 030335, [arXiv:2101.08796](https://arxiv.org/abs/2101.08796) (dynamic-order adaptive `QC-CC` combs).
32. **Anthropic Formal Math** (`lattices/papers/01–04`, pinned commit `487d55985d80f85f6b749248c513ec43eae38336`) and **Google DeepMind `superhuman`** (`cohen_lenstra`, pinned commit `cec5818b73529a492d37c2cdc09e45d21dd368a0`) — examined only as negative screen comparators in `source-notes/`; no positive bound in `proofs/` depends on them.

## Additional Milestone-4 references (Berezin–Toeplitz, unitary conjugation, phase estimation & dilations)

33. **F. A. Berezin** (1974), *Quantization*, *Math. USSR Izvestiya* **8**, 1109–1165 (covariant/contravariant Berezin–Toeplitz symbols; background for the exact upper symbol of the PBT resolvent in `17-berezin-toeplitz-resolvent-and-qcc1n-d116.md`).
34. **Giulio Chiribella, Giacomo Mauro D'Ariano, Paolo Perinotti, Benoit Valiron** (2013), *Quantum computations without definite causal structure*, *Phys. Rev. A* **88**, 022318 (quantum switch definition and Kraus-representation independence used in `19-wh-online-depth2-and-hodge-sym-pbt.md` `ASB-75`).
35. **Jisho Miyazaki, Akihito Soeda, Mio Murao** (2019), *Complex conjugation supermap of unitary quantum maps and its universal implementation protocol*, *Phys. Rev. X* **9**, 031018 (deterministic online unitary complex conjugation $W^{\otimes(d-1)} \mapsto W^*$; comparator for exact $c = d - 1$ Hodge-star `Sym-PBT` in `19-wh-online-depth2-and-hodge-sym-pbt.md`).
36. **Marco Túlio Quintino, Qingxiuxiong Dong, Atsushi Shimbo, Akihito Soeda, Mio Murao** (2019), *Reversing unknown quantum transformations: universal quantum circuit for inverting general unitary operations*, *Phys. Rev. Lett.* **123**, 210502 (unitary inversion/conjugation threshold $k \ge d - 1$).
37. **Shelby Kimmel, Guang Hao Low, Theodore J. Yoder** (2015), *Robust calibration of a universal single-qubit gate set via robust phase estimation*, *Phys. Rev. A* **92**, 062315, [arXiv:1502.02677](https://arxiv.org/abs/1502.02677) (robust adaptive phase estimation extended to non-Abelian adaptive-stopping estimation in `20-all-d-either-unitary-and-corner-bounds.md` `ASB-76`).
38. **Béla Sz.-Nagy** (1953), *Sur les contractions de l'espace de Hilbert*, *Acta Sci. Math. (Szeged)* **15**, 87–92 (unitary dilation theorem for Hilbert-space contractions, used in `20-all-d-either-unitary-and-corner-bounds.md` `ASB-79` Theorem 4(b)).
