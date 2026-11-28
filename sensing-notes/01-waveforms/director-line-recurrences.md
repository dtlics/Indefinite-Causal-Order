# Locating a precession line with zero wrong identifications

A spin sensor must identify which of three possible frequencies drives a magnetic-noise axis. It may return “inconclusive.” With two specimen pairs, a switched receiver correctly names the line on **5.5788%** of trials in the worst case. The exact maximum for an ordinary receiver with the same fixed pulse areas is **1.7652%**, including adaptive choices of delay and quantum memory across pairs. Both receivers have zero probability of naming the wrong line. Each uses four spin contacts and each delay is capped at two periods of the slowest line.

The frequencies in this example are \(\omega_0,\sqrt2\,\omega_0,\sqrt3\,\omega_0\). Waiting one full period of a rival line brings its director back to its starting orientation. A conclusive detection of motion at that delay rules out the rival. A second detection at another rival’s period leaves one possible line. This design needs independently oriented, addressable contact pairs, ideal readout and precise knowledge of the candidate frequencies. The [companion calculation](locating-director-lines.md) treats finite wrong-line probabilities and other frequency sets.

## Frequency and contact model

Let \(K\ge2\) distinct positive frequencies have pairwise irrational ratios. The unknown line precesses on a cone of opening \(\beta\). Put \(s=\sin^2\beta\), with \(0<s<1/2\). The rotation of the whole cone and the initial phase are nuisance parameters. The same line is present in every pair. The frames of separate specimens can be independently unknown. With lag \(\Delta\), put

\[
t_i(\Delta)=1-(\mathbf n_0\cdot\mathbf n_\Delta)^2
       =F(\sin^2(\omega_i\Delta/2)),\qquad F(z)=4sz(1-sz).
\]

Each captured orientation applies \(\sqrt{1-q}\,I-i\epsilon\sqrt q\,\mathbf n\cdot\sigma\), with independent fair polarities at the two contacts. Both route histories see the same held realization at each contact. An ordinary receiver has two forward calls per pair, arbitrary ancillas and a phase-stable vacuum bypass. Pairs finish consecutively. It may retain quantum memory and choose each lag and definite slot order using earlier classical observations. A switched receiver can apply the native two-order switch once per pair. The resource is the number of independent pairs under a maximum delay \(L\) per pair. Extra passages, waveforms inside a pulse and coherent superpositions of different capture times change that resource. [Single-pair model and exact ordinary dark-outcome bound](precessing-noise-director.md)

## Exact minimum number of pairs and conclusive probability

**Fewer than \(K-1\) pairs give zero unambiguous success.** At a positive lag at most one candidate completes an integer number of periods. Every other candidate has \(0<t_i<1\). After averaging over a fresh uniform orientation, all of these unaligned candidates have the same full support on the allowed two-contact process space. The aligned process has smaller support. A candidate whose process support lies inside that of a rival can never be named without error. A zero lag supplies the same aligned state to all candidates. Thus a conclusive transcript for \(i\) needs a distinct positive lag aligning each of its \(K-1\) rivals. Averaging the nuisance frames gives an upper bound even when the requirement is minimax over their values; the achieving receiver works for every frame.

At exactly \(m=K-1\) pairs, define the largest usable contrast against each rival,

\[
G_{ij}(L)=\max_{\substack{r\in\mathbb Z,\ r\ge1\\2\pi r/\omega_j\le L}}
                    t_i(2\pi r/\omega_j),\qquad H_i=\prod_{j\ne i}G_{ij}(L).
\]

An empty delay menu gives \(G_{ij}=0\). For \(0<q\le8/9\) the **exact minimax conclusive probabilities** are

\[
\mathcal P_{\rm sw}=\frac{(q^2)^m}{\sum_i H_i^{-1}},\qquad
\mathcal P_{\rm ord}=\frac{(9q^2/16)^m}{\sum_i H_i^{-1}} .
\]

Either value is zero if some \(H_i=0\). For unrestricted waits every \(G_{ij}\) has supremum \(F(1)\), by density of the multiples of the irrational ratio \(\omega_i/\omega_j\) modulo one. Then the suprema simplify to \([\kappa F(1)]^m/K\), with \(\kappa=q^2\) or \(9q^2/16\). The ratio grows as \((16/9)^{K-1}\), while the absolute conclusive yields decrease with \(K\). If the cone opening is only known to lie in a closed subinterval of \(0<s<1/2\), monotonicity gives the same worst-case formula at the smallest allowed \(s\).

To attain the finite-cap result, randomly select a candidate \(i\) with probability \(H_i^{-1}/\sum_jH_j^{-1}\). At the best allowed recurrence of each rival perform the two-contact dark test. Name \(i\) only if every test is dark. At the true \(i\), independence gives conditional success \(\kappa^m H_i\). Every other line makes one of the tests perfectly dark-free. The switch uses the changed-Bell, minus-route outcome. The ordinary receiver uses the attaining two-contact tester from the [two-spin certificate](../02-open-systems/rotational-linewidth.md).

## Why adaptation and joint measurements obey the upper bound

For an independently uniform frame let \(J_t\) be the unnormalized two-slot Choi operator. Its positive spin-one sector \(P_1\), the antisymmetric part of two traceless Pauli vectors, has eigenvalue \(k t\) with \(k=2q^2/3\). All other support at \(0<t<1\) is already present in \(J_0\). The signed ensemble is block diagonal between these sectors. Denote the supports of \(J_0,J_t\) by \(S_0,S\), respectively.

Fix the classical lag transcript of a conclusive outcome for \(i\). Each row must align one different rival. In the row aligning rival \(j\), any component in \(S_0\), with arbitrary components in \(S\) at the other rows, lies in the support of the complete rival experiment. Positivity and the zero-error requirement force the effect \(E\) to annihilate that entire subspace. This holds for every row. Thus only the tensor of all \(m\) odd sectors contributes, with weight \(\prod_\ell k t_i(\Delta_\ell)\). For a continuous choice of lags the same argument applies almost everywhere to the positive effect measure of the classical transcript.

The ordinary one-pair certificate factors \(R=P_1+U\) with \({\rm ran}\,U\subseteq S_0\). The successive causal trace bounds on \(kRR^\dagger\) give a contraction of at most \(9q^2/16\) with a normalized two-call tester. They hold as operator inequalities with arbitrary memory at both ends. Replacing \(P_1^{\otimes m}\) by \(R^{\otimes m}\) after \(E^{1/2}\) is exact, since every correction term has at least one factor in \(S_0\). Summing the positive conclusive effects over candidates and lag records gives a subtester. Contract its last pair with \(kRR^\dagger\), apply the causal bound, and continue backwards. This gives

\[
\sum_i\frac{\Pr_i(\text{correct conclusive})}{H_i}
 \ \le\ (9q^2/16)^m .
\]

The same argument for the bare switch uses \(k P_1\) directly. Contracting its three normalized antisymmetric Pauli vectors with the switch gives Kraus operators proportional to \(Z_{\rm control}\otimes\sigma_j/\sqrt2\). Their squared sum before multiplication by \(k\) is \(3I/2\). The analogous normalized cost is \(q^2\) per pair. Minimizing over \(i\) gives the two upper bounds above. Independent frames are essential for the tensor-product support argument.

An ordinary receiver may also coherently choose a forward pulse angle from zero to \(\arcsin\sqrt q\) in each call. The one-pair certificate lifts by applying its program embedding to both \(P_1\) and \(R\); the correction's range remains in the lifted aligned support. The same backward contraction replaces \(9q^2/16\) by \(q^2 M(q)\), where \(M=9/16\) up to \(q=2/3\) and \(M=1/(4q)+1/[16(1-q)]\) for \(2/3<q\le8/9\). The bound remains exact in the first range because the fixed-area tester attains it. All program modes share each contact’s sampled polarity. [Forward-angle embedding and operator inequalities](precessing-noise-director.md)

## Three lines within one octave

Set \(s=1/4\), so \(\beta=30^\circ\), and \(L=4\pi/\omega_0\). The table gives the best number of whole periods of each rival. Each row describes the two lags used when that line is selected for testing.

| Selected line | Rival \(\omega_0\) | Rival \(\sqrt2\,\omega_0\) | Rival \(\sqrt3\,\omega_0\) |
|---|---:|---:|---:|
| \(\omega_0\) | — | 2 | 1 |
| \(\sqrt2\,\omega_0\) | 1 | — | 3 |
| \(\sqrt3\,\omega_0\) | 2 | 2 | — |

| Maximum single-contact kick probability \(q\) | Switch | Ordinary fixed area | Ordinary coherent forward area |
|---|---:|---:|---:|
| \(3/4\) | 5.578774% | 1.765159% | \(\le 1.898333\%\) |
| \(2/3\) | 3.482801% | 1.101980% | 1.101980% |

With \(q=3/4\), cutting the cap to one slowest period per pair reduces the switch yield to 2.388730%. The [standalone checker](check_director_line_recurrences.py) enumerates every allowed recurrence and encloses the trigonometric probabilities by rational Taylor bounds.

This is a fixed-deadline result with an inconclusive outcome. Repeating the same optimal two-pair block at \(q=3/4\) until success takes about 35.85 pairs on average for the switch when both pairs are charged on every attempt. A receiver allowed an unrestricted stopping time can redesign its strategy after exclusions. Exact zero error also depends on exact coincidences. Frequency intervals, unknown timing offsets and any unheralded dark background generally require a nonzero wrong-line budget.
