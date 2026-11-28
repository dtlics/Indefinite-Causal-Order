# One photon, a fragile specimen and a finite number of visits

A specimen accepts one of two orthogonal input modes. Whichever mode it accepts emerges in **the same output mode**. Can a probe identify the accepted input while leaving the specimen intact? With perfect transmission in the accepted mode, an ordinary three-mode interferometer succeeds with probability **\(2046/2047=99.9511\%\) in ten visits**. It issues a correct answer on every surviving run. If the accepted input transmits with 90% probability on each visit, ten visits give **89.9831%** success, close to the unlimited-visit ceiling of 90%.

These are exact optima under the stated optical model. All visits use the same specimen. The apparatus never needs to know which hypothesis is true when programming an intermediate operation.

## Specimen, damage and dwell

Let $a,b$ be orthogonal incident modes and $o$ a collected output. Conditional on survival, the sample's one-particle transmission matrix is one of

$$
T_0=\sqrt t\,|o\rangle\langle a|,\qquad
T_1=\sqrt t\,|o\rangle\langle b|,\qquad 0<t\le1.
$$

Here $t$ is an **intensity transmission**. The orthogonal input is absorbed. The accepted input is absorbed with probability $1-t$. A third mode $R$ bypasses the specimen and retains its phase. The first absorption destroys the specimen. An intact answer is valuable only if it occurs before such an absorption. Assume a passive linear action, fresh vacuum loss modes, calibrated phases and ideal routing and detection. Fix a maximum of $N$ sequential encounters.

Put $h=t/2$ and $G_N=\sum_{k=1}^N h^k$. The largest guaranteed probability of a correct unambiguous intact report, which also maximizes equal-prior mean success, is

$$
\boxed{\quad q_N=\frac{2G_N}{1+G_N}
=t\,\frac{1-(t/2)^N}{1-(t/2)^{N+1}}.\quad}
$$

| Intensity in accepted mode | One visit | Two visits | Four visits | Ten visits | Unlimited visits |
|---|---:|---:|---:|---:|---:|
| 100% | 66.6667% | 85.7143% | 96.7742% | 99.9511% | 100% |
| 99% | 66.2207% | 85.0591% | 95.9065% | 98.9558% | 99% |
| 90% | 62.0690% | 78.9713% | 87.9320% | 89.9831% | 90% |

At $t=1$, failure is exactly $1/(2^{N+1}-1)$. At fixed $t<1$, extra visits shrink the gap to the ceiling $t$ exponentially in $N$. The finite-transmission ceiling also follows from the general matrix criterion for an intact decision. [General intact-decision frontier](intact-decisions.md)

## A fixed passive receiver

The receiver starts with one photon in $R$. Write $H=(a+b)/\sqrt2$, $D=(a-b)/\sqrt2$. Before visit $j$ the intact states have the form $r_{j-1}|R\rangle\pm z_{j-1}|o\rangle$. The common reference amplitude and signed return amplitude are real in a calibrated phase convention. Initially $r_0=1,z_0=0$.

Set $r_N^2=G_N/(1+G_N)$ and prescribe a real injected amplitude at each visit,

$$
A_j=\frac{\sqrt{1-r_N^2}}{\sqrt{G_N}}\,h^{(N-j+1)/2},\qquad 1\le j\le N.
$$

The sum of the $A_j^2$ is $1-r_N^2$. The apparatus takes amplitude $A_j$ from the reference into $D$ and routes the returning mode $o$ into $H$. In particular, with $s_j=A_j/r_{j-1}$, $k_j=\sqrt{1-s_j^2}$, the following columns specify a full lossless unitary. The third input $e$ is the unused orthogonal mode.

$$
|R\rangle\mapsto k_j|R\rangle+s_j|D\rangle,\qquad
|o\rangle\mapsto |H\rangle,\qquad
|e\rangle\mapsto-s_j|R\rangle+k_j|D\rangle .
$$

The sample then returns $\pm z_j$ in mode $o$, where

$$
r_j^2=r_{j-1}^2-A_j^2,\qquad z_j=\sqrt h\,(A_j+z_{j-1}).
$$

The injected amplitudes were chosen proportional to their coefficients in the final sum for $z_N$. This gives $z_N^2=G_N(1-r_N^2)=r_N^2$. The two intact states are therefore $r_N(|R\rangle+|o\rangle)$ and $r_N(|R\rangle-|o\rangle)$. One balanced beamsplitter separates them with zero error. Their shared squared norm is $q_N$. The only missing probability is physical absorption. No intermediate measurement, active gain, repeated specimen preparation or indefinitely long cavity pulse is required.

## Why more general probes cannot improve the probability

Purify all controls and follow the unnormalized surviving rays $\psi_0,\psi_1$. Write $\xi=(\psi_0+\psi_1)/2$, $\zeta=(\psi_0-\psi_1)/2$. A control independent of the specimen preserves their norms when all auxiliary outputs are retained. In the one-particle sample sector the next surviving components satisfy

$$
\xi'_o=\sqrt h\,(\xi_H+\zeta_D),\qquad
\zeta'_o=\sqrt h\,(\xi_D+\zeta_H).
$$

The subscripts denote components in the indicated mode, possibly carrying arbitrary quantum memory. The components in the bypass pass unchanged. For $j\ge1$ define $E_j=\|\xi_j\|^2+\|\zeta_j\|^2/G_j$. Use $\|x+y\|^2\le(1+G_j)(\|x\|^2+\|y\|^2/G_j)$, $G_{j+1}=h(1+G_j)\le1$, and $G_{j+1}\ge G_j$. Applying these inequalities to the two displayed components and the bypass gives $E_{j+1}\le E_j$. At the first visit $\zeta_0=0$ and $G_1=h$, so $E_1\le1$.

This bound allows arbitrary photon number in the specified sample modes. In a sector with $n\ge1$ incident photons the only intact input under hypothesis zero is $|n_a\rangle$, and under hypothesis one it is $|n_b\rangle$. These two orthogonal rays both return $|n_o\rangle$ with amplitude $t^{n/2}$. The same two-component inequality applies to their symmetric and antisymmetric combinations with coefficient $h_n=t^n/2\le h$. All remaining inputs in that sector have zero intact component. Distinct surviving photon numbers are orthogonal, and the zero-incident-photon sector is the common bypass. Thus the norm bound adds across sectors even when the incident photon number is in superposition. Adaptive stopping may be padded with vacuum visits up to the fixed maximum.

At the end let $c_i$ be the probability of reporting the correct label while intact. For an unambiguous receiver the two conclusive outcome spaces are disjoint. They contribute $(c_0+c_1)/4$ to each of $\|\xi_N\|^2$ and $\|\zeta_N\|^2$. Consequently $1\ge E_N\ge (c_0+c_1)(1+1/G_N)/4$, which bounds mean success, and hence worst-case success, by $q_N$.

The same argument gives the finite-error frontier for a required **common guaranteed reporting probability**. Let $B$ be the classical overlap of the two desired conditional report laws. Their contribution to the real overlap of the two surviving reported states is at most $B\sqrt{c_0c_1}$. This gives

$$
q_N(B)=\frac{2G_N}{(1-B)+(1+B)G_N}.
$$

To attain it, choose the final reference strength so that $z_N^2/r_N^2=(1-B)/(1+B)$, using the same schedule formula with this revised $r_N$. The normalized survivors have overlap $B$ and can be measured to produce the required conditional laws. At $B=1$ the common report law needs no specimen exposure.

## Physical interpretation

The model describes a polarization- or spatial-mode-selective **absorbing coupler** whose two possible selected inputs feed the same coherent output. The output light can reveal which hypothesis was present even while both surviving histories share a return mode. Subsequent passive rotations use that coherent distinction to put less light into the wrong input. A polarizer whose two possible orientations leave distinguishable output polarizations has a different transfer matrix. A harmless reflected port also changes the resource calculation if the experiment can collect it.

Maximum dwell here means number of encounters. Applying the result to a laboratory instrument requires the return time, routing loss and visibility of all $N$ visits. The 90% and 99% rows explicitly model absorption in the accepted input and still assume an ideal output-mode match and reference arm. These comparisons give an ordinary causal benchmark for a proposed quantum switch operated with the same physical access. [Scalar absorption-free discrimination](https://doi.org/10.1103/PhysRevA.63.032105)

The standard-library verifier propagates both hypotheses through complete three-mode unitaries, checks loss and survival at every encounter, and independently evaluates the optimum with rational arithmetic. [Reproduce the finite-visit results](check_safe_ray_receiver.py)
