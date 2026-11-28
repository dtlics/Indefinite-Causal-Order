# Extracting a phase mark from two stationary qubit ports

Two stationary qubit gates can put an unknown spatial sign table \(S|j\rangle=s_j|j\rangle\) on an address register. The switch heralds the exact mark with probability \(q\). An ordinary receiver using the same address at both forward contacts can also herald it, with optimal probability **\(9q/16\)** in the address-independent spin-instrument class defined below. Its other outcomes can disturb the address. If the private assignment of roles at the pixels persists, an ordinary receiver recovers the mark with an average of **\(1/q+2\) packets**, including all retries. This gives ordinary square-root search for a unique reversed site. A search lower bound against arbitrary chronological receivers with freshly drawn roles remains open in this stationary qubit model. Separate designs use higher-dimensional stationary mode masks or two time-dependent scalar phase arrays. [Stationary masked-search model](../../05-oracles/stationary-masked-search.md) · [Scalar four-link model](scalar-push-pull-search.md)

## Stationary gates

Let \(Z,G\) be Pauli matrices along a uniformly sampled common orthogonal frame, and let \(b_j\) be a private fair bit at each address. The phases \(x_j\), common piston \(\zeta\), and amplitude \(u\) belong to the same packet. Let \(q=\mathbb E\sin^2u\) with \(0<q<1\). The ports realize

| Role at address \(j\) | \(A_j\) | \(B_j\) |
|---|---|---|
| \(b_j=0\) | \(x_j Z\) | \(\zeta\bar x_j e^{-i s_j uG}\) |
| \(b_j=1\) | \(x_j e^{+i s_j uG}\) | \(\zeta\bar x_j Z\) |

Anticommutation gives \(B_jA_j=\zeta Z e^{+i s_j uG}\) and \(A_jB_j=\zeta Z e^{-i s_j uG}\), independent of \(b_j\). Adding and subtracting the two order amplitudes yields the identity or \(S\) on the address, with probabilities \(1-q\) and \(q\). The output mode and its internal frame are common across addresses in each flagged outcome.

## A chronological receiver with four resolved outcomes

Prepare two Bell pairs. Query \(A\) on one pair and \(B\) on the other at the same coherent address. Denote normalized operator-state vectors by \(|I\rangle,|Z\rangle,|G\rangle\); these three vectors are orthogonal. Up to a common piston the two role-dependent target outputs are

\[
\begin{aligned}
b_j=0 &: \quad \cos u\,|Z,I\rangle-i s_j\sin u\,|Z,G\rangle,\\
b_j=1 &: \quad \cos u\,|I,Z\rangle+i s_j\sin u\,|G,Z\rangle.
\end{aligned}
\]

Resolve the number of traceless factors and, without identifying the port holding an identity, measure symmetry under exchange of the two operator-state registers. Both measurements are independent of the hidden frame. Put \(L_b|j\rangle=(-1)^{b_j}|j\rangle\). All four records report exactly which address operation occurred, in the following sense: the exponents are public and the diagonal pattern \(b\) is private.

| Traceless factors | Exchange symmetry | Address operation | Probability |
|---|---|---|---:|
| One | Symmetric | \(I\) | \((1-q)/2\) |
| One | Antisymmetric | \(L_b\) | \((1-q)/2\) |
| Two | Antisymmetric | \(S\) | \(q/2\) |
| Two | Symmetric | \(S L_b\) | \(q/2\) |

The surviving internal state depends on the frame and the record but is common across the address register. The formulas therefore also hold when the address is entangled with stored data. If \(b\) is drawn independently for every packet and pixel, averaging an unresolved \(L_b\) completely dephases the address. Counting only the successful records would miss this cost.

## Exact clean-mark probability with forward same-address spin processing

Here the address controls both black boxes at the same location and is otherwise untouched. The receiver can prepare any target and ancillas, apply a common chronological spin operation between the visits, and measure a common success instrument afterward. Success must implement \(S\) on arbitrary entangled address states for every sign table and role pattern. These restrictions admit more general instruments than the two Bell pairs. They exclude protocols that move among logical addresses, combine forward and adjoint polarities, or first identify a particular marked site under a search promise.

For success independent of \(b_j\), both one-traceless terms in the displayed states must be rejected: each carries an amplitude independent of \(s_j\). In the two-traceless sector the projections from \(|Z,G\rangle\) and \(|G,Z\rangle\) must have opposite signs. The orbit of their symmetric sum spans the five-dimensional symmetric traceless tensor representation. The antisymmetric tensors span a three-dimensional vector representation with projector \(P\). The other possible scalar sectors have zero overlap with the two-traceless signal since \(Z\) and \(G\) are orthogonal. Averaging the success effect over the common rotation keeps its success probability and leaves a scalar weight \(wP\) on the useful space. Its conditional acceptance on \(|Z,G\rangle\) is \(w/2\).

In the normalized operator-state convention, a rotation-averaged chronological tester obeys \(T=T_3\otimes I_4\), \(\operatorname{Tr}_3 T_3=2I_{12}\), using leg order \(A_{\rm in},A_{\rm out},B_{\rm in},B_{\rm out}\). The integer-rational certificate supplies a positive \(T_3\) with \(PT^{-1}P=(8/9)P\), hence \(T\succeq(9/8)P\). A complementary positive matrix \(Y\) has \(\operatorname{Tr}(PY)=1\), \(\operatorname{Tr}_4Y=D_{12}\otimes I_3\) and \(2\operatorname{Tr}D_{12}=9/8\). Thus \(w\le\operatorname{Tr}(TY)=9/8\), with equality attained. A dilation of the tester followed by a success contraction with effect \((9/8)P\) implements the same projected vector for both roles, so the bound also certifies coherent transfer of the gate. [Exact primal and dual](check_stationary_role_herald.py)

## When role assignments last longer than one packet

Keep the four-outcome Bell receiver and write each output as \(S^a L_b^r\). The two bits are independent, with \(a\) Bernoulli of mean \(q\) and \(r\) fair. If the roles persist while other settings refresh, repeat forward packets until the accumulated exponents modulo two first equal \((1,0)\). All byproducts then cancel on the unknown data. No address is measured. Successive calls to this routine can use the same roles or freshly assigned roles between completed calls.

The mean hitting time from \((0,0)\) is \(1/q+2\). For example, let \(x,y\) be the expected additional attempts with accumulated \(a\)-parity 0 or 1, respectively, before stopping. A nonterminal state with \(a\)-parity 1 necessarily has \(r\)-parity 1. At the next packet the new \(r\)-parity is fair, so \(x=1+(1-q)x+qy/2\) and \(y=1+qx+(1-q)y/2\). With \(q=0.21657244\), 25 repaired marks in 215 packets find one reversed site among 1,024 with probability at least 95.15%; 50 in 400 packets give at least 95.20% among 4,096. Timeouts count as failures.

Independent slow role drift has a quantitative cost. Suppose each pixel flips its role with probability \(\delta\) at each packet boundary. Within one repaired mark, let \(K\) be the number of boundaries with cumulative \(r\)-parity 1. Only flips at those boundaries contribute a residual diagonal phase. Conditional on the public history, independent pixel flips multiply off-diagonal address elements by \((1-2\delta)^{2K}\). Since \(r\) is fair on every attempted packet and zero at the terminal boundary, \(\mathbb E K=(1/q+2)/2\). A hybrid comparison gives a success-probability penalty at most \(2\delta t(1/q+2)\) for \(t\) effective Grover marks without an attempt cap. This establishes a sufficient stability scale of order \(1/\sqrt M\) per boundary. A calculation with the deadline included gives **at least 95.12%** in 216 packets for 1,024 sites and **at least 95.19%** in 403 packets for 4,096 sites when \(\delta=10^{-5}\). This evaluates the four-outcome receiver; the optimal receiver under rapid role drift is an open question. [Four outcomes and repeat-until-success checks](check_persistent_role_repair.py)
