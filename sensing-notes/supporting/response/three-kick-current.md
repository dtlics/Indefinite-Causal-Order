# Reading the handedness of an independent qutrit noise channel

Three uses of the same noise channel can reveal the sign of its two generators’ commutation phase. Every one-use or two-use experiment is exactly blind in the hidden-frame model below. With three uses, the optimal parallel receiver reaches **54.996%** success, and the optimal ordinary circuit with arbitrary intermediate quantum memory lies between **61.3835% and 61.3842%**. Superposing two cyclic orders reaches **62.5%**. Superposing all three reaches **64.4338%**, the optimum for any three-use measurement with the stated access. The three-route measurement also gives a classical outcome that contains all the available information about the sign.

This is an \((A,A,A)\) channel-characterization task. The individual noise events are independent conditional on a shared apparatus setting. The inferred sign describes the algebra of two mode transformations, while a [three-state rotary current](../../02-open-systems/three-state-cycle-current.md) describes directional correlations of a changing specimen. Cyclic order superpositions have been studied for communication through identical depolarizing channels and implemented on a programmable photonic chip. Multiple uses of an identical noisy channel have also been studied for estimating continuous rotation parameters. The observable and the ordinary receiver limits here concern a separate discrimination task. [Cyclic-order communication theory](https://doi.org/10.1103/PhysRevLett.127.190502) · [Four-channel photonic experiment](https://doi.org/10.1038/s42005-026-02698-1) · [Noisy metrology with several channel uses](https://doi.org/10.1103/PhysRevResearch.5.033198)

## Two kinds of random kicks

Let \(Z|j\rangle=\omega^j|j\rangle,\ X|j\rangle=|j+1\bmod3\rangle,\ \omega=e^{2\pi i/3}\). A sign \(h=\pm1\) persists across the experiment. Each fresh packet has a private common Haar basis \(H\in SU(3)\). Each of its three slots independently applies
\[
 A=HZH^\dagger\quad\text{with probability }p,\qquad
 B=HX^hH^\dagger\quad\text{with probability }q=1-p.
\]
Thus \(AB=\omega^hBA\). The ports give opaque forward calls to the same mixed channel. One occupied use of each port is charged. For coherent order control, each named port retains its random operation across its possible paths. There is no accessible inside-the-box record of the realized matrix or frame. Assume \(p>1/2\) marks the more frequent named generator. Swapping \(p\leftrightarrow q\) and \(h\leftrightarrow-h\) gives the same ensemble after a common basis change; a convention or calibration of the more frequent generator matters.

Each of \(A,B\) has the same one-gate orbit. On two uses the identical-draw words have that common repeated-gate law, and the two distinct-draw words \(AB,BA\) occur with equal probability \(pq\). Their orbits exchange upon reversing \(h\). The complete two-slot law is therefore the same for both signs, including a measurement using a coherent superposition of orders.

For three uses, let \(\Gamma_h\) be the normalized ensemble with two copies of \(A\), one of \(B\) and a uniformly random minority position. Conditional on two copies of \(B\) instead, relabel the majority as the first generator. Its commutation sign then reverses. The two ordered generators, including their unitary phases, are simultaneously conjugate to \(Z,X^{-h}\). Indeed, for \(UV=\omega^sVU\) and an eigenvector \(Uv=v\), the columns \(V^{sj}v\) form a \(U\) eigenbasis in which \(V=X^s\). The all-equal words have the same repeated-gate ensemble \(\Gamma_0\). Consequently the whole experiment is
\[
 {\cal P}_h=(p^3+q^3)\Gamma_0+3p^2q\,\Gamma_h+3pq^2\,\Gamma_{-h}.
\]
Put \(b=3pq(2p-1)\). Every tester's signed output difference is \(b\) times its difference between \(\Gamma_+\) and \(\Gamma_-\). No measurement, however general, can have total-variation distance greater than \(b\). The largest \(b=1/(2\sqrt3)\) occurs at \(p_*=(1+1/\sqrt3)/2\); the numbers on this page use \(p_*\).

## The three orders read all the signal

Prepare the route in \((|0\rangle+|1\rangle+|2\rangle)/\sqrt3\), with any target state. For a particular realized word \(U_1U_2U_3\) in matrix-product notation, let route \(j\) apply its \(j\)-place cyclic shift. If the word contains \(k\) copies of \(B\), moving a leading \(A\) past the rest removes phase exponent \(hk\). Moving a leading \(B\) instead adds \(h(3-k)\), equal to \(-hk\bmod3\). The three target outputs thus agree up to scalar phases. A three-point Fourier readout, with the outcome sign convention fixed in calibration, returns \(m=hk\bmod3\) with certainty on that word. Its distribution is
\[
 \Pr(m=0)=p^3+q^3,\qquad
 \Pr(m=h)=3p^2q,\qquad \Pr(m=-h)=3pq^2 .
\]
The resulting distance is \(b\), exactly the universal upper bound. A balanced two-route switch comparing any two of these orders retains a control qubit. Its two nontrivial pure phase states have distance \(\sqrt3/2\), so its success is \(1/2+\sqrt3 b/4\); the full Fourier readout gives \(1/2+b/2\).

The mark also suffices to simulate an entire packet for an arbitrary receiver. Given \(m=0,+1,-1\), sample the corresponding gate ensemble \(\Gamma_0,\Gamma_+,\Gamma_-\). Its conditional law is independent of \(h\). For independently refreshed packets this reproduces any further quantum processing, including adaptive use and unfinished packets held in memory. The ideal optimal decision from \(N\) packets is therefore to ignore zero marks and take the majority of the remaining signs. At \(p_*\), half of packets have a nonzero mark and a nonzero mark has probability \(p_*\) of being correct. **Fourteen packets yield 94.780% and fifteen yield 95.372%** equal-prior success, giving an exact 15-packet threshold. This is a global optimum across permitted receivers; a separate ordinary many-packet lower bound would be needed to establish a discrimination-rate separation.

## What ordinary circuits can do

| Three forward calls at \(p_*\) | One-packet success |
|---|---:|
| Optimal simultaneous probes, arbitrary references and full joint readout | 54.9964% |
| First two kicks concatenated, optimal two-gate sequential test | 58.3333% |
| Three-qutrit circuit with two cyclic permutation phase gates | 60.2982% |
| Optimal chronological circuit, any ancillas and intermediate instruments | 61.3835%–61.3842% |
| Two cyclic paths / all three cyclic paths | 62.5000% / 64.4338% |

The parallel optimum requires a coherent purification supported on both the mixed-symmetry and antisymmetric input sectors. Applying one kick to each leg of a fully antisymmetric three-qutrit state by itself gives no signal even with an arbitrary final measurement. If \(U\) appears twice and \(V\) once, its output is a single local \(VU^\dagger\) on the odd leg of that state, up to the common determinant. The common frame twirls \(VU^\dagger\) over a single orbit for both signs. [Exact parallel optimum and verifier](three-kick-parallel.md)

For a stronger chronological circuit, group the first two kicks into \(G=U_2U_1\) and let \(D=U_3\) act separately. In a two-\(A\) word, \(GD=\omega^{-h}DG\) at every minority position. A two-\(B\) word has the opposite relation. The grouped pair has the corresponding [two-gate Weyl orbit](stationary-qutrit-weyl.md). Its optimal two-slot chronological test has conditional distance \(1/\sqrt3\), giving success \(7/12\).

An explicit receiver with two known gates does better. Prepare three qutrits in \(|\epsilon\rangle=\sum_{ijk}\epsilon_{ijk}|i,j,k\rangle/\sqrt6\). Apply each of the three unknown kicks, in ordinary time order, to the first physical qutrit. Between the calls apply
\[
 T_1=(-21I+70C+30C^2)/79,\qquad
 T_2=(35I+14C-10C^2)/39,\qquad C|i,j,k\rangle=|j,k,i\rangle.
\]
These are unitary phase gates in the cyclic-permutation basis. For each integer coefficient triple its squared norm is the denominator squared and the sum of cyclic neighboring products vanishes. Measure \(C\) after the last kick. All known operations commute with \(H^{\otimes3}\) and the input is invariant, so the calculation holds for every frame. In the two-\(A\) branch with \(h=+1\), the probabilities of \(1,\omega,\omega^2\) are \((4597376,421121,13966625)/18985122\). The opposite sign exchanges the last two entries. This gives conditional distance \(752528/1054729\) and one-packet success \(0.60298196\). [Exact finite receiver calculation](check_three_kick_current.py)

For arbitrary chronological circuits, independent feasible tester and dual certificates bound the conditional distance by \(0.78867373<D_{\rm ord}<0.78871790\). They include arbitrary quantum memory through all three uses. The narrow interval gives the table's success range without assuming a closed-form optimum. With independent survival \(\eta\), an uninformative erasure flag and a uniform visibility \(V\) multiplying every off-diagonal route element, the full three-route score is \(1/2+\eta V b/2\). Thus **\(\eta V>0.788718\) suffices to exceed every ideal ordinary circuit**. At 85% it gives 62.269%. The two-route receiver requires \(\eta V>0.9108\) for the same certified comparison. [Three-use chronological certificate](three-iid-qutrit-certificate/README.md)

A hardware test would need three coherent routes through the same three unmonitored random kicks, with path-independent Kraus records and a calibrated three-mode Fourier readout. The aperture count and the survival and visibility of each route enter the comparison. In a calibrated frame, a Bell query identifies both the Weyl label and, upon an \(X^h\) kick, its sign. Three ordinary calls then already reach \(1-p_*^3/2=75.47\%\). More queries on a frame held across many packets, a usable conjugate-mode port or direct access to the device calibration are different physical resources.

## A cyclic readout in any dimension

For \(d\ge3\), replace \(\omega\) by \(e^{2\pi i/d}\) and make \(d\) independent uses of the same \(d\)-mode channel at one common hidden frame. With \(k\) shift kicks in a word of length \(d\), every left cyclic shift contributes the same phase \(\omega^{-hk}\), by the same counting argument. A Fourier measurement on its \(d\) cyclic orders reads \(m=hk\bmod d\). If \(K\sim{\rm Binomial}(d,1-p)\), set \(w_j=\Pr(K\bmod d=j)\); only \(K=0,d\) coincide. The optimal unrestricted \(d\)-call success for choosing \(h=\pm1\) is
\[
 P^*=\tfrac12+\tfrac14\sum_{j=0}^{d-1}|w_j-w_{-j\bmod d}|.
\]
Indeed, when \(0<j<d\), the conditional law for \(h=+,K=j\) is the same as for \(h=-,K=d-j\) after swapping the two generators. A common unitary change of frame equates the oriented Weyl pairs. For \(j=0\) both homogeneous words have the same one-generator orbit. The classical mark can therefore simulate the entire oracle as above. At even \(d\), the mark \(d/2\) is also uninformative about the sign. The fixed-order numerical separation on this page was certified for \(d=3\). [Cyclic-word and binomial checks](check_three_kick_current.py)

