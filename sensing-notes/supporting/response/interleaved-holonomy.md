# Precision of interleaved four-link measurements

Suppose an ordinary receiver can start several independent four-link exposures, keep quantum memory and finish them in any causal order. At each exposure it must choose which site comes first before its first interaction with that exposure. With a real mean Wilson fringe \(w\), its Fisher information from \(N\) exposures is at most

\[
F_N(w)\le \frac{4N}{d^2(1-w^2)}.
\]

A two-contact Bell measurement recovers the full switched fringe with probability \(1/d^2\) per exposure. Thus the ordinary cost for a pair of fixed distinct real fringes is \(\Theta(d^2)\) even with overlapping exposures. The construction and bound require independent masks across exposures. They count occupied contacts and allow both ordinary contacts in the same clock window. [One-exposure model and optimum](fixed-order-holonomy.md) · [Noncentral Wilson sensing example](../../03-models/noncentral-wilson-sensing.md)

## A phase put on one small part of each exposure

At the early time the two site matrices are \(X,Y\), and at the late time they are \(ZY^\dagger, Z H X^\dagger\). The three masks are independent Haar \(U(d)\), and \(H\) is an independent unitary of conjugation-invariant law with \(\mathbb E H=wI\). An ordinary receiver may use either polarity, coherently bypass calls or entangle their times with memory. Each ket history uses each site at most once. For the moment take \(A\) first at every exposure. In a calculation with an artificial scalar \(H=zI\), \(|z|=1\), change variables to independent Haar \(W=XY^\dagger,Y,Q=ZY^\dagger\). The four matrices become \(WY,Y,Q,z QW^\dagger\).

Purify the classical randomness by putting the amplitude as a function of the masks in \(L^2(W,Y,Q)\) with Haar probability measure. Under the three independent scalar rotations of the matrices \(X,Y,Z\), each route acquires a triple of integer phase exponents. Distinct triples are orthogonal in this environment. The only repeated triples come from the same-time schedules EE and LL. One pair has polarities \((+,-)\) and the other has \((-,+)\). All other triples have a common power of \(z\), removable by a phase on that environmental subspace. The one-exposure calculation proves that the role of any isotropic \(H\) here depends only on \(w\). In an interleaved experiment, fixing the masks and gates of the other exposures makes them known operations of an enlarged receiver. The same replacement therefore applies. [One-exposure proof](fixed-order-holonomy.md)

* For \((+,-)\), conditional on \(W\), the EE amplitude contains \(Y^\dagger K(WY\otimes I)\), and the LL amplitude contains \(\bar z W Q^\dagger LQ\). Here and below the site matrices act as identity on all memory. Multiply the environmental functions independent of \(Y\) by \(z\). This removes the phase from all LL amplitudes. Only the \(Y\)-average of EE now carries \(z\).
* For \((-,+)\), EE contains \(YKY^\dagger W^\dagger\) and LL contains \(z QW^\dagger L Q^\dagger\). Multiply functions orthogonal to the \(Q\)-independent subspace by \(\bar z\). Only the \(Q\)-average of LL retains \(z\).

Both changes act only on the inaccessible environment and are fixed projectors, regardless of the gates \(K,L\) in the receiver. Haar averaging on a variable commutes with the scalar-phase sector projectors. In the first case the selected coefficient acts as \(I\otimes T(W)\), where \(T(W)=d^{-1}\operatorname{Tr}_{\rm site}[K(W\otimes I)]\). Writing \(K_{ab}\) for its site blocks gives

\[
\mathbb E_W T(W)^\dagger T(W)=d^{-3}\sum_{a,b}K_{ab}^\dagger K_{ab}\preceq I/d^2.
\]

The inequality uses \(K^\dagger K\preceq I\), allowing a trace-decreasing choice of the second pulse. The second selected coefficient obeys the same bound with \(T(W)=d^{-1}\operatorname{Tr}_{\rm site}[(W^\dagger\otimes I)L]\). The selected incoming alternatives, early positive \(A\) and late negative \(A\), are exclusive parts of the first contact. Their squared norms sum to at most the input squared norm. Thus for one exposure the entire coefficient of \(z\), including arbitrary memory, has squared operator norm at most \(1/d^2\).

## Normalization controls the cross terms between exposures

For the full experiment choose an independent artificial phase \(z_i\) for each exposure. Apply its own environmental changes just described. Complete the receiver, including intermediate measurements, to an isometry with copies of all classical records. The resulting isometry is affine in each phase separately,

\[
V(\mathbf z)=\sum_{b\in\{0,1\}^N} \left(\prod_i z_i^{b_i}\right)C_b.
\]

This follows by expanding the ordinary gate sequence in its routing and polarity histories. For fixed masks at all other exposures, the local projectors remove every phase except the one on the selected coefficient. The projectors on independent exposure environments commute, so the conclusion holds simultaneously for all exposures. Normalization on the whole phase torus implies, by taking each Fourier coefficient of \(V^\dagger V=I\),

\[
\sum_{b-a=t} C_a^\dagger C_b=\begin{cases}I & t=0,\\0 & t\ne0.\end{cases}
\]

The same construction permits the receiver to **choose the first site classically and adaptively**. Retain the first-site commitments in a classical record. When \(B\) comes first, swap site names by using \(X'=Y,Y'=X,Z'=ZH,H'=H^\dagger\), which preserves the required independent mask laws. For the auxiliary torus experiment supply the conjugate scalar upon a \(B\)-first commitment so the relabeled scalar is \(z_i\). This is a normalized experiment for every choice of artificial phases because the receiver commits to a first site before its first unknown action. The changes of Haar variables and environment bases may be controlled on the retained record. Averaging the artificial scalars over \(\{+1,-1\}\) gives exactly the desired real-fringe experiment for either commitment. The argument permits classical order choices and retains coherent time and polarity choices within that order. Superposing the two site orders falls outside this receiver class.

Put \(v_0(w)=|0\rangle\), \(v_1(w)=w|0\rangle+\sqrt{1-w^2}|1\rangle\). Replacing each monomial by \(\bigotimes_i v_{b_i}(w_i)\) gives a purification \(\widetilde V\) of the physical real-fringe output. Indeed, its cross factor at an index where \(a_i\ne b_i\) is \(w_i\), exactly the mean of an independent scalar sign. If \(i\ne j\), a term in \((\partial_i\widetilde V)^\dagger\partial_j\widetilde V\) can survive only with \(t_i=-1,t_j=+1\), because the derivative of \(v_1\) is orthogonal to \(v_1\), and \(v_0\) is constant. At all other indices its coefficient is \(\prod_{k\ne i,j} w_k^{|t_k|}\), the same for every pair with a given difference \(t\). The Fourier identity makes the whole cross term vanish.

For the diagonal term, \((1-w_i^2)(\partial_i\widetilde V)^\dagger\partial_i\widetilde V\) equals the expected squared coefficient of \(z_i\) in \(V(\mathbf z)\). To obtain this expectation, draw the other \(z_k\) independently from \(\{+1,-1\}\) with means \(w_k\) and take the coefficient's adjoint times itself. The other exposures' environment basis changes are unitary, independent of \(z_i\), and can be removed when taking that norm. Condition on their physical masks. Everything except exposure \(i\) is now a known, possibly interactive receiver operation. The single-exposure coefficient bound is \(I/d^2\) even with these operations between its two contacts. Summing over the first-site instrument and averaging over the other masks preserves the bound. Along \(w_i=w\) the pure-state Fisher information is at most four times the squared derivative norm. Discarding environments can only decrease it, giving the stated bound.

## Finite hypotheses and an attainable measurement

The Bures angle between the two receiver outputs is at most \(\sqrt{N}\,|\arcsin w_1-\arcsin w_0|/d\), by integrating half the square root of the Fisher information. Thus equal-prior correct probability \(p\) requires

\[
N\ge \frac{d^2\arcsin^2(2p-1)}{(\arcsin w_1-\arcsin w_0)^2}.
\]

For \(d=16\), \(w_{0,1}=\mp\sqrt3/2\), 95% success requires **at least 74 ordinary exposures**, allowing interleaving as above. When each exposure must finish before the next starts, the finite overlap recurrence gives the stronger **113**. [Completed-exposure comparison](fixed-order-holonomy.md)

An ordinary receiver can attain the dimension dependence. Send half of a normalized maximally entangled pair through \(A\) then \(B^\dagger\), in a balanced superposition of EE and LL. Project it back onto the same Bell state. The two return amplitudes are \(\operatorname{Tr}(Y^\dagger X)/d\) and \(\operatorname{Tr}(XH^\dagger Y^\dagger)/d\). Both have mean squared magnitude \(1/d^2\). Their mean cross product is \(w/d^2\), by the first Haar moment for \(Y^\dagger X\). Therefore return is a parameter-independent herald of probability \(1/d^2\) that leaves the timing qubit with the full fringe \(w\). Fresh repetitions with a local readout give Fisher information at least \(1/[d^2(1-w^2)]\) per exposure. This accounts for discarded trials and matches the upper bound within a factor four. [Numerical checks](check_interleaved_holonomy.py)
