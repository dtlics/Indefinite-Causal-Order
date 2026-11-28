# Learning a complete pairwise response from a noisy phase specimen

Consider a switch sensor whose response can depend on every pair of 16 binary settings. There are **137 unknown binary coefficients**. In the private-route device below, **175 switched packets suffice to recover the entire response with at least 97.0146% probability**. At the certified confidence **every chronological receiver requires at least 1,351 packets** in the worst case, even with quantum memory and coherent access to all addresses. This example uses 4,096 equally likely private routes and 65,536 coherent settings. A much smaller eight-route experiment tests a single specified coupling in one switched packet, where every chronological receiver requires at least two packets to match its 90.73% success. These are predictions for the access model below.

## A structured sensing task

For \(d\) binary settings \(x\), suppose that the phase response is \(O_h|x,b\rangle=(-1)^{bh(x)}|x,b\rangle\), where

\[
 h(x)=v+\ell\cdot x+\sum_{i<j}A_{ij}x_ix_j\pmod 2 .
\]

The unknown symmetric matrix \(A\) has zero diagonal. A coefficient \(A_{ij}=1\) means that enabling both settings adds a sign beyond their separate responses. Learning \(A,\ell,v\) gives a classical description and a reusable clean oracle on every setting. This includes dense quadratic patterns whose Walsh spectrum can have \(2^d\) nonzero coefficients. The signal is binary phase. Estimating continuous Hamiltonian couplings from uncertain dwell time would be a different experiment. The clean-query polynomial learning speedup and the finite-difference algorithm are established. The question here is how fresh specimen noise and ordinary access to its physical ports change the comparison. [Montanaro, learning multilinear polynomials](https://arxiv.org/abs/1105.3310) · [Sparse Walsh patterns](walsh-spin-oracle.md)

Assume that each raw block applies \(O_{h\oplus e}\) with fresh errors independent across the \(M=2^d\) settings and \(\mathbb E(-1)^{e(x)}=c\). The learner has an undisturbed memory between blocks. Send a uniform, always-active address through one block, translate \(x\) by \(e_i\) (the \(i\)th unit vector), use a fresh block, and undo the translation. The ideal phase is that of \(h(x)+h(x+e_i)=(A e_i)\cdot x+\ell_i\) over the binary field. Every distinct-address coherence retains \(c^2\) on each block. The Walsh measurement therefore gives

\[
 \Pr(Y=y)=c^4[\,y=Ae_i\,]+(1-c^4)/M .
\]

The constant \(\ell_i\) is a global phase and drops out. A single trial can return all \(d\) entries in an interaction row. Two separate fixed-address readings would only probe the change at one setting.

**Recovering rows in the presence of a uniform background.** Choose the first word observed twice for each row. If the true word has probability \(p=c^4+(1-c^4)/M\), the number \(W\) of wrong words before its second appearance has a negative-binomial law. Conditional on \(W\), the wrong words are uniform and independent over \(M-1\) labels. A union bound on their pair collisions gives probability at most \(3[(1-p)/p]^2/(M-1)\) of accepting an incorrect repeat. In an ideal accounting that waits for two true hits per row, the number of trials for all \(d\) rows has the law of the waiting time for \(2d\) Bernoulli hits. The first-repeat algorithm never takes longer on a row when coupled to its pre-generated stream. Under a total cap \(N\), its overflow probability is at most \(\Pr[\mathrm{Bin}(N,p)<2d]\). These bounds avoid spending a separate high-confidence budget on each row.

After reconstructing \(A\), cancel its quadratic phase in software on the next coherent query. One Walsh measurement for the residual linear label has peak probability \(c^2+(1-c^2)/M\). Apply the same repeat rule. Finally make ordinary one-address Ramsey readings at \(x=0\) to estimate \(v\). For fixed \(c>0\), fixed desired confidence, and growing \(d\), the total number of raw calls is \(O(d)\), with polynomial classical processing. The per-row false-repeat probability vanishes exponentially in \(d\). In the opposite access model, even adaptive choice of one classical address per call requires \(\Omega(d^2)\) readings for full recovery. Each raw call at a classical address is simulated exactly by one noisy bit of the function, which carries at most \(1-H_2((1-c)/2)\) bits of new information. Applying Fano's inequality to the uniform \(1+d+\binom d2\) coefficients gives a finite lower bound. This comparator does allow coherent memory between classical address choices.

## Which hardware makes the advantage depend on the order?

Use the two ports of the [private-route sensor](addressed-oracle.md). There is a hub \(0\), and each new packet privately selects a side mode \(J\) from \(D\) possibilities. A port \(T_J(a)=S_{0J}\exp(ia|J\rangle\langle J|)\) exchanges \(0,J\) and puts the indicated phase on input \(J\). At binary setting \(x\) the two ports have phases

\[
 \alpha_x=\alpha+\pi r g(x),\qquad
 \beta_x=\alpha+\pi r g(x)+\pi h(x)+\pi e(x).
\]

Here \(g(x)=x_1x_2\) is a *known* predicate. The bit \(r\) is fair and renewed each packet. The errors \(e(x)\) have the distribution above, common to both routes of that packet. The unknown function is stable. The protected setting register can carry a superposition of all \(M\) configurations. The same \(J,\alpha,r,e\) apply to all amplitudes within the packet.

Starting in the hub, the switch returns there with phase \(e^{i\alpha_x}(-1)^{b(h(x)+e(x))}\). Two packets remove the common, random \(g\)-dependent phase. In packet \(s=0,1\), use physical address \(x\) and response \(b\) on amplitudes with \(g(x)=s\). On all other amplitudes use a known reference address with \(g=s\) and response zero. Keep the original address in memory and uncompute the physical inputs afterwards. The nuisance now has one global value per packet, and exactly one of the two packets contributes the signal on each active address. This gives precisely one raw noisy block, with independent address errors, for two switched packets.

For this particular coupling there is a cheaper way to reconstruct the response. Every query is restricted to settings on which \(g\) is constant. Each call then costs **one** switched packet. First set \(x_1=0\) and learn the quadratic polynomial on the remaining \(m=d-1\) bits. For its first \(k\) matrix rows use the first-repeat rule. From row \(i=k\) through \(m-2\), using zero-based indices, the earlier rows and the zero diagonal prescribe \(i+1\) coordinates by symmetry. Accept the first word consistent with these entries. The last row is fully determined. Conditional on all earlier rows being correct, the probability that a wrong compatible word appears before the true word is \(u_i/(p+u_i)\), where \(u_i=(1-p)(2^{m-i-1}-1)/(2^m-1)\) and \(p=c^4+(1-c^4)/2^m\). The total true-hit count for the deadline is \(m-1+k\). Adding the false-repeat, false-compatible and binomial deadline probabilities bounds the failure of this matrix estimate.

The first restricted affine-label experiment then recovers the \(d-1\) linear coefficients on \(x_1=0\). On \(x_1=1,x_2=0\), subtract the known nonconstant part of the polynomial at \(x_1=x_2=0\) for the same remaining coordinates. Only a constant and the missing row entries \(A_{1j}\) for \(j\ge3\) survive. A second affine-label experiment recovers these entries. The three fixed settings \(0,e_1,e_1+e_2\) give \(v,\ell_1,A_{12}\) once \(\ell_2\) is known. These final readings use the response qubit to measure the absolute sign. All phases at \(g=1\) from the random bit \(r\) are global in a fixed-setting query.

**Ordinary lower bound.** Compare two dense patterns \(h_0,h_1=h_0\oplus g\), with \(h_0\) fixed and known to the receiver for this subproblem. Complete recovery requires distinguishing them. Give the chronological receiver \(J,\alpha,e\) and the nuisance bit determining the *second* port immediately after its first visit, so it can simulate that second port whenever desired. When \(A\) is first the disclosed nuisance bit is \(r\oplus i\) in world \(i\), and when \(B\) is first it is \(r\). Each is fair in both worlds. Couple and purify the same disclosed record across worlds. The two first ports then differ only by a sign on inputs with \(g(x)=1\) and incoming mode \(J\). The isometry overlap is

\[
 V_0^\dagger V_1=I-2\Pi_{g=1}\otimes\sum_j p_j |j\rangle\langle j|.
\]

With \(p_*=\max_j p_j\), the overlap of whole purifications can change by at most \(2p_*\) per packet, even for different pre-query states. This also holds if classical information selects which port is visited first, by storing that choice in orthogonal records. Allow arbitrary interleavings and coherent memory thereafter. A bounded-error chronological receiver with error at most \(\delta<1/2\) needs at least \(\lceil(1-2\sqrt{\delta(1-\delta)})/(2p_*)\rceil\) packets. The hard pair differs in a single pairwise coefficient. The upper bound is for recovering **all** coefficients. The lower bound charges the difficulty of this designated coupling.

| \(d=16,\ M=65{,}536,\ c=0.95^4,\ D=4{,}096\) uniform routes | Budget or guarantee |
|---|---:|
| Matrix search on the \(x_1=0\) slice, \(k=7\) repeated rows | 69 gradient trials, 138 calls |
| Two affine-label experiments | Up to 8 calls each |
| Three fixed-setting signs | 7 calls each |
| Guaranteed probability of recovering every coefficient | \(\ge 97.0146\%\) |
| Fixed-address raw calls, information lower bound | \(\ge 240\) |
| Private-route device, total switched packets | \(\le 175\) |
| Same two ports, any chronological receiver | \(\ge 1{,}351\) at the certified error bound |

The finite failure bound is 0.02985306315 before rounding. At a target of 95% success a shorter version with \(k=6\) and 63 gradient trials costs 163 switched packets, versus at least 1,156 chronological packets at exactly 95%. Each routed packet uses one single-particle encounter per port. Holding \(c>0\) constant, choosing \(D\) of order \(d^2\) gives an \(O(d)\) switched packet upper bound and an \(\Omega(d^2)\) chronological lower bound. A device giving away the private route before the first visit, allowing revisits, or exposing the two phase masks to a camera has a different comparison. The model counts packets and leaves laboratory cycle time open.

**A small experimental target.** If the background is known and only \(A_{12}\) is in question, choose one fixed setting with \(x_1=x_2=1\) and subtract the known background sign. One switched packet succeeds with probability \((1+c)/2=90.7253\%\). With eight equally likely side modes and the hub, the chronological bound already exceeds one packet. Five independent switched packets and majority readout give 99.3091% success. At that confidence 64 private side modes require at least 27 chronological packets, and 4,096 modes require at least 1,709. The one-coupling experiment only needs the one setting. It tests the mode-hiding mechanism and the order fringe directly before undertaking coherent image acquisition. Its remaining hardware demands include two ports sharing a freshly sampled route, mode-independent losses and an interferometer that erases which-order records. A site-dependent readout channel or route information available in advance must be included in the comparison.

The angular specimen offers another realization of the raw noisy block if each location stores the prescribed phase and can be addressed coherently. With four captured director pairs per block, the 175-call learner then uses at most 700 pairs. The ordinary two-spin receiver with a calibrated bypass matches that angular implementation. Both the number of controlled settings and the cost to create, route through and stabilize physical modes matter in comparing to an experiment. [Angular gate and ordinary comparator](spatial-phase-filtration.md) · [Numerical verification of both receiver models and the finite thresholds](check_quadratic_response.py)
