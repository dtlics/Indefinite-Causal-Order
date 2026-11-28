# Concentrated spin measurements detect a persistent moving director

A conventional receiver can detect a precessing noise axis with **zero false alarms in \(O(1/\sin\beta)\) elementary contacts**, where \(\beta\) is its small cone half-angle. It uses two short bursts of entangled probes and a measurement of total angular momentum. It needs neither the precession frequency nor the absolute orientation. The contact count is optimal in its dependence on \(\beta\) when the pulse strength is fixed and arbitrarily concentrated sampling is allowed.

For \(\sin\beta=1/32\) and \(q=3/4\), ten pairs of ideal bursts, each containing 61 contacts at each end, attain **at least 95.0558% power in 1,220 contacts** throughout the 32:1 frequency band. Receivers that first convert each contact into a separate Bell direction state and then compare the retained states require at least **4,089 contacts** at the same zero false-alarm rate with preselected schedules. At \(\sin\beta=1/64\) the corresponding figures are **2,460 versus at least 16,360 contacts**, with 123 contacts per burst and at least 95.0952% power. This comparison shows what entangling probes in the *same* time window adds. [Persistent sample model and ordinary Bell receiver](persistent-director.md) · [Instantaneous contact and band definitions](../../01-waveforms/precessing-noise-director.md)

## One burst produces a high-angular-momentum direction state

In one time window the direction is \(\mathbf n\). Each of \(K\) physical spin-\(1/2\) probes undergoes \(\sqrt{1-q}I-i\epsilon\sqrt q\,\mathbf n\cdot\sigma\) once. We use independent fair polarities for the finite example. Prepare the probes in their symmetric spin-\(J=K/2\) space, maximally entangled with a protected spin-\(J\) reference in an overall singlet.

Every conditional contact commutes with the total magnetic projection along \(\mathbf n\). Since the initial singlet has projection zero, the entire output still has projection zero along that unknown direction. Measure the magnitude \(\ell\) of total angular momentum of probes and reference. Within this representation the projection-zero subspace is one-dimensional. Discard the multiplicity register and keep the **pure** spin state \(|\ell,0\rangle_{\mathbf n}\). The integer \(\ell\) is a measured label in \(0,\ldots,K\). The protocol uses every outcome.

For independent fair signs a contact is equivalently identity or a Pauli kick, with kick probability \(q\). The exact probabilities \(p_\ell\) are the Legendre coefficients in

\[
\sum_{\ell=0}^K p_\ell P_\ell(x)=
\sum_{k=0}^K {K\choose k}q^k(1-q)^{K-k}\frac{U_k(x)}{k+1}.
\]

Here \(P_\ell\) and \(U_k\) are Legendre and second-kind Chebyshev polynomials. To see this identity, take the overlap with a collective rotation through \(\theta=\arccos x\) about an axis perpendicular to \(\mathbf n\). Conditional on \(k\) kicks, cancel the rotation against the original singlet. Each kicked spin contributes a rotation through \(2\theta\). Their joint reduced state before the contacts was the identity on the symmetric spin-\(k/2\) space, divided by \(k+1\). Its rotation character is \(\sin[(k+1)\theta]/[(k+1)\sin\theta]\). Differentiating at \(x=1\) gives

\[
\mathbb E[\ell(\ell+1)]=\tfrac23[q^2K(K-1)+3qK].
\]

The angular momentum is consequently of order \(K\) with positive probability at fixed \(q\). Individual spins would each carry only a spin-one direction label after ordinary Bell-state heralding.

## An exact comparison for unequal spins

Take one burst along \(\mathbf n\) and another along \(\mathbf m\), with labels \(a,b\). Couple their two retained spins and measure total spin \(L\). Announce motion if \(a+b+L\) is odd. Equal directors never give this parity, for any orientation. If \(\gamma\) is the angle between the axes, the alarm probability is exactly

\[
\Pr(\mathrm{alarm}\mid a,b,\gamma)=
\tfrac12[1-P_{\min(a,b)}(\cos\gamma)^2].
\]

For a derivation choose \(a\ge b\) and quantize along the first direction. If the smaller spin has magnetic projection zero on this axis, parity is even by the zero-projection Clebsch–Gordan rule. For any nonzero projection \(k\), the two parities have equal weight. To verify the latter assertion take \(k>0\) and expand \(d^a_{00}(\theta)d^b_{kk}(\theta)\) in \(d^L_{kk}(\theta)\). After removing \([(1+x)/2]^k\), the expansion coefficients are \(|\langle a0,bk|Lk\rangle|^2\), the left side is \(P_a(x)P_{b-k}^{(0,2k)}(x)\), and the right basis is formed by the Jacobi polynomials \(P_{L-k}^{(0,2k)}(x)\). Apply the functional

\[
f\ \longmapsto\ \frac{k}{2^k}\int_{-1}^1(1+x)^{k-1}f(x)\,dx .
\]

It sends \(P_n^{(0,2k)}\) to \((-1)^n\) by the Rodrigues formula and \(n\) integrations by parts. The left side integrates to zero because \(P_a\) is orthogonal to polynomials of degree \(b-1\). This proves equal parity weights, including the extreme \(k=b\); negative \(k\) follows by reflection. Projection-zero weight for the rotated smaller spin is \(P_b(\cos\gamma)^2\). If either label is zero, the formula gives zero power. For equal labels the same result follows by measuring exchange symmetry. The null fills each allowed total-spin sector under orientation averaging, since the zero-projection Clebsch–Gordan coefficients are nonzero throughout the allowed parity and triangle range. Thus this is also the optimal zero-false test of the two extracted direction states. Total-spin measurements of relative quantum axes have a broader literature. [Relative information in quantum states](https://doi.org/10.1103/PhysRevA.70.032321)

## A broadband acquisition and its scaling

Set \(s=\sin^2\beta\). At lag \(\Delta\), the two directors have inner product \(1-s+s\cos(\omega\Delta)\), independently of the precession phase and orientation. Draw each lag on \([0,\pi/\omega_0]\) with density \((\omega_0/2)\sin(\omega_0\Delta)\). Its cosine transform is nonpositive at every frequency at or above \(\omega_0\). The spherical-harmonic addition theorem gives nonnegative Fourier coefficients for \(P_b(1-s+s\cos u)\): they are proportional to \(|Y_{bk}(\beta,0)|^2\). Squaring preserves nonnegativity. The mean alarm probability is therefore at least its uniform-phase value throughout the half-line \(\omega\ge\omega_0\).

The receiver can also cover an **unknown** cone amplitude \(s\ge s_{\min}>0\). Set \(K=\lceil2/(q\sqrt{s_{\min}})\rceil\). The moment formula and \(0\le Y=\ell(\ell+1)\le K(K+1)\) imply \(\Pr[Y\ge4/(3s_{\min})]\ge q^2/(3-q^2)\). If both bursts meet this threshold, write \(b=\min(\ell_1,\ell_2)\), \(x=b(b+1)s\ge4/3\), and \(p_k=|d^b_{k0}(\beta)|^2\). These are the Fourier coefficients just obtained. The uniform-phase alarm is \((1-\sum_k p_k^2)/2\). In this distribution \(\mathbb E k^2=x/2\) and \(\mathbb E k^4=x/2+3x^2/8-3xs/4\), obtained by applying the tilted spin component \(\cos\beta J_z+\sin\beta J_x\) to \(|b,0\rangle\). Hence \(u=\Pr(k\ne0)\ge(\mathbb E k^2)^2/\mathbb E k^4\ge2x/(4+3x)\ge1/3\). Since \(p_{-k}=p_k\), the alarm is at least \((2u-3u^2/2)/2\ge1/4\). Independent bursts therefore give power at least \([q^2/(3-q^2)]^2/4\) for every allowed frequency and amplitude. Repetition reduces misses to \(\delta\) using \(O_q(\log(1/\delta)/\sqrt{s_{\min}})\) contacts. The finite examples use the exact parity law, which gives much larger power than this coarse constant.

For the converse, compare the precessing system to the quiet director along the cone axis. At any fixed capture the two averaged spin channels have half-diamond distance \(q\sin\beta\): their identity branches agree, and their Pauli-unitary branches differ by eigenphases \(\pm\beta\). A phase-stable coherent bypass leaves this distance unchanged since its interference term is independent of direction. Replace the \(N\) named calls one at a time. Contractivity bounds the final trace distance by \(Nq\sin\beta\), also with ordinary quantum memories and classically adaptive times. It applies to deterministic coherent-order circuits when the stored contacts are independent channels conditional on the trajectory. Hence obtaining power \(b\) with false-alarm probability \(\alpha<b\) requires \(N\ge(b-\alpha)/(q\sin\beta)\).

For comparison, a separate Bell probe returns a direction state with probability \(q\). For any preselected schedule, conditional on \(m\) successful projections the quiet states span the entire symmetric subspace. The alternative product has squared overlap \((1-s)^m\) with the vector pointing along the cone axis in all \(m\) registers. A zero-false collective comparison must therefore miss with probability at least \((1-qs)^N\). Entanglement across contacts before they interrogate the sample is essential to the improved scaling in this comparison.

## Time, memory and polarity records

A burst pair uses **\(2K\) paid physical contacts**. It needs entangled input preparation, a reference of dimension \(K+1\) per burst, a spin-sector measurement on each burst and its reference, and a coherent memory for the first spin until the second is available. The two retained spins have dimension at most \(K+1\) each. Independent trials may run one after another, using at most half a slowest period per lag, or overlap if the sample and apparatus support the corresponding peak probe rate. Six-photon rotationally invariant singlets and collective atomic singlet correlations provide experimental precedents. The large symmetric singlets, independent fixed-strength contacts and ideal joint spin readout used in the finite comparison remain engineering requirements. [Photonic singlet experiment](https://doi.org/10.1103/PhysRevLett.103.150501) · [Atomic spin singlets](https://doi.org/10.1103/PhysRevLett.113.093601)

If simultaneous contacts are unavailable, spread the \(K\) contacts over width \(w\) around each nominal time. The stationary null is still exactly dark. Under the alternative, the change in probability for independent cells is bounded by \(2Kq\,\omega_{\max}\sin\beta\,w\) by the same channel-distance argument. For a specified small opening and \(K\propto1/\sin\beta\), a sufficiently small fixed \(\omega_{\max}w\) preserves constant power. For an interval of possible openings, use the largest allowed \(\sin\beta\) in the width bound. The required contact spacing scales as \(w/K\). A minimum spacing, finite sensor response or disturbance of the sample can rule out this speedup. The numerical contact count assumes ideal point bursts.

The asymptotic construction tolerates shared **classical** polarities within a burst at exact common times, with sign patterns independent of the privately drawn lag. For any fixed signs, the projection-zero argument is unchanged. Write \(O_i\) for the spin-vector rotation of probe \(i\) about \(\mathbf n\) and \(B_i=O_i-I\). Since the initial total spin annihilates the singlet, its outgoing mean squared spin is \(\|\sum_i B_i\|_F^2/12+\sum_i\|B_i\|_F^2/6\). This uses isotropic single-spin and pair moments of the symmetric probes. Substitution gives \((2/3)q^2K^2+(2/3)q(1-q)(\sum_i\epsilon_i)^2+(4/3)qK\). The lower bound is uniform in the signs. Condition on the full classical sign pattern and use independent probe preparations in the two bursts. The same moment argument gives constant power as \(\beta\to0\) at fixed \(q\). The exact finite examples and the independent-channel converse use the stated independent-polarity model. A quantum medium disturbed by the probes has a different joint process.

The verifier computes the sector law and the uniform-phase mean of the parity measurement, then checks the finite contact counts. [Finite-burst verifier](check_high_spin_bursts.py)
