# Linewidth and carrier-sign sensing with two live oscillator contacts

A spin can sample the same damped oscillator at two clock times and interfere the two spatial routes through its couplings. At a fixed half-period lag, the measured Fisher information about pulse covariance is **0.231853 per pair**. A chronological receiver that chooses the contact order classically has at most **0.13833 per pair** in a coherent adaptive experiment on independent packets. At an orthogonal coupling geometry, the route interference also distinguishes two carrier frequencies whose complete chronological spin data have the same law.

## Oscillator, timing and access

Let the first and second pulses sample dimensionless areas \(\alpha=gX(0)\) and \(\beta=gX(\tau)\). Take an initial stationary thermal oscillator and its phase-insensitive thermal Markov damping channel. Write \(\Gamma\) for the **amplitude** damping rate. The free dilation gives \(a(\tau)=\lambda e^{-i\omega\tau}a(0)+\sqrt{1-\lambda^2}\,e\), with \(\lambda=e^{-\Gamma\tau}\) and \(e\) an independent thermal input mode of the same occupation. At \(\omega\tau=\pi\), \(X(\tau)=-\lambda X(0)+\sqrt{1-\lambda^2}\,X_e\). The two sampled observables commute and have a joint zero-mean Gaussian law with known variance \(v\) and covariance \(c=-\lambda v\). Stroboscopic optomechanics supplies physical context for the short-pulse assumption. [Brunelli et al., *Stroboscopic quantum optomechanics*](https://doi.org/10.1103/PhysRevResearch.2.023241)

The two contacts rotate a spin about oriented unit vectors \(\mathbf n,\mathbf m\) with fixed dot product \(x\). A fresh, hidden common spatial rotation makes their frame isotropic on each packet. The two routes sample the same quadrature at each clock time. The first encounters \(A\) early and \(B\) late. The second encounters \(B\) early and \(A\) late. Both contacts have the same calibrated strength and each is visited once. Oscillator evolution, reservoir coupling and all optical path records must be common to the two histories except for the intended spin couplings. Packets have independent oscillator and frame preparations.

For \(R_{\mathbf n}(a)=\exp[-ia\,\mathbf n\cdot\boldsymbol\sigma/2]\), the two spin products at a joint quadrature value are

\[
 W_0=R_{\mathbf m}(\beta)R_{\mathbf n}(\alpha),\qquad
 W_1=R_{\mathbf n}(\beta)R_{\mathbf m}(\alpha).
\]

The joint spectral measure of \(X(0),X(\tau)\) diagonalizes both controlled histories in the interaction picture. Tracing the bath therefore averages the full spin-and-route instrument over the *same* two Gaussian values in each branch, including its off-diagonal order blocks. This holds for the thermal density operator without assuming it is diagonal in position. Backaction on the conjugate quadrature does not feed into the second sampled quadrature at this lag.

A chronological receiver may choose either order classically, use entangled probes and quantum memory, and act between its contacts. Its pair process agrees exactly with that of the stored-area model for every \(c\). The area law is exchangeable, so assigning \(\alpha\) to the first contact and \(\beta\) to the second also reproduces the reversed-order ordinary process. This agreement continues under independent packet composition. A clocked apparatus with coherent spatial selection at both times can implement the interfering receiver itself. The access distinction here is coherent spatial routing through a fixed pair versus a classical choice of that pair's route. [Stored-area model](../../02-open-systems/correlated-pulse-areas.md) · [Chronological tester and exact rational bounds](certificate.md)

## A Bell measurement and one route bit

Send half a Bell pair through the two contacts with a balanced route qubit. Measure the Bell return and route \(X\). The two \(W\)'s have the same scalar Pauli component, so a returned Bell state has route \(+\). In the symmetric branch \((W_0+W_1)/2\), the traceless component is

\[
 -\frac{i}{2}(\mathbf n+\mathbf m)\cdot\boldsymbol\sigma\,
 \sin[(\alpha+\beta)/2].
\]

Thus the probability of a changed Bell state and route \(+\) reads the sum quadrature directly. Put \(a=(1-e^{-v/2})/2\), \(t=(1-2e^{-v/2}+e^{-v}\cosh c)/4\) and \(s=e^{-v}\sinh c/4\). At the working point \(v=2\ln2,\ c=-\ln2,\ x=1/2\), the probabilities and scores follow from

| Event | Probability | \(256p\) | \(256\partial_c p\) |
|---|---|---:|---:|
| Bell returns | \(p_0=1-2a+(1+x^2)t-2xs\) | 165 | −35 |
| Bell changes, route \(+\) | \(p_+=(1+x)(1-e^{-v-c})/4\) | 48 | 48 |
| Bell changes, route \(−\) | \(1-p_0-p_+\) | 43 | −13 |

These three events contain all the information available from the native spin-and-route channel, including when a receiver supplies an arbitrary entangled input. Write its controlled unitary as \(I_Q\otimes S+Z_Q\otimes K\), with \(S=(W_0+W_1)/2\), \(K=(W_0-W_1)/2\) and route qubit \(Q\). The isotropic frame law is invariant under exchanging the two axes. This leaves \(S\) unchanged and reverses \(K\), cancelling their cross terms. Also, \(K\) is traceless. In each remaining branch the vector Pauli coefficients rotate as a spatial vector, so their mean vanishes and their second moment is proportional to the identity. The resulting channel is a random Pauli operation.

| Probability | Operation on route and spin |
|---|---|
| \(p_0\) | \(I_Q\otimes I\) |
| \(p_+\) | \(I_Q\otimes\sigma_j\), with \(j=X,Y,Z\) uniform |
| \(p_-=1-p_0-p_+\) | \(Z_Q\otimes\sigma_j\), with \(j=X,Y,Z\) uniform |

The Bell and route measurements reveal the category exactly. Conversely, independent classical samples from the three categories simulate the entire routed channel, including an adaptive sequence of uses, by drawing the uniform Pauli inside each category. The observable Fisher information and finite decision success are therefore optimal over the input states and measurements for this fixed routed instrument.

The three-outcome information is \((35^2/165+48+13^2/43)/256=0.2318534179\). Recording only whether the second event occurred gives \(3/13=0.2307692308\). The exact ordinary witnesses give \(F_c\le0.10501\) for one pair and \(F_c\le0.13833N\) for coherent adaptive reception of \(N\) independent pairs under the chronology specified in the certificate. The three outcomes offer a factor of at least 1.676 in local information, or about 40.34% fewer pairs at equal local variance before integer rounding. For linewidth information multiply each covariance information by \((dc/d\Gamma)^2=(\tau\ln2)^2\) at this point. Variance, frequency and lag are calibrated.

For an equal-prior decision between \(c_0-u\) and \(c_0+u\), \(c_0=-\ln2\), the measured success is \([1+(96/256)\sinh u]/2\). Each fixed receiver's outcome difference equals \(2\sinh(u)\) times its derivative at \(c_0\) in the chronological process, giving the ordinary ceiling \([1+\sqrt{0.10501}\sinh u]/2\). [Finite-decision argument](../../02-open-systems/correlated-pulse-areas.md)

| Pearson correlations | Linewidths \(\Gamma\tau\) | Live routes, one pair | Ordinary ceiling, one pair |
|---|---|---:|---:|
| \(-3/4,-1/4\) | \(\ln(4/3),\ln4\) | 56.6291% | 55.7285% |
| \(-1,0\) | zero and the broad-line limit | 64.0625% | 62.1520% |

## Carrier discrimination at any coupling angle

Compare \(c=+u\) against \(c=-u\) at a fixed lag. One physical promise uses \(\omega\tau=2\pi\) or \(\pi\) with equal attenuation and calibrated marginal quadrature variance. Both cases have commuting sampled positions. With \(z=e^{-v}\sinh u\), the positive-minus-negative probability difference across the three categories is \(z(-x,(1+x)/2,(x-1)/2)\). Its total variation is \((1+|x|)z/2\). The exact ordinary one-pair optimum is \(|x|z\), attained by an ordinary Bell-return test. Thus every noncollinear geometry has a strictly positive one-pair advantage for \(u>0\). At \(|x|=1\) the sensitivities agree. [Proof of the ordinary sign optimum](certificate.md)

For orthogonal couplings (\(x=0\)), an ordinary receiver is blind even with arbitrarily many independent packets. In a chronological \(AB\) packet, flipping \(\beta\) exchanges the Gaussian laws. Rotating the oriented frame by \(\pi\) about \(\mathbf n\) also reverses \(\mathbf m\) and preserves its conditional uniform distribution. Doing both leaves the complete ordered pair of spin operations unchanged. The reversed chronology obeys the same symmetry. Every chronological protocol on independent packets therefore has equal-prior success \(1/2\), including joint final measurements and classical choices of order.

The interfering receiver assigns a different coupling axis to each early history. Its \(p_+\) distinguishes the signs. For \(v=2\ln2,\ u=\ln2\), this event has probability \(7/32\) for positive covariance and \(1/8\) for negative covariance, giving one-pair success \(35/64=54.6875\%\). Independent repetition identifies the sign with arbitrarily high confidence. The blindness uses one visit to *each* hidden coupling at this fixed lag. A second visit to the same axis or a current directional calibration changes the comparison.

The supplied checker multiplies the two spin rotations for each history, calculates the Bell and route probabilities, and averages their finite Fourier series with the Gaussian characteristic function. An independent average of the full channel over the 24 proper cube rotations checks the Pauli-channel form. It reproduces the derivatives, both finite linewidth decisions and the carrier distances at seven coupling angles. [Standard-library checker](check_live_oscillator.py) · [Independent ordinary certificate verifier](check_covariance.py)
