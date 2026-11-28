# The pump energy behind a hot-idler phase measurement

**The two-squeezer phase-sign advantage survives finite quantum pumps, provided their output fields are inaccessible.** At gain \(G=2\), thermal idler occupation \(N=1000\), relative phase \(\pi\pm0.001\) rad and \(10^9\) mean photons in each fresh coherent pump, seven switched packets succeed with probability at least **96.62%**. A chronological receiver with the same compulsory vacuum-signal and thermal-idler input needs **at least 82 packets** for 95% success. Those are sufficient pump powers and conservative packet bounds from the quantized model below. The 209-packet lower bound in the undepleted model uses ideal classical pumps. [Original sensing test and access assumptions](../../03-models/pump-phase-chirality.md)

## How much phase information enters the apparatus?

Here the hypothesis is written into the **relative phase of two incoming coherent pump modes**. All subsequent interactions and measurement settings are hypothesis independent. A fresh uniform common phase \(\Phi\) is drawn on each packet. Write \(M\) for total *mean* pump photons and \(p\) for the fraction in pump A. Conditional on total pump number \(m\), both pumps occupy a single normalized optical superposition with \(m\) photons. The two candidate superpositions have one-photon overlap of magnitude

\[
s=|p+(1-p)e^{2i\epsilon}|,\qquad 1-s^2=4p(1-p)\sin^2\epsilon .
\]

Averaging over \(\Phi\) removes coherences between different \(m\). The weights are Poisson with mean \(M\), giving the exact pump trace distance and its Jensen bound

\[
D_{\rm pump}=\mathbb E_{m\sim{\rm Pois}(M)}\sqrt{1-s^{2m}}
\ \le\ \sqrt{1-\exp[-M(1-s^2)]}.
\]

Every sensor fed only these phase-bearing states obeys this bound by data processing, including one with access to the outgoing pumps. Equal allocation maximizes the distinguishability. With identical allocation and fresh twirls over multiple packets, the conditioned overlaps multiply and the Poisson numbers add, so \(M\) is the total photons supplied over the entire run. A finite pump sampled repeatedly still carries its original information. If the two incoming phases are independently uniform, the joint pump state is identical under the two hypotheses. A physical phase stored independently in a specimen's Hamiltonian calls for a different accounting.

For \(\epsilon=0.001\), balanced coherent pumps first permit 95% success at **\(M=1{,}660{,}731.86\)** in the optimal joint measurement. An ordinary interferometer with access to the pumps can null one candidate in a dark port. Under the other candidate this port has a Poisson count with mean \(M(1-s^2)\), giving equal-prior error \(\tfrac12 e^{-M(1-s^2)}\). A calibrated relative-phase setting and **\(2{,}302{,}585.87\)** mean pump photons suffice. Tapping both pumps with equal efficiency replaces \(M\) by the detected fraction times \(M\). At \(10^9\) photons per pump, tapping around 0.12% of each on one packet would already suffice in this ideal readout. This is why access to a pump monitor matters.

For fixed target distance \(d\in(0,1)\) and balanced pumps, the exact leading requirement as \(\epsilon\to0\) is \(M=[-\log(1-d^2)+o(1)]/\epsilon^2\). The Poisson sector number concentrates around \(M\), making the Jensen bound asymptotically tight on this scale. At \(\epsilon=\kappa/N\) that cost is quadratic in \(N\). It is a statement about coherent pumps. A fixed-number superposition \((|L,0\rangle+|0,L\rangle)/\sqrt2\) carries phase-sign distance \(|\sin(L\epsilon)|\), but preparing such a state and using it to drive a classical-looking squeezer are additional resources. Prior work also identified pump phase information and pump entanglement as limits on parametric approximations. [Phase-information limit](https://doi.org/10.1103/PhysRevA.48.3310) · [Quantized trilinear dynamics](https://doi.org/10.1103/PhysRevA.110.013712)

## How large a pump makes the ideal model accurate?

Let each pump mode \(c_j\) have mean \(P\) (total \(2P\) per packet). One contact uses the quantized three-wave interaction

\[
U_j=\exp\!\left[\frac r{\sqrt P}(c_j a^\dagger b^\dagger-c_j^\dagger ab)\right],
\qquad G=\cosh^2r .
\]

This fixes the classical gain while changing pump energy by adjusting the interaction time or coupling. The signal starts in vacuum and the idler in a thermal state of mean \(N\). In the displaced pump frame, \(c_j=\sqrt P e^{i\phi_j}+d_j\) and the fluctuation modes start in vacuum. Conditional on \(\Phi\), the difference of the exact and ideal generators per unit squeeze parameter is \((d_j a^\dagger b^\dagger-d_j^\dagger ab)/\sqrt P\). Duhamel's formula bounds the state-vector error by the integral of its norm on the *ideal* trajectory. This also bounds half trace distance. The two order branches have orthogonal control labels and identical bounds. Thermal and common-phase averaging preserve them.

Use a path parameter \(w\in[0,2r]\) and a local parameter \(t\in[0,r]\) in each pulse. The instantaneous squared Bogoliubov pair coefficient \(x(w)\) equals

\[
x_1(t)=\sinh^2t,\qquad
x_2(t)=\sinh^2(r-t)+4\sinh r\cosh r\,\sinh t\cosh t\,\sin^2(\epsilon/2).
\]

For \(\mu=N+1\), the ideal Gaussian state has
\(\langle N_aN_b\rangle=\mu(2N+1)x+2\mu^2 x^2\). Only \(d_j^\dagger ab\) initially acts on the pump vacuum. Thus the following bound includes the pumps, the order control and a purification of the hot idler:

\[
\delta_{\rm full}\le \frac J{\sqrt P},\qquad
J=\int_0^{2r}\!\sqrt{\mu(2N+1)x(w)+2\mu^2x(w)^2}\,dw .
\]

A sharper bound applies when the pumps are traced out, as they are in the proposed experiment. Define

\[
h(w)=\sqrt{x(w)[1+2x(w)]},\qquad
E(w)=(\sqrt{1+x(w)}+\sqrt{x(w)})^2,\qquad
I=\int_0^{2r}E(w)\int_0^w h(t)\,dt\,dw .
\]

For the physical thermal mixture, including a classical tag of its initial number if desired,

\[
\delta_{\rm obs}\le\min\!\left\{\frac J{\sqrt P},\,\frac CP\right\},
\qquad C=\frac{J^2}{2}+\frac{\sqrt3}{2}(2N^2+6N+4)I .
\]

To obtain the second bound, condition on an initial idler number \(\ell\). In the ideal interaction frame put \(K_w=U_{\rm id}(w)^\dagger ab\,U_{\rm id}(w)\). A single generator insertion creates one pump fluctuation and acts by \(K_w\) on \(|0,\ell\rangle\). Its norm squared on the two material modes is \((\ell+1)^2x(1+x)+(\ell+1)x^2\), hence its norm is bounded by \((\ell+1)h(w)\). After this insertion the total signal-plus-idler number is at most \(\ell+2\). On the sector \(N_a+N_b\le L\), both \(K_w\) and \(K_w^\dagger\) have norm at most \((L+2)E(w)/2\) *as maps out of that sector*. This follows by expanding in \(ab,\ a^\dagger b^\dagger,\ N_a+N_b+1\). A second insertion on the same pump can return the pump to vacuum or produce two fluctuations, with amplitudes \(1,\sqrt2\) on orthogonal sectors. A different pump contributes only the one-fluctuation-per-pump term. Thus the two-insertion norm is bounded by \(\sqrt3\,(\ell+4)(\ell+1)E(w)h(t)/2\), before the factors of \(1/\sqrt P\).

Write the exact final purified vector as the ideal vector plus \(e_\ell\). In the reduced density matrix, the term linear in \(e_\ell\) depends only on its projection onto the original pump vacuum. The first Duhamel insertion has zero such projection. Iterating Duhamel once, the remaining projected vector has norm at most the two-insertion integral divided by \(P\), since the subsequent exact propagator is unitary. The quadratic density term contributes at most \(\|e_\ell\|^2/2\) in half trace norm. Averaging uses \(\mathbb E[(\ell+1)(\ell+4)]=2N^2+6N+4\). Minkowski's inequality bounds the root-mean-square of the one-insertion integrals by \(J\). The ideal Gaussian path has finite moments of all required orders. In the original trilinear dynamics, total pump number plus signal number and total pump number plus idler number are conserved, also permitting finite-sector approximation before taking the limits.

For \(G=2,\ N=1000,\ \epsilon=0.001\), endpoint upper sums give \(J<1415.41,\ C<5{,}789{,}300\). Each \(x_i\) is convex, so the larger endpoint on each integration subinterval bounds the increasing integrands. Rounded-up sufficient powers are

| Desired error per packet | Mean photons per pump, full joint state | Mean photons per pump, pumps inaccessible |
|---|---:|---:|
| 10% | \(2.01\times10^8\) | \(5.79\times10^7\) |
| 5% | \(8.02\times10^8\) | \(1.16\times10^8\) |
| 1% | \(2.01\times10^{10}\) | \(5.79\times10^8\) |

At fixed gain and accuracy these constructions use \(O(N^2)\) photons per pump. The phase-program ceiling gives the matching \(\Omega(N^2)\) *total* scaling for a constant number of finite-confidence packets with \(\epsilon=\kappa/N\). The necessary threshold for inference and sufficient threshold for state approximation answer different questions. The approximation bounds apply to the prescribed vacuum/thermal input, with a fresh, independent coherent pump at each named device. They do not establish diamond accuracy for unbounded input energy. For \(T\) independent packets, the reduced-state bound grows at most as \(TC/P\). The purified product-state bound is at most \(\sqrt T\,J/\sqrt P\) when the one-packet error is small.

## A finite comparison with inaccessible pumps

Take \(P=10^9\). Under either sign, the switched one-packet decision probability differs from the classical-pump prediction by at most \(C/P\). Applying the signed idler-number readout to seven independent packets and taking a majority gives at least **96.628%** success.

For a chronological upper bound, give the receiver the common information needed to implement the *second* quantized converter freely, conditional on its disclosed phase and the first port choice. The disclosed phase is uniform under either sign. Replace only the compulsory first vacuum/thermal contact with its ideal classical-pump counterpart. The same one-pulse integration gives \(C_1<1{,}280{,}850\), so replacing \(T\) independent first contacts changes any adaptive decision probability by at most \(TC_1/P\). This step permits arbitrary intermediate operations and can retain the initial idler number as a classical tag. It requires keeping the outgoing pump inaccessible. For \(F=[1+(N+1)(\sqrt{1+4G(G-1)\sin^2\epsilon}-1)]^{-1}\), the ideal first-contact program gives

\[
P_{\rm chron}(T)\le \tfrac12(1+\sqrt{1-F^{2T}})+TC_1/P .
\]

At \(T=81\) this is below **94.90%**. It proves the 82-packet lower bound without assuming the classical-pump approximation on high-energy states that an intermediate receiver might prepare. The finite result quantifies the price of discarding the pumps. If an ordinary observer can tap their relative phase or store the incoming idler before it enters the first converter, the comparison changes. [Chronological program and idler alternatives](squeezer-seed-bound.md) · [Check phase ceilings, both Duhamel constants and finite counts](check_quantized_squeezer_pumps.py)
