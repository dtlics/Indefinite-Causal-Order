# What order control adds to a multiphoton retarder measurement

Two elliptical quarter-wave retarders have unknown relative axis overlap \(x\) and a common three-dimensional orientation that changes on every exposure. One photon gives a certified switch advantage when each film admits at most one incident photon. A short optical gate can instead admit an entire pulse. When the same \(n\)-photon pulse and reference are available to both designs, ordinary forward propagation already measures the rotation angle of the composite Jones matrix. The switch also measures the angle between the axes of the two possible composites. **At 95% transmission per film, four ordinary photons give a better finite two-angle estimate per absorbed photon than the one-photon switch. Switching the entire four-photon packet improves this particular four-photon receiver by a further 2.16%.** The latter comparison leaves the optimum for a chronological four-photon receiver open. [Single-photon certificate](quarter-wave-dose.md) · [Laboratory conditions and short-pulse competitors](retarder-implementation.md)

## Comparing the same packet in both orders

Write the two lossless transformations as \(U_a=(I-i\,\mathbf a\cdot\sigma)/\sqrt2\) and \(U_b=(I-i\,\mathbf b\cdot\sigma)/\sqrt2\), with \(\mathbf a\cdot\mathbf b=x\). The draw rotates both axes by the same unobserved Haar rotation. All \(n\) sensing photons occupy the same spatiotemporal mode and see its one draw. The signal photons form spin \(j=n/2\) in polarization. Prepare a maximally entangled state of this spin with a protected reference of dimension \(n+1\). Each photon makes one forward traversal of each film. An order control, when used, routes the whole packet together. Assume both candidate routes implement forward Jones matrices with matched optical phase and identical scalar intensity transmission \(\tau\) per film. Collect only packets with all \(n\) photons surviving. They occur with probability \(\tau^{2n}\). Counting absolutely every absorption gives mean dose \(D_n=n(1-\tau^2)\) in both arrangements. Source overhead, reference preparation and lost-packet information are outside this particular receiver's score.

The spin-half composites \(U_bU_a\) and \(U_aU_b\) have the same scalar part \(w=(1-x)/2=\cos\phi\). Their vector parts are \(y\pm z\), where \(y=(\mathbf a+\mathbf b)/2\) and \(z=\mathbf b\times\mathbf a/2\) are orthogonal. The two composite rotation axes therefore have dot product

\[
c=\frac{\|y\|^2-\|z\|^2}{\|y\|^2+\|z\|^2}=\frac{1+x}{3-x}.
\]

The ordinary receiver measures the rotation rank \(\ell=0,\ldots,n\) on the target and reference. These are the angular-momentum subspaces under simultaneous rotation of the target and conjugate rotation of its reference. Put the composite axis temporarily along the polar axis. Its normalized spin-\(j\) Choi vector has rank-\(\ell\) amplitudes \(a_\ell(\phi)\). For example, if \(g_\ell(m)\) are the real orthonormal polynomials of degree \(\ell\) on the \(n+1\) equally spaced spin projections \(m=-j,\ldots,j\), then

\[
a_\ell(\phi)=\frac{1}{\sqrt{n+1}}\sum_m g_\ell(m)e^{-2im\phi},\qquad p_\ell=|a_\ell|^2 .
\]

Each tensor component has zero angular projection on its own axis. Its overlap on axes with dot product \(c\) is \(P_\ell(c)\), the Legendre polynomial. Measuring the order sign as well as the rank gives the full joint distribution for this receiver,

\[
\boxed{\Pr(\ell,\pm\mid\text{survival})=\tfrac12p_\ell[1\pm P_\ell(c)].}
\]

Summing over order signs recovers the ordinary rank distribution. In particular, the extra Fisher information at regular points is

\[
F_{\rm sw}-F_{\rm ord}=(c')^2
 \sum_{\ell=1}^{n}p_\ell\,\frac{P_\ell'(c)^2}{1-P_\ell(c)^2},\qquad
c'=\frac4{(3-x)^2}.
\]

The relative phases of \(a_\ell\) are fixed by parity, since \(g_\ell(-m)=(-1)^\ell g_\ell(m)\). At points where all \(p_\ell\) are positive, rank measurement alone obtains \(4\sum_\ell|a_\ell'|^2=16j(j+1)(\phi')^2/3\), with \(\phi'=1/(2\sin\phi)\). This is \(4n(n+2)/9\) at orthogonality when regular. A rank that is dark exactly at the nominal angle can conceal the sign of an infinitesimal change. The table evaluates the actual outcome scores at \(x=0\) and also evaluates finite two-angle decisions directly, including these zeros. Entangled probes for unknown unitary operations and generalized SU(2) characters are established tools. The formulas above specialize them to this paired sensing experiment. [Ballester on unitary estimation](https://arxiv.org/abs/quant-ph/0305104) · [Generalized characters and Gegenbauer polynomials](https://arxiv.org/abs/1904.09501)

## Size of the effect

The columns divide by actual expected absorption, including discarded events. For the last two columns, give \(x=\pm0.1\) equal priors and divide the reduction in posterior mean squared error by the common factor \((0.1)^4\). This finite score is \(I_h=\sum_y[(p_y(h)-p_y(-h))/(2h)]^2/[(p_y(h)+p_y(-h))/2]\) before charging dose. An \(n\)-photon packet can be launched on a fraction \(1/n\) of the available pairs to match the mean damage of one switched photon per offered pair. Its peak occupation still reaches \(n\).

| Photons in pulse | Local ordinary | Local switched | Finite ordinary | Finite switched |
|---:|---:|---:|---:|---:|
| 1 | 12.3419 | 13.8846 | 12.2606 | 13.7930 |
| 2 | 7.4257 | 8.3539 | 7.3783 | 8.2711 |
| 3 | 16.7542 | 17.1786 | 13.7328 | 14.1233 |
| 4 | 18.1448 | 18.5795 | 16.3664 | 16.7206 |
| 7 | 20.0072 | 20.2646 | 12.3441 | 12.5405 |
| 9 | 19.9173 | 20.1675 | 9.5299 | 9.7073 |

Seven photons give the best local performance among these displayed ordinary examples. Four do better on the finite decision: the two candidate angles can lie on different sides of several oscillations in a higher-spin response. Also, the two-photon row uses a plain packet with a dark scalar rank at \(x=0\). A phase-coherent bypass restores this missing information, as the separate implementation note shows. The phase reference and joint readout each need to be made explicit in a proposed experiment. [Two-photon bypass receiver](retarder-implementation.md) · [Direct spin-matrix and finite-decision verification](check_multiphoton_retarders.py)

## When absorption per traversal becomes very small

At any fixed interior \(x\) the extra sign readout of this packet contributes at most \(O(n)\) conditional Fisher information. To see this, write \(c=\cos\beta\) in the integral representation
\[
P_\ell(\cos\beta)=\frac1\pi\int_0^\pi(\cos\beta+i\sin\beta\cos u)^\ell du .
\]
The squared modulus of the integrand base is \(1-\sin^2\beta\sin^2u\). Bounding the integral near each endpoint by a Gaussian gives \(P_\ell(c)=O(\ell^{-1/2})\); differentiating gives \(P_\ell'(c)=O(\sqrt\ell)\). The constants depend on the interior angle. Thus each term of the sign score is at most a constant times \(\ell p_\ell\). Meanwhile the ordinary rank score at regular operating points is of order \(n^2\). This bounds what the added sign readout contributes in this family even if the pulse is perfectly coherent.

There is a way to attain the ordinary \(n^2\) information at every fixed interior \(x\), including exact rank zeros. Coherently superpose branches having \(n\) or \(n-1\) active photons with equal weights. In the second branch, a protected photon bypasses both films, so total sensing-plus-bypass photon number is fixed. Use the corresponding maximally entangled spin probe in each branch. The branch labels and relative path phase must survive until the joint measurement. On the fully surviving events, each rotation rank has a real two-component amplitude vector, up to known constant basis phases,
\[
v_\ell=2^{-1/2}\big(\tau^n a_{n,\ell},\ \tau^{n-1} a_{n-1,\ell}\big).
\]
The missing highest-rank component of the second branch is zero. The common frame twirl leaves \(v_\ell v_\ell^\dagger\) in the two copies of each rank, tensor a normalized identity on its angular indices. Generalized characters give \(a_{k,\ell}\) proportional to \((\sin\phi)^\ell C_{k-\ell}^{\ell+1}(\cos\phi)\) with a fixed known phase. Adjacent Gegenbauer polynomials have no common zero in the interior, by their three-term recurrence. Thus no vector \(v_\ell\) vanishes. Resolve each rank, then choose a uniformly random real orthonormal basis in its two-copy space and retain the chosen angle. An analyzer with a zero outcome at the true parameter has probability zero over this basis choice. Summing the two classical score contributions for every other analyzer gives \(4\|v_\ell'\|^2\). This works at every interior angle without knowing which rank may be dark in one pulse sector. The discarded-event probability is independent of \(x\). At \(n=1\) the inactive branch is the fully protected photon.

The resulting ordinary information per absorbed photon is at least
\[
\frac{\tau^{2n}n(n+2)+\tau^{2n-2}(n-1)(n+1)}
     {3\sin^2\!\phi\,(2n-1)(1-\tau^2)} .
\]
The same scaling can dispense with a calibrated scalar optical phase if distinguishable polarization modes see the same frozen pair within one gate. In both branches send exactly \(n\ge2\) photons through both films. Prepare the usual spin \(n/2\) in one branch. In the other, couple two of the photons into a polarization singlet and put the remaining \(n-2\) into the lower-spin probe. Since the singlet is invariant under SU(2), both branches acquire the same scalar optical phase. The two relevant Gegenbauer degrees now differ by two. Their recurrence rules out common zeros for \(\cos\phi=(1-x)/2>0\). The top two ranks have degrees zero and one in the larger spin and are themselves nonzero. The same measurement yields \(4n\tau^{2n}(\phi')^2/[3(1-\tau^2)]\) information per absorbed photon. For ten photons at \(\tau=.95,\ x=0\) this is 16.3412. This variant requires coherent coupling of two spin sectors and joint detection.

Choosing \(n\) near \(1/[2(1-\tau)]\) gives ordinary \(\Omega((1-\tau)^{-2})\) dose efficiency. A matching upper bound on the exponent comes from revealing an independent common frame on each exposure. In that frame choose the canonical axes on a great circle at \(\pm\arccos(x)/2\) about a fixed bisector. This gives the required distribution after a Haar rotation at each \(x\). Each calibrated response \(T_i=\sqrt\tau U_i(x)\) has \(\|\partial_x U_i\|^2=1/[8(1-x^2)]\). Apply the calibrated-channel overlap bound to each visit and sum. Since both films have the same local coefficient, the bound on total information per total absorbed dose is
\[
\frac{F}{D}\ \le\ \frac{\tau}{2(1-x^2)(1-\tau)^2}.
\]
It allows arbitrary probe photon number, ancillas and adaptive chronological observations, and the physically routed switch with an orthogonal order control. The hidden-frame experiment cannot outperform the experiment with revealed frames. Thus at any fixed interior overlap **ordinary probes already attain the optimal power of \(1-\tau\)** when peak occupation and joint readout are available. A constant-factor advantage for general multiphoton switches remains open. This asymptotic statement is local in \(x\). The finite table illustrates why it cannot by itself settle a two-angle decision. [Calibrated-channel information bound](../../03-models/damage-limited-polarimetry.md) · [Optical loss in quantum metrology](https://www.nature.com/articles/ncomms2067)
