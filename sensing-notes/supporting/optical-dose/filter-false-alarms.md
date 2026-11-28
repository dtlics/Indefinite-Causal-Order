# Detecting misregistered elliptical polarizers with nonzero false alarms

A switched order measurement can keep a finite advantage when spurious dark counts are present. With eight fresh polarizer pairs and a 0.5% dark/bright readout error on surviving photons, it detects a \(30^\circ\) misregistration of their polarization axes with **12.6179% probability** and a **0.9957% probability of any false alarm**. Every ordinary receiver using the same eight pairs has detection probability at most **11.5604%** at that false-alarm budget, including with coherent memory. These percentages compare a specific low-false-alarm operating point.

Each film offers one opening carrying vacuum or one photon. The ordinary receiver may replenish the photon at the second film, use entangled ancillas, bypass either film coherently, and interleave different pairs. The advantage depends on this occupancy constraint. An ordinary spin-one singlet with two photons traversing each film can already outperform the switched one-photon protocol in detection per absorbed photon. Each specimen has a new independent Haar frame, and its two transmitting eigenpolarities are independently sign-swapped. These are genuinely elliptical polarization axes. For ordinary linear plates in a known plane there is a forward simulation. [Elliptical polarizer model and full process certificate](../../03-models/elliptical-filter-axes.md) · [Planar film comparison](film-axes.md) · [Ordinary multiphoton counterexample](multiphoton-filter-axes.md) · [Tolerance to rare multiphoton arrivals](occupation-tails.md)

## A single-pair receiver operating curve

Write \(t=\sin^2\theta\) for the squared sine of the angle between the Stokes axes. The null has \(t=0\); the example uses \(t=1/4\). Under an alternative, the ideal switch returns a transmitted dark result with probability \(t/16\). The total transmission is \(1/4\) under either hypothesis. If a fraction \(f\) of registered dark/bright labels are independently reversed, the per-attempt false alarm and detection probability are
\[
\alpha_{\rm sw}=f/4,\qquad \beta_{\rm sw}=f/4+(1-2f)t/16 .
\]
Absorption consumes \(3/4\) photon on average per attempted pair. This readout model counts a false dark only on surviving photons. One can instead insert measured unconditional \((\alpha,\beta)\) into the ordinary bound below.

For any ordinary yes/no measurement with null probability at most \(\alpha\), let \(p_A\) be the probability that its first film receives a photon. At ideal principal transmission amplitudes \(1,0\), its detection probability obeys
\[
\boxed{\ \beta_{\rm ord}\le\alpha+\frac{t}{16}
                \left(\frac34\sqrt{p_A}+\sqrt{\alpha}\right)^2 .\ }
\]
For example, \(t=1/4,\ f=0.01\) gives \(\alpha=0.0025\), switched detection \(0.0178125\), and ordinary detection at most \(0.0125\), even granting \(p_A=1\). The comparison at equal false-alarm probability gives a strict one-pair gap for every \(t>0\) when \(f<[(2\sqrt2-1)/6]^2=0.092865\ldots\).

To derive the bound, let \(J_t\) be the two-film process matrix, \(E\) the effect for reporting an alarm, and \(P\) the projector onto the antisymmetric spin-one sector of the two traceless Pauli vectors. Write \(L=t/24\). The part \(J_{\rm b}(t)=J_t-LP\) is positive and \(J_{\rm b}(t)\preceq J_0\). Indeed the spin-zero and spin-two weights in \(J_{\rm b}\) decrease linearly with \(t\) and its other sectors are constant. All normalizations below use unnormalized Choi vectors.

The process certificate constructs \(R=P+U\) with \({\rm Tr}(ERR^\dagger)\le(27/32)p_A\) and \(UU^\dagger\preceq(3/2)J_0\). The first bound follows by tracing the two causal slots in turn; its final marginal is proportional to the active-input projector. For the second, \(UU^\dagger\) is supported on the first active triplet tensored with the second scalar mode, whose strictly positive \(J_0\) eigenvalue and \(UU^\dagger\) coefficient are both checked by exact rational matrix arithmetic. The Hilbert–Schmidt triangle inequality now gives
\[
\sqrt{{\rm Tr}(EP)}
 \le \sqrt{{\rm Tr}(ERR^\dagger)}+\sqrt{{\rm Tr}(EUU^\dagger)}
 \le \sqrt{27p_A/32}+\sqrt{3\alpha/2}.
\]
Applying \(J_t\preceq J_0+LP\) gives the displayed operating curve. [Exact 81-dimensional matrix checks](../../03-models/check_elliptical_filter_axes.py)

## A comparison per absorbed photon

Both hypotheses have the same first-film marginal. Its mean absorption is \(p_A/2\). The independent sign of the second film makes its expected absorption half the probability of illuminating that film, even conditional on the history before this opening. Thus a one-pair receiver's total expected dose \(D\) is the same under either hypothesis and satisfies \(D\ge p_A/2\).

The exact receiver bound can charge both active crossings. After tracing over the second output, \(RR^\dagger\) has eigenvalue \(9/16\) on the first active triplet with the second input active, and \(1/4\) on that triplet with the second input in vacuum. On the active block the probability of illuminating the second film contributes at least \(b^2=1/4\) times the first-triplet contribution, since the one-film marginal contains the independent Pauli-triplet block with coefficient \(2b^2/3\). On the vacuum block the first exposure alone contributes. Consequently the coefficient \(9/16\) in the first-exposure bound can be replaced by
\[
 \Gamma_D=\max\{(9/16)/(1+b^2),1/4\}=9/20
\]
when charging the *sum* of the two exposure probabilities, \(2D\).

Impose the same budget of \(\rho\) false alarms per expected absorbed photon. Then the Hilbert–Schmidt bound gives
\[
 \frac{\beta_{\rm ord}-\alpha_{\rm ord}}D
 \le\frac{t}{16}\left(\sqrt{9/10}+\sqrt{\rho}\right)^2 .
\]
For the switch, \(\rho=f/3\) and the excess detection probability per absorbed photon is \((1-2f)t/12\). At \(t=1/4,\ f=0.01\) it gives \(0.02041666\) against an ordinary ceiling of \(0.01582622\), a **29.00% gain**. At \(f=0.05\), corresponding to 90% readout visibility, the two rates are \(0.01875\) and at most \(0.01815025\), a **3.30% gain**. Adding the common false-alarm allowance to both rates gives the corresponding total detection comparison. For example, at 90% visibility total detection per dose is \(0.03541666\) against at most \(0.03481692\). The sufficient range is \(\sqrt{1-2f}>\sqrt{27/40}+\sqrt f/2\), or \(f<0.0571510\ldots\). This compares one-pair sensing protocols, including probabilistic illumination.

## An eight-pair test with quantum memory

For \(N\) fresh pairs the switch reports a defect if any registered result is dark. Its false alarm is \(\alpha=1-(1-f/4)^N\); its detection probability is \(1-(1-\beta_{\rm sw})^N\). An ordinary global test at that same false-alarm cap obeys
\[
 \beta_{\rm ord}^{(N)}\le \alpha+
      NL\left(\sqrt{27/32}+\sqrt{3\alpha/2}\right)^2+
      \binom N2(9L/4)^2 .
\]
Expand each \(J_t=J_{\rm b}+LP\) in the global measurement probability. The term with no \(P\) is bounded by \(\alpha\) because \(J_{\rm b}\preceq J_0\). For each term with exactly one \(P\), replacing all other \(J_{\rm b}\) by \(J_0\) produces a valid one-pair ordinary tester, with null probability at most \(\alpha\) and active-input probability at most one. This gives the middle term, using the bound on \({\rm Tr}(EP)\) above.

For two or more insertions of \(P\), bound their sum by the sum over all pairs of specified insertions, with physical \(J_t\) in the remaining positions. The local projector satisfies \(P\preceq(9/4)C\), where \(C\) consists of two ordinary independent trace-preserving channels. On each active slot take the equal mixture of \(X,Y,Z\), with Choi block \(2/3\) times the triplet projector, and complete the vacuum block with a vacuum output. Their product has eigenvalue \(4/9\) on the range of \(P\). Each two-insertion contribution is then at most \((9L/4)^2\) by normalization of a physical ordinary experiment. This argument is valid for interleaved slots and arbitrary retained external quantum memory.

| Pairs | Flip rate on surviving photons | Any false alarm | Switched detection | Ordinary upper bound |
|---:|---:|---:|---:|---:|
| 2 | 2% | 0.99750% | 3.9600% | 3.3096% |
| 4 | 1% | 0.99626% | 6.9368% | 5.8395% |
| 8 | 0.5% | 0.99564% | 12.6179% | 11.5604% |

The eight-pair switch spends six absorbed photons in expectation under either hypothesis. The ordinary upper permits every single-photon/vacuum illumination strategy within the same eight-pair cap. The bound does not price an unlimited number of additional specimens using only their mean absorbed dose. [Run the finite false-alarm checks](check_filter_false_alarms.py)


