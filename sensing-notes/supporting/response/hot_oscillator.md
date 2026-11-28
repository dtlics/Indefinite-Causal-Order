# Reading the polarity of a force on a hot oscillator

**A two-contact quantum switch can read the sign of a weak quadrature force through a hot, inaccessible oscillator.** With mean occupation 100 and each displacement limited to 0.20 in dimensionless oscillator units, five independent oscillators give a predicted success probability of 0.695. Any chronological protocol with the same two contacts per oscillator has success at most 0.532 with five, and needs at least 146 to reach two-thirds. A third contact with the reference force suffices to match the ideal switch at the same integrated force. This last fact determines where the exposure saving could matter.

An accessible final quadrature or a phase-rotatable reference offers another ordinary solution in one specimen. The result therefore concerns a sealed mode with a fixed pair of orthogonal, single-use couplers. The observable is the sign of a symplectic cross response, equivalently the polarity of the second force relative to a reference quadrature. The commutator is a scalar, so the phase can also be used coherently to identify a repeated modulation pattern. The probabilities below are theoretical, with independent numerical checks. No device implementing all the access conditions at these temperatures has been identified.

## The two contacts

Each specimen contains a fresh oscillator in a thermal state of mean occupation \(\bar n\), uncorrelated with the lab and every other specimen. Define \(\gamma=2\bar n+1\). In a common rotating frame the two ports implement the displacements
\[
 A=D(a),\quad B_c=D(icb),\quad c\in\{-1,1\},\qquad a,b>0.
\]
The hidden bit \(c\) is common across specimens. The mode and its purification are inaccessible. Each port can be encountered once per specimen. The experimenter can choose which comes first. The switch adds coherent control of that choice. In both arms the same port delivers the same force, with stable signs and phase reference. The traveling object must carry the same mode, including its initial state, through the two gates.

The chronological strategy receives a strong meter interface. Its reference contact can apply \(D(S)=\sum_u P_u\otimes D(u)\) for any accessible Hermitian \(S=\sum_u uP_u\) with \(\|S\|\le a\). The other contact can apply \(D(icR)\) with \(\|R\|\le b\) in exactly the same way. The meter may include arbitrary ancillas and a quantum memory. Intermediate operations, adaptive control, measurements, either classical order and interleaved visits to different specimens are allowed. Access to a field monitor revealing \(c\), cooling or replacing the specimen, reading out the oscillator, or synthesizing extra reference contacts would describe a different instrument.

The displacement conventions are
\[
 D(z)D(w)=e^{i\operatorname{Im}(zw^*)}D(z+w),\qquad
 \operatorname{Tr}[\rho_{\rm th}D(z)]=e^{-\gamma |z|^2/2}.
\]
Displacements applied in the two orders therefore differ only by \(e^{2icab}\), up to the choice of branch labels. Either branch leaves the same oscillator state. Applying the switched conditional phase successively to one meter, starting in \(|+\rangle\), gives equal-prior discrimination success
\[
 P_{\rm sw}(T)=\tfrac12[1+|\sin(2Tab)|]
\]
after \(T\) independent specimens. Read the appropriate signed meter quadrature. Only the first coherent lobe is needed. With equal weak caps \(a=b\), order \(1/a^2\) specimens suffice for fixed confidence, independent of their initial temperature.

## A causal simulation including relaxation

Let \(\eta=e^{-\kappa\tau/2}\) be the **amplitude** transmission between contacts spaced by \(\tau\), for energy-decay rate \(\kappa\). Model this interval by a beam splitter with an inaccessible independent thermal mode at the same occupation. Take the reference contact first. Two meter histories can have strengths \((u,v)\) and \((u',v')\), where \(u,u'\) are eigenvalues of \(S\) and \(v,v'\) of \(R\). Tracing the oscillator and thermal bath multiplies their interference term by
\[
 G_c(u,v;u',v')=
 e^{-\gamma[(u-u')^2+(v-v')^2]/2}
 e^{i\eta c(u+u')(v-v')}.
 \tag{1}
\]
One way to check (1) is to propagate both displacements through the beam splitter. A trajectory has outgoing displacement vector \((\eta u+icv,-\sqrt{1-\eta^2}\,u)\) and scalar phase \(\eta cuv\). Using the Weyl product to compare trajectories gives (1). The orthogonal quadratures and equal bath temperatures give the simple real exponent. With reversed contact order relabel the first and second eigenvalues and change the sign of \(c\). Equation (1) applies term by term through an arbitrary intermediate operation on the accessible systems.

There is an exact implementation of this chronological process with a Gaussian meter. At the first contact, dephase the first generator \(S\) by a zero-mean Gaussian random phase of variance \(\gamma-\eta^2/\gamma\). Then apply the diagonal measurement operators
\[
 M_{\xi,c}=(2\pi\gamma)^{-1/4}
             \exp[-(\xi-2\eta c S)^2/(4\gamma)] .
\]
Store the outcome \(\xi\) in the simulator. Apply the user's intermediate operations and at the second contact apply \(e^{i\xi R}\), then discard \(\xi\). In matrix elements the first dephasing gives the factor \(e^{-(\gamma-\eta^2/\gamma)(u-u')^2/2}\). The product \(M_{\xi,c}(u)M_{\xi,c}(u')\) gives \(e^{-\eta^2(u-u')^2/(2\gamma)}\) times a normal density of variance \(\gamma\) centered at \(\eta c(u+u')\). Its Fourier transform at \(v-v'\) gives both remaining factors of (1). This proves equality of the whole accessible process for each sign, including interventions between contacts.

For a many-specimen bound, interpolate \(c\) in the Gaussian measurement by a real \(\lambda\in[-1,1]\) and keep the initial dephasing fixed. Only the endpoints must describe the physical hypotheses. The parameter enters once per specimen in the isometry
\[
 V_\lambda=\int d\xi\,|\xi\rangle M_{\xi,\lambda}.
\]
Its record can be dephased and stored until the second contact. The first two Gaussian moments imply
\[
 V_\lambda^\dagger\partial_\lambda V_\lambda=0,\qquad
 (\partial_\lambda V_\lambda)^\dagger\partial_\lambda V_\lambda=
 \eta^2 S^2/\gamma .
\]
Purify the meters, controls, intermediate channels and simulator. When differentiating the serial state preparation, the cross term between the new isometry derivative and the derivative of its input vanishes by the first identity. The second identity bounds the increment of the squared derivative norm by \(\eta^2 a_*^2/\gamma\), with \(a_*=\max(a,b)\) covering either first port. This reasoning permits a classical record to choose the first port and the generator, by applying the bound blockwise. All visits to second ports are parameter independent in the simulation. Interleaved specimens therefore obey the same bound. Integrating the pure-state projective speed from \(-1\) to \(1\) and tracing out the simulator gives, for any final meter measurement,
\[
 D_{\rm ord}(T)\le
 \sin\!\left(\min\left\{\frac{\pi}{2},\,2\eta a_*\sqrt{T/\gamma}\right\}\right),
 \qquad P_{\rm ord}(T)\le \frac{1+D_{\rm ord}(T)}2 .
 \tag{2}
\]
Here \(D\) is trace distance. In particular \(P_{\rm ord}\ge 2/3\) requires
\[
 T\ge\frac{\gamma[\arcsin(1/3)]^2}{4\eta^2a_*^2}.
\]
This is a lower bound on required specimens, with peak force caps and at most one contact of each type on each specimen. It does not assign any advantage to inserting dead time or discarding signal in a comparison experiment.

The dependence on temperature is achievable in the chronological model. Pump the stronger first quadrature at \(a_*\), then read the other with a Ramsey-branch strength difference \(1/\sqrt{\gamma}\), provided this is at most twice the smaller cap. The signed mean is \(\pm e^{-1/2}\sin(2\eta a_*/\sqrt{\gamma})\). Repeating independently gives fixed confidence in \(O(\gamma/(\eta^2a_*^2))\) specimens when the angle is small. The upper and lower bounds have the same scaling at high occupation. For equal weak caps and negligible loss, the switched protocol thus saves a factor proportional to \(\bar n\) in specimen count.

## What finite damping costs

Write \(\ell=(1-\eta)(a^2+b^2)\). The two orders' final displacement vectors differ by
\[
 ((1-\eta)(icb-a),\sqrt{1-\eta^2}(icb-a))
\]
up to a common sign. Their squared separation is \(2\ell\). Their relative Weyl product contributes no additional phase after including the bath. The switched meter coherence for one packet is exactly
\[
 L_c=e^{-\gamma\ell}e^{2i\eta cab}.
\]
Consequently \(D_{\rm sw}(T)=v^T|\sin(2T\eta ab)|,\ v=e^{-\gamma\ell}\). A separate independent interferometer contrast \(v_{\rm ext}\) per packet multiplies \(v\). A path-closure error \(\delta\) in a single thermally populated mode contributes a factor \(e^{-\gamma|\delta|^2/2}\) for that mismatch in isolation. Its coherent combination with a known pre-existing mismatch must use the squared norm of the total difference. Both heating and phase-space misalignment become important as the temperature rises.

| \(\bar n=100,\ a=b=0.20\) | Specimens | Switched success | Chronological upper bound | Minimum chronological specimens for \(2/3\) |
|---|---:|---:|---:|---:|
| \(\kappa\tau=0\) | 5 | 0.69471 | 0.53152 | 146 |
| \(\kappa\tau=0\) | 20 | 0.99979 | 0.56292 | 146 |
| \(\kappa\tau=0.001\) | 5 | 0.68695 | 0.53151 | 146 |
| \(\kappa\tau=0.001\) | 20 | 0.92558 | 0.56289 | 146 |
| \(\kappa\tau=0.010\) | 5 | 0.62977 | 0.53137 | 147 |
| \(\kappa\tau=0.010\) | 20 | 0.60052 | 0.56261 | 147 |

Longer coherent accumulation can reduce success when the contrast has decayed. The \(\kappa\tau=0.001\) example needs the two kicks within \(10^{-3}\) of the energy-decay time. A device with a measured 1 ms energy-decay time would need a 1 μs gap in this example. The table also assumes a stable, retained meter across specimens. With an erased chain and random guessing on failure, a binary-run survival probability \(p\) multiplies \(D_{\rm sw}\) by \(p\). Per-specimen and final detector losses should be distinguished when translating this table into attempted runs.

## An exact three-contact counterexperiment

If the reference port can be used twice, prepare a Ramsey meter with eigenvalues \(s=\pm1\). First apply \(D(sa/2)\), next one full unknown \(D(icb)\), then \(D(-sa/2)\). In the ideal rotating frame,
\[
 D(-sa/2)D(icb)D(sa/2)=e^{iscab}D(icb).
\]
The relative meter phase is exactly \(2cab\), independent of the initial oscillator state. The total absolute displacement on each quadrature equals the switched experiment's, and the unknown force is used once. A programmable continuously available reference drive makes this three-contact control decisive.

The echo also works with relaxation. Let \(\eta_1,\eta_2\) be the amplitude transmissions between successive kicks, with \(\eta_1\eta_2=\eta\) fixed by the same total duration \(\tau\). Propagating the two meter histories through the two independent thermal beam splitters gives
\[
 L_c^{(3)}=\exp[-\gamma(1-\eta)a^2]\,\exp[2i\eta_2 cab].
\]
Only the first and third forces differ between histories, which removes \(b^2\) from the visibility exponent. Reducing the central force to \(\eta_1 b\) matches the switched phase \(2\eta cab\) with higher contrast at the same wall-clock duration under instantaneous-pulse assumptions. A new experiment needs a specimen or apparatus that physically limits the reference port to one encounter, or a separately quantified cost of revisiting it.

The established displacement-switch theory and optical demonstrations already measure the geometric phase. Closed-loop oscillator sensing has also been proposed explicitly for hot initial states, and ion motion has been interrogated by spin-dependent displacements. The specific contribution developed here is the Gaussian simulation and temperature-dependent upper bound for the entire two-contact chronological experiment, together with its stationary thermal-loss correction. Priority for that restricted access result is unverified. [Zhao, Yang and Chiribella](https://arxiv.org/abs/1912.02449) · [Yin et al., optical displacement switch](https://arxiv.org/abs/2303.17223) · [Guo et al., high-efficiency displacement switch](https://arxiv.org/abs/2505.03290) · [Suri et al., hot geometric force sensing](https://arxiv.org/abs/2511.21983) · [Flühmann and Home, conditional displacement readout](https://doi.org/10.1103/PhysRevLett.125.043602)

A final quadrature readout gives an even shorter ordinary counterexperiment. Set the reference strength to zero, use one signed contact \(D(icb Z_{\rm meter})=\exp(i\sqrt2\,cbQZ_{\rm meter})\) with \(Q=(a_{\rm osc}+a_{\rm osc}^\dagger)/\sqrt2\), and read the final \(Q\) together with the Ramsey meter. Position commutes with that contact. Conditional on \(Q=q\), the two possible meter states have trace distance \(|\sin(2\sqrt2 bq)|\). Choose the sign of the meter result using the homodyne record. The success probability is
\[
 P_{Q}=\frac12[1+\mathbb{E}|\sin(2b\sqrt\gamma\,Z)|],\qquad Z\sim\mathcal N(0,1).
\]
It approaches \(1/2+1/\pi=0.81831\) as \(b\sqrt\gamma\) grows and already equals 0.81831 to five decimal places at \(b=0.20,\gamma=201\). **One ordinary contact and position readout beat the five-specimen switch in the table.** If the homodyne adds independent Gaussian imprecision of variance \(\sigma^2\) referred to \(Q\), write \(V=\gamma/2\), \(k=2\sqrt2 b\). Conditional on the noisy reading, the posterior position is Gaussian with variance \(V_p=V\sigma^2/(V+\sigma^2)\) and its conditional mean has variance \(V-V_p\). Thus the achieved trace distance is \(e^{-k^2V_p/2}\mathbb E|\sin(k\sqrt{V-V_p}\,Z)|\), approaching \((2/\pi)e^{-4b^2\sigma^2}\) at high temperature. A native inaccessible mechanical or internal field quadrature is therefore a central experimental requirement.

A phase-rotatable reference also changes the answer even with precisely two contacts and a fully inaccessible mode. Choose its quadrature parallel to the unknown force, use \(d=\min(a,b)\), and apply \(D(idZ_{\rm meter})\) followed by \(D(icdZ_{\rm meter})\). At zero loss the two kicks cancel for \(c=-1\), while \(c=+1\) gives an \(X\)-fringe \(e^{-8\gamma d^2}\). The ordinary single-shot success is \(1/2+(1-e^{-8\gamma d^2})/4\), essentially \(0.75\) in the table's example. Two independent shots reach approximately \(0.875\). With the same stationary loss the two fringes are \(v_c=\exp[-4\gamma d^2(1+c\eta)]\), and the success is \(1/2+(v_--v_+)/4\). A known residual quadrature overlap \(g\) replaces \(\eta\) by \(\eta g\) in those fringes. Choosing \(4\gamma d^2=1\) when the caps permit gives a one-shot success excess \(e^{-1}|\sinh(\eta g)|/2\). Thus even a small fixed calibrated overlap opens an ordinary sign measurement whose specimen cost stays finite as temperature rises. The orthogonal fixed-axis requirement rules out reference phase rotation and free inter-contact phase-space rotation of the oscillator. In a freely precessing mode, moving a pulse by one-quarter period can supply exactly that rotation, so the native timing window matters.

## Sensing a pattern over time

Suppose the source presents a periodic polarity sequence \(c_t=(-1)^{\nu\cdot t}\) of \(M=4^s\) chips, with label \(\nu\) and the bitwise inner product taken modulo two. Label zero gives a constant positive source. Each tick brings an independent hot mode. The clock and origin are calibrated. The unknown label is global across the repeated pattern. A single ideal switch supplies the phase \(2ab\,c_t\) while leaving no record of its control in the oscillator. Selecting the order with a reversible Boolean function of a filter register therefore applies that phase directly on the selected register components. Every register component uses both force contacts at that tick. This realizes a clean computational sensing interface without a query addressed to a freely chosen time in the past. Allen et al. consider analog signals with unknown frequency and phase; the present alphabet instead consists of synchronized temporal polarity codes. [Allen et al., quantum computation for sensing](https://arxiv.org/abs/2501.07625)

For completeness, let \(q(x)=\sum_{j=0}^{s-1} x_{2j}x_{2j+1}\pmod2\), and choose the order at chip \(t\) by \(f(x,t)=[1+(-1)^{q(x\oplus t)}]/2\). Prepare equal amplitudes over \(x\). For \(\nu\ne0\), the binary Fourier transform gives
\[
 \sum_t f(x,t)c_t=(\sqrt M/2)(-1)^{q(\nu)}(-1)^{\nu\cdot x}.
\]
For \(\nu=0\) the sum is constant in \(x\). Set \(a^2=b^2=\pi/(M\eta)\) and use \(r=\sqrt M/2\) periods. Then \(2\eta ab=2\pi/M\), and the accumulated phase for a nonzero label is \(\pm(\pi/2)(-1)^{\nu\cdot x}\). A binary Fourier transform returns the label with unit probability at \(\eta=1\). Any two distinct filter strings differ at \(N/2\) of the \(N=Mr\) chronological encounters because the derivative of \(q\) along a nonzero binary shift is a balanced linear function. With finite damping, their coherence acquires the same real factor \(v^{N/2}\). The exact success probability becomes
\[
 P_{\rm sw}=\frac1M+\left(1-\frac1M\right)
   \exp\!\left[-\frac{\pi\gamma(1-\eta)\sqrt M}{2\eta}\right].
\]

For any pair of labels, interpolate their physical signs separately at each known tick. The interpolation slope has modulus at most one, so the causal simulator still gives (2). For equal caps the ordinary worst-case requirement \(P_{\mathrm{correct}}\ge2/3\) therefore costs at least \(\gamma M [\arcsin(1/3)]^2/(4\pi\eta)\) specimens. For example \(M=16,\ \gamma=401,\ \kappa\tau=0.0002\) gives \(P_{\rm sw}=0.79119\) after 32 specimens, while at least 59 chronological specimens are required for \(2/3\). In the ideal joint limit \(\gamma\propto M\), switched and chronological counts are respectively \(O(M^{3/2})\) and \(\Omega(M^2)\). Keeping a nonvanishing success probability with relaxation requires \(\gamma(1-\eta)\sqrt M=O(1)\). The comparison does not establish a growing dictionary-size advantage at fixed temperature or for arbitrary continuous-frequency sources.

## A laboratory test that could decide applicability

A candidate is a packet carrying a thermally mixed transverse or mechanical mode through two single-pass force regions. A path or polarization meter routes the same packet through the regions in either order and survives to control later packets. An encapsulated device that emits only the meter would supply the required inaccessible readout. In an optical test an incoherent ensemble of Gaussian-distributed phase-space offsets could prepare the thermal mode, provided its displacement records are destroyed or genuinely unavailable to the observer. Cooling a freely available optical probe and reading its output field would open additional ordinary protocols. A nonreciprocal traveling phonon whose reverse path couples a different thermal mode would also fail the common-mode requirement.

A calibration run with a blinded source-polarity controller would measure four quantities: the two individual displacement caps, the input thermal characteristic function and interpacket correlations, the amplitude transfer \(\eta\) across the kick interval, and the order interferometer's phase and contrast for both polarities. Vary the occupation at fixed caps and fit the predicted log contrast \(-\gamma(1-\eta)(a^2+b^2)\), including the independent optical contrast. Then compare the chronological pump–Ramsey data to its predicted signed mean before testing the concealed bit. Independent freshly emitted modes are the cleanest implementation. For a recycled stationary mechanical mode the reset time or measured memory must enter the cost model. Simply waiting one short kick interval gives strongly correlated samples. A retained meter must span the full sequence, including transport or reset delays.

These checks establish whether the native device offers a one-pass force measurement; they also identify the conventional three-pulse experiment whenever the reference can be applied a second time. No claimed black-hole, gravitational-wave or astrophysical reach follows from this oscillator model.

[Reproduce the numerical checks with Python and NumPy](verify_hot_oscillator.py)
