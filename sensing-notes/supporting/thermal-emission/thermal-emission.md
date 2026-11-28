# A passive thermal source for sensing correlated phase fluctuations

A warm, frequency-selective attenuator can emit the photons that read a subsequent cell’s phase. With coherent order, a control qubit can read the correlation between two such phase fluctuations, even though each emitted field alone is thermal. In one finite model, 100 switched specimens distinguish equal from opposite signs with 71.90% success. Every ordinary adaptive receiver has success at most 66.93% for the same 100 specimens and mean incident photon dose. The example requires a cold external field, one freshly hidden active band shared by the cells, and good overlap of each cell’s bath wavepacket between the two order paths.

## What the device measures

Each specimen has two passive cells \(A,B\). A fresh \(J\) selects one of \(d\) orthogonal input modes uniformly. Both cells act only there. Each first rotates the signal number phase and then couples the signal to its own thermal oscillator through a passive beamsplitter of power transmission \(\eta\). The two thermal oscillators are independent, each with mean occupation \(h\). Neither output reservoir nor its purification is accessible. Each cell can be visited exactly once as a whole. The ordinary and switched receivers have identical physical ports, bandwidth and exposure budgets. An arbitrary external phase reference, controls and quantum memory are free. All photons entering either scattering cell count toward the dose.

The target is \(\theta=\mathbb E[XY]\), with signs distributed as \(\Pr(X=x,Y=y)=(1+\theta xy)/4\). The phase kicks are \(\delta X,\delta Y\). The same \(J,X,Y\) apply in both order paths. The two thermal drives are uncorrelated and carry no phase record. A hidden active resonator family with telegraph-like phase perturbations is one possible simulation. The measured quantity is the correlation of these perturbations. The model requires experimental verification of their purely dispersive coupling, and of a common band that changes independently between specimens. Superconducting resonator experiments have observed random-telegraph frequency fluctuations, including perturbation of their dynamics by applied readout power. [Niepce et al., Science Advances (2021)](https://doi.org/10.1126/sciadv.abh0462)

## Physical switch and exact fringe

Use the single-particle basis \((a,e_A,e_B)\), \(r=\sqrt{\eta}\), \(t=\sqrt{1-\eta}\), \(z_x=\exp(i\delta x)\). The matrices lifted to bosonic Fock space are
\[
 S_A=\begin{pmatrix}rz_x&t&0\\-tz_x&r&0\\0&0&1\end{pmatrix},
 \qquad S_B=\begin{pmatrix}rz_y&0&t\\0&1&0\\-tz_y&0&r\end{pmatrix}.
\]
Each bath oscillator is attached to its own physical cell in both branches, once per branch. With a product of thermal inputs of mean occupations \((b,h,h)\), let \(D_0=\operatorname{diag}(b,h,h)\) and \(W=(S_AS_B)^\dagger S_BS_A\). The measured control coherence, normalized to 1 with both visits disabled, is
\[
 \nu_b(x,y)=\operatorname{Tr}[\rho\,\Gamma(W)]
  =\frac1{\det(I+D_0-D_0W)} .
\]
Indeed, writing \(Q=D_0(I+D_0)^{-1}\) gives \(\rho=\det(I-Q)\Gamma(Q)\). Summing the trace on symmetric tensor powers yields \(\operatorname{Tr}\Gamma(QW)=1/\det(I-QW)\). This traces every thermal bath and its purification. Scalar phases multiplying either cell cancel between the two orders. The \(X\)-control readout has mean \(\mathrm{Re}\,\nu\).

Set \(n=(1-\eta)h\), the photons emitted into vacuum by one cell. For cold external vacuum, the determinant reduces to the two-bath minor. Its trace is \(2r^2+rt^2(z_y+\bar z_x)\) and its determinant is \(r^4+rt^2(z_y+\bar z_x)\). Consequently
\[
 \nu_0(x,y)=\big[(1+n)^2-rn(z_y+\bar z_x)\big]^{-1}.
\]
For general \(b\), the determinant is affine in the signal occupation. For \(h>0\) write \(L_0=1/\nu_0\), and put
\[
 L_{\rm eq}=1+h(1+h)\{3-\eta^2-2\eta-2r(1-\eta)[\cos(\delta x)+\cos(\delta y)]\}.
\]
Then \(1/\nu_b=L_0+(b/h)(L_{\rm eq}-L_0)\). This interpolates to thermal equilibrium at \(b=h\). The switch signal vanishes in external vacuum when the bath is cold or the loss is zero. At complete loss the cell erases its incident phase at the channel level and the fringe is phase-independent for vacuum.

Let \(s=\mathrm{Re}\,\nu_b(+,+)\) and \(o=\mathrm{Re}\,\nu_b(+,-)\). Averaging over fair signs gives a real mean \(v_\theta=(s+o)/2+\theta(s-o)/2\). A control \(X\) measurement gives \(F_{\rm sw}=(s-o)^2/[4(1-v_\theta^2)]\). At cold input and fixed \(0<\eta<1,\ h>0\), \(s-o>0\) whenever \(\sin\delta\ne0\). For weak kicks \(s-o=O(\delta^2)\) and \(F_{\rm sw}=O(\delta^4)\). For joint zero-mean unit-variance Gaussian phase amplitudes of correlation \(\theta\), the vacuum fringe also increases strictly with \(\theta\). Its series has coefficients
\[
 (1+n)^{-2}{k+\ell\choose k}
 \left(\frac{rn}{(1+n)^2}\right)^{k+\ell}
 e^{-\delta^2(k^2+\ell^2-2\theta k\ell)/2},\qquad k,\ell\ge0 .
\]
The binary finite constants below concern the specified telegraph model.

## Heat, incident dose and ordinary receivers

All inactive bins pass through both cells. At external occupation \(b\) in each bin the mean summed incoming dose per specimen is
\[
 D=2db+(1-\eta)(h-b).
\]
Each branch obeys \(u_{\rm out}=\eta u_{\rm in}+(1-\eta)h\). Over the two visits the heat delivered to the signal is \(h_{\rm P} f(1-\eta^2)(h-b)\) in a narrow band about frequency \(f\), with \(h_{\rm P}\) Planck’s constant. Broadband counts weight frequency as appropriate. For \(b=0\), the first emission contributes to the second visit’s dose. Heating and refreshing the reservoirs and operating a coherent router are additional physical costs. At fixed positive \(b\) the photon budget grows with \(d\), and the energy-only certificate eventually gives a constant ceiling on a possible advantage factor.

**Ordinary lower bound on specimens.** Give the ordinary receiver \(J\) and the second sign \(y\) as soon as the first input enters. It still has to infer the first sign to learn a correlation. Conditional on these flags, the unknown first phase has Kraus operators \(C_j+i\theta y S_j,\ i\sqrt{1-\theta^2}S_j\), with \(C_j=\cos(\delta n_j)\), \(S_j=\sin(\delta n_j)\). The known first attenuation and remaining flagged visit can be implemented subsequently. Averaging over the fresh flags gives zero Kraus derivative cross term and derivative norm operator \((1-\theta^2)^{-1}d^{-1}\sum_j S_j^2\). Thus
\[
 F_{\rm ord}^{(N)}(\theta)\le
 \frac{N}{1-\theta^2}\min\!\left\{1,\frac{4\kappa_\delta D}{d}\right\},
 \qquad \kappa_\delta=\sup_{m\ge1}\frac{\sin^2(m\delta)}m .
\]
The first term inside the minimum follows by directly observing the latent signs. At hypotheses \(\theta_0,\theta_1\), the chosen purifications have single-step overlap operator \(I-kd^{-1}\sum_j S_j^2\), with \(k=1-\theta_0\theta_1-\sqrt{(1-\theta_0^2)(1-\theta_1^2)}\). Cauchy–Schwarz across first visits and \(\sin^2(\delta n_j)\le\kappa_\delta n_j\) bound the cumulative overlap below by \(f_*=\max\{0,1-k\kappa_\delta ND/d\}\), assuming total mean dose \(ND\) at each endpoint. Equal-prior decision success is at most \([1+\sqrt{1-f_*^2}]/2\). This allows coherent adaptive memory, interleaving, classical choice of first port and unbounded second-visit energy in the genie relaxation. Each specimen supplies an independent \(J\).

**Ordinary matching protocol.** A receiver may count broadband thermal radiation, learn the emitting bin on a nonzero first count, then inject a probe there. A purely thermal first input yields a phase-invariant output and contains no first-sign record. Instead, pick one candidate bin, illuminate with \(\sqrt{1-w}|0\rangle+\sqrt w|1\rangle\), and coarse-project its first output onto the span of \(|2\rangle,|3\rangle\). This window can fire only when the candidate was active. Its conditioned number coherence retains first-sign information. Send the same probe into the located second cell and read a two-number \(Y\) measurement in the \(|0\rangle,|1\rangle\) window. The two \(Y\) bits' product has conditional mean proportional to \(\theta\).

For an explicit calculation decompose a thermal attenuator as vacuum loss of transmission \(\lambda=\eta/G\) followed by quantum-limited amplification of gain \(G=1+n\). This is a channel identity used to evaluate ordinary measurements on a passive device. Let \(q=n/G\). At photon number \(m\), the output diagonal is \(p_m=(1-w\lambda)q^m/G+w\lambda m q^{m-1}/G^2\), with the last term zero for \(m=0\). Consecutive-number coherence has magnitude \(c_m=\sqrt{w(1-w)\lambda(m+1)}q^m/G^{3/2}\). Window probability \(Q_m=p_m+p_{m+1}\) and sign contrast \(C_m=2c_m\sin\delta/Q_m\) give per-specimen Fisher information \(Q_2 Q_0(C_2 C_0)^2/d\) at \(\theta=0\). The incoming dose is \(w(1+Q_2/d)\). At the example below, \(w=0.2\) gives \(0.00109155/d\) information and an incident dose below \(0.4\). The success window only assumes allowed receiver preparation of a clean probe. This proves the ordinary \(\Theta(d)\) specimen scaling for fixed positive, bounded dose and fixed confidence at a fixed binary gap.

## Finite calibration targets

Choose \(\eta=0.9,\ h=4,\ \delta=\pi/4,\ d=1024\). At 5 GHz, a thermal occupation of 4 corresponds to 1.075 K, and \(b=10^{-4}\) to 26.1 mK. The external and bath values are proposed calibration targets. Primary thermometry in a propagating 5 GHz line has measured occupations from 0.001 to 0.4. Thermal microwave number fluctuations have been measured for mean occupancies 0.05 to 1.5. These observations establish ingredients for a hot/cold test. Neither measures the required hidden-band switch or its bath-overlap visibility. [Scigliuzzo et al., Physical Review X (2020)](https://doi.org/10.1103/PhysRevX.10.041054) · [Goetz et al., Physical Review Letters (2017)](https://doi.org/10.1103/PhysRevLett.118.103602) · [Partanen et al., Nature Physics (2016)](https://doi.org/10.1038/nphys3642)

| External photons per mode | Incident dose | Switch FI at zero | Ordinary FI upper bound | Certified ratio |
|---:|---:|---:|---:|---:|
| 0 | 0.40000 | 0.00337800 | 0.00078125 | 4.32 |
| 0.0001 | 0.60479 | 0.00337690 | 0.00118123 | 2.86 |
| 0.001 | 2.44790 | 0.00336703 | 0.00478105 | Below threshold |

At \(b=10^{-4}\) the conditional \(X\) means are \(s=0.70254620,o=0.61511316\). The optimal threshold on 100 independent control bits distinguishes \(\theta=\pm1\) with average success \(0.7189846\). The full ordinary bound gives \(0.6692888\). At \(d=8192\) and 400 specimens the numbers are \(0.8777962\) and \(0.7174599\). A phase of \(0.1\) radian at the cold-input point gives \(F_{\rm sw}=8.51\times10^{-6}\) and requires \(d\ge13604\) to beat this ordinary FI bound. The laboratory \(d\) counts resolvable, comparably coupled modes within the experiment's bandwidth and coherence interval. At fixed bandwidth, resolving finer frequency bins costs longer wavepackets.

Independent route decoherence attenuating the measured mean by a known factor \(v\) gives \(F=v^2(s-o)^2/[4(1-v^2v_\theta^2)]\). At the 1024-band, \(b=10^{-4}\) point the positive FI certificate requires \(v>0.6981\). This scalar model applies to independent control dephasing only.

## Why reservoir timing and input equilibrium matter

**Same cell at different times.** A physical resistor radiating into two orthogonal early and late thermal wavepackets supplies different bath oscillators on different order paths. Each oscillator then sees an interaction on only one branch. Tracing it produces the averaged amplitude \(\operatorname{Tr}_{e}[\tau_h B_{ae}]\), diagonal in signal number by phase symmetry. The two averaged phase-and-attenuation amplitudes commute. Control-only readout therefore loses all phase dependence for any input. In vacuum its coherence equals \([1+h(1-\sqrt{\eta})]^{-4}\), independent of the signs. A phase response seen under a path-independent classical noise injection need not survive this control. A narrowband stored thermal oscillator provides the shared mode if it stays coherent across the routing delay and refreshes between specimens.

For a real, phase-aligned bath overlap \(u\) in each cell, model the late wavepacket as \(u e_{\rm early}+\sqrt{1-u^2}\,e_\perp\), with independent thermal modes at \(h\). The same determinant on five modes computes the fringe, including unmatched radiation. In this model the numerical crossing for the 1024-band, \(b=10^{-4}\) example occurs at \(u=0.8697\). Measure the overlap or calibrate the fringe directly before interpreting a sensing comparison. Identical control-independent attenuation that also acts in every off-resonance bin may reduce visibility: when off-band target and reservoirs factorize, each bin contributes its own overlap and the net factor is their product. A calibrated off-band contrast of \(v_{\rm off}\) in each of \(d-1\) bins therefore gives \(v_{\rm off}^{d-1}\).

**Equilibrium.** At \(b=h\), \(L_{\rm eq}\) depends on the cosine of each phase, so \(s=o\) for fair binary signs. The marginal control has exactly zero information about their correlation. Even recovering the exterior and control yields at most \(O(1/d)\) information at zero correlation for this thermal-input strategy. To see this, both diagonal order branches output the product Gibbs state. The cross block conserves total occupation and factorizes across the inactive bins, so it is diagonal in the active number basis. Sign symmetry makes its parity-averaged diagonal real. At fixed number vector the control is therefore diagonal in \(X\), with mean the average of \(d\) bounded single-bin functions \(U(m_i)+\theta V(m_i)\). The \(m_i\) are i.i.d. thermal counts. At \(\theta=0\), \(\mathbb E U=\nu_h<1,\ \mathbb E V=0,\ |V|\le1-|U|\). The full FI is \(\mathbb E[\bar V^2/(1-\bar U^2)]\). On \(|\bar U|\le(1+|\nu_h|)/2\) it is bounded by a constant times \(\mathrm{Var}(V)/d\). The complementary event has exponentially small probability by Hoeffding, and its integrand is at most one. This conclusion concerns the specified product-Gibbs input. A receiver preparing new diagnostic states invokes a different illumination budget.

An imposed common phase bias \(\pi/2\) before both cells changes this equilibrium conclusion. The determinant now contains \(\cos(\pi/2+\delta x)=-x\sin\delta\). At \(\eta=0.9,h=b=4,\delta=\pi/4\), the equal- and opposite-parity means become \(0.1809211\) and \(0.1136364\), giving \(F_{\rm sw}=0.0011569\) at zero correlation. This is outside the centered-telegraph no-signal result. At any fixed \(b>0\) the equal-dose ordinary receiver may illuminate *all* bins with sufficiently weak vacuum–one-photon superpositions. Any first-output two- or three-photon event identifies \(J\) with zero false positives, while retaining first-sign coherence. Its chance per specimen is independent of \(d\). This gives a constant-rate ordinary correlation test under an extensive dose and flexible external preparation.

**Access and competing measurements.** If brightness carries either phase sign, passive power measurements can sense \(\theta\) directly. If one can access the bath readout, external residue, a repeatable \(J\), or split the phase element from the attenuator, the first-visit bound must be redone. A free location pilot before both phases invalidates the hidden-band dilution. A continuously warm active cell with a cold exterior reveals \(J\) with probability \(1-(1+n)^{-m}\) over \(m\) independent pre-trigger packets. Gating the thermal coupling with the indivisible visit, or charging the pilot and specifying how the specimen changes, is therefore important. Continuous receiver monitoring, branch timing, heat flow, off-resonance loss, total observation time and sample reset must be specified before a claim about a real material. Previously published switch metrology with thermal qubit noise already shows that thermalization can imprint a phase on a control. The distinct claim here is a passive bosonic correlation task with an all-adaptive photon-dose comparison and explicit equilibrium and bath-timing tests. [Chapeau-Blondeau, Physics Letters A (2022)](https://arxiv.org/abs/2211.01684)

The accompanying numerical check compares the closed form against the physical five-mode matrices at 80 parameter choices, tests the two no-signal limits, and computes the binomial decisions, ordinary witness, and visibility thresholds.
