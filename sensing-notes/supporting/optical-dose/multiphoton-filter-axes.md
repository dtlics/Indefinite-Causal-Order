# Four ordinary photons can detect a tilt between absorbing films

A pair of ideal polarizers has either aligned axes or a relative Poincaré-sphere angle \(\theta\), with \(t=\sin^2\theta\) and \(0\leq\theta\leq\pi/2\). Their common orientation is uniformly random. Each film independently chooses which end of its axis transmits. **Two simultaneous photons at each film suffice to detect misalignment with probability \(2t/3\), zero false alarms and two absorbed photons on average.** This gives four times the conclusive probability per absorbed photon of the one-photon switched dark-port measurement. At \(\theta=30^\circ\), matching its dose of 0.75 photons per fresh pair gives a conclusive probability of **6.25%**, compared with **1.5625%** for the switch.

The comparison changes one experimental condition. Each film still opens once, and its signed axis stays fixed throughout that opening. Its input can now carry multiple photons in the same spatial and temporal mode. The single-photon-port result remains applicable when a physical constraint enforces that occupancy. All dose calculations charge photons absorbed at either film, including shots with no conclusive result. The primary concern is a fragile sample for which several simultaneous incident photons remain a physically admissible probe. [Single-photon comparison](../../03-models/elliptical-filter-axes.md)

## What the detectors see

Prepare the polarization singlet of two spin-one systems. Each optical beam has exactly two photons. In horizontal and vertical number notation the input is

\[
 |\Sigma_1\rangle=\bigl(|2,0\rangle_A|0,2\rangle_B
 -|1,1\rangle_A|1,1\rangle_B+|0,2\rangle_A|2,0\rangle_B\bigr)/\sqrt3.
\]

Send beam \(A\) through the first film and beam \(B\) through the second in parallel. Record their transmitted photon counts \(k,l\). A conclusive result occurs when **exactly one detector records one photon**. Along coincident axes the singlet has complementary counts. Reversing either hidden sign changes its count from \(k\) to \(2-k\), preserving the event \(k=1\). Each beam separately has probability \(1/3\) of transmitting one photon. Given one transmitted photon at \(A\), the other beam is the spin-one state of zero magnetic number along the same axis. Its probability of zero magnetic number along the second axis is \(\cos^2\theta\). Thus

\[
 \Pr[(k=1)\mathbin{\mathrm{xor}}(l=1)]=2/3-2\cos^2\theta/3=2t/3.
\]

Each film absorbs one photon on average for either hypothesis. To match both individual film doses of the balanced switch, illuminate a known random fraction \(3/8\) of fresh pairs. In the example above, 13 prepared four-photon pulses give \(1-(5/6)^{13}=90.65\%\) probability of at least one conclusive event. Stopping at the first such event gives \(12[1-(5/6)^{13}]=10.88\) mean absorbed photons under the alternative and 26 under alignment. The one-photon switch uses 43.26 and 110.25 respectively at the 90.12% operating point in the single-photon analysis.

Howell, Lamas-Linares and Bouwmeester produced this spin-one singlet and measured the same binary polarization observable at different analyzer orientations in a Bell experiment. Cable and Durkin studied multiphoton spin-singlet rotation metrology. The use here is their observable as a specimen-damage comparator with both rejected beams inaccessible. [Spin-one optical experiment](https://doi.org/10.1103/PhysRevLett.88.030401) · [Singlet rotation metrology](https://doi.org/10.1103/PhysRevLett.105.013603)

## Partial transmission at a regular operating point

The four-photon receiver also measures partial polarizers. Let \(P,Q\) be the *power* transmissions of their bright and dim eigenpolarizations. If the incident beam contains one photon of each eigenpolarization, let \(u_k\) denote the distribution of the sum of independent Bernoulli variables with probabilities \(P,Q\). If both photons have the same eigenpolarization, sign averaging gives the count law \(v_k=[\mathrm{Bin}(2,P)_k+\mathrm{Bin}(2,Q)_k]/2\). Conditioning on which beams initially have one photon of each type gives the full joint count law

\[
 p_{kl}(t)=\big[u_k u_l+2v_kv_l-t(u_k-v_k)(u_l-v_l)\big]/3.
\]

For the example with amplitude transmissions 0.95 and 0.05 and \(t=1/8\), the ordinary count measurement has Fisher information **1.227105** per illuminated pair and dose **2.19**. Its illumination probability can be set to \(0.79524375/2.19\), independently of the specimen, to match the switched dose under either hypothesis. Keeping the known launch flag gives **0.445593** Fisher information per fresh pair, **29.1% more** than the ideal one-photon switched measurement's 0.345142. This comparison includes all count outcomes. Hardware that cannot supply the heralded pulse at this rate also incurs a preparation or sample-throughput cost.

## How the optimal dose scales at small tilt

Use a polarization singlet of two integer spins \(j\), carrying \(2j\) simultaneous photons per film. The mean total absorption is \(2j\). Report misalignment when the two transmitted counts have different parities. A hidden sign flip takes \(k\) to \(2j-k\) and preserves its parity. In the spin representation parity is \((-1)^j e^{i\pi J_n}\). The singlet converts the product of the two measured parities into the normalized trace of two spin rotations by \(\pi\). Their composition is a rotation by \(2\theta\), up to orientation and a full turn which is the identity for integer spins. Summing its eigenvalues \(e^{2im\theta}\), for \(-j\leq m\leq j\), gives

\[
 p_j=\tfrac12\left(1-\frac{\sin[(2j+1)\theta]}{(2j+1)\sin\theta}\right),\qquad p_j(0)=0.
\]

For the specified nonzero alternative choose \(j=\lceil(\pi/\theta-1)/2\rceil\). Then \((2j+1)\theta\in[\pi,2\pi]\), so one launch detects tilt with probability at least one half at dose \(2j\leq\pi/\theta+1\). Repeating a fixed number of times gives fixed confidence at dose \(O(1/\sqrt t)\). The one-photon switched dark flag with probability \(t/16\) costs \(\Theta(1/t)\) for the same criterion. Full count readout can improve the constants: at \(30^\circ\) with six photons per film, \(|k-3|\ne|l-3|\) succeeds with probability \(2333/3584=0.65095\), with mean dose six.

**A matching lower bound permits arbitrary photon number and quantum memory.** It also permits conventional coherent two-order switches. Denote by \(D_h\) the expected total film absorption under hypothesis \(h\). For any final decision with outcome distributions \(p_0,p_1\) and classical overlap \(B=\sum_y\sqrt{p_0(y)p_1(y)}\),

\[
                 1-B\ \leq\ \sin(\theta/2)\sqrt{D_0D_1}.
\]

To prove this, couple the hidden frames under the two hypotheses so that film \(A\) is identical. The signed transmitting unit vectors of film \(B\) differ by \(\theta\) on the Poincaré sphere. Write their rank-one Jones projectors as \(P_0,P_1\). A one-photon dilation puts \(P_h\psi\) in the surviving rail and \((I-P_h)\psi\) in a private loss rail. Its cross overlap is the contraction \(Q=P_0P_1+(I-P_0)(I-P_1)\). In Pauli coordinates \(Q=[I+(n_0\cdot\sigma)(n_1\cdot\sigma)]/2\), giving \(\|I-Q\|=\sin(\theta/2)\). Passive linear optics lifts this to \(Q^{\otimes m}\) on the symmetric \(m\)-photon subspace, with unchanged bypass modes. A telescoping sum bounds \(\|I-Q^{\otimes m}\|\leq m\sin(\theta/2)\).

For two arbitrary purified inputs, apply this bound in each incident-number sector and use Cauchy–Schwarz across sectors. The absolute change in the inner product at one opening of \(B\) is at most \(\sin(\theta/2)\sqrt{\mu_0\mu_1}\), where \(\mu_h\) is its mean incident number. Known operations preserve inner products after purification. Across fresh cells, sum the changes, retaining all hidden draws and measurement histories as orthogonal records, then apply Cauchy–Schwarz across openings and draws. The independent fair sign at \(B\) is unseen before its one gate, so its mean absorption under each hypothesis is exactly half its mean incident number, even for inputs entangled with memory. Measuring the final purifications gives \(1-B\leq2\sin(\theta/2)\sqrt{D_{0,B}D_{1,B}}\). A second coupling keeps \(B\) fixed and tilts \(A\), giving the same inequality for \(D_{h,A}\). Adding and applying Cauchy–Schwarz proves the displayed bound. A common bound on expected dose for a stopped experiment follows by truncation when it terminates almost surely.

For a routed switch, condition on the identical film and its frame in this proof. Its known unitary dilation, using the same private loss memory in both histories, can be applied conditionally before or after the single opening of the tilted film. These are hypothesis-independent operations surrounding one unknown gate. The proof thus covers finite circuits composed of these switches, coherent inter-pair memory, classical scheduling and repeat-until-decision on fresh pairs. It assumes the standard common optical realization of each named film, untouched vacuum loss inputs and a parameter-independent coherent bypass. An independently accessible polarization or emission monitor inside the film would be an additional observation channel.

For a zero-false-alarm test of power \(p\), the bound requires \(\max_hD_h\geq[1-\sqrt{1-p}]/\sin(\theta/2)\). Thus a chronological receiver already attains the optimal \(\Theta(1/\sqrt t)\) small-tilt dose at fixed confidence. The growing photon number and sensitivity to detector loss are physical costs.

## What survives real detection loss?

The spin-one flag needs number-resolving detectors and a known four-photon input. With independent 90% efficiency after each ideal film, its false-alarm probability rises to **0.16920**, and its flag probability at \(t=1/4\) is **0.27855**. Indeed, the hidden-sign null assigns probability \(1/6\) to the true transmission (2,2), so independent misses give positive background at every possible observed count pair. All exposures must enter the dose budget. A fourfold coincidence measured after the specimen cannot also herald the incident state. Matthews et al. measured spin-one angular count fringes from a downconversion source with multiplexed counting and reported lumped arm efficiencies of 23% and 12%. Their experiment demonstrates the state correlations and illustrates the gap between a postselected fringe and a dose-calibrated instrument. [Photon-counting metrology experiment](https://doi.org/10.1038/npjqi.2016.23)

A second, simpler chronological apparatus retains an exact zero background for independent detector *misses*. Prepare one polarization-singlet pair. Send its first photon through \(A\), then send any survivor and the delayed partner through \(B\) in distinguishable submodes of the same opening. Declare tilt only when two photons emerge from \(B\). If \(A\) transmitted, its photon and partner have exactly opposite polarizations along the axis of \(A\). If \(A\) absorbed the first photon, only the partner can reach \(B\). Hence two returning photons are impossible under alignment. Under tilt their ideal unconditional probability is \(t/8\). The true mean absorbed dose is \(1/2+3/4=5/4\). With per-photon detection efficiency \(e\), no dark counts and a known pair, this gives \(e^2t/10\) conclusive events per absorbed photon, exceeding the one-photon switch's \(et/12\) for \(e>5/6\). Additional film leakage, background counts and higher-order source emissions require separate characterization. [Reproduce the count distributions and dose calculations](check_multiphoton_filter_axes.py)
