# Measuring a rotational noise linewidth with identical spin couplers

Two identical dephasing contacts can measure how long a fluctuating **direction of magnetic noise** persists. In the model below, a spin switch gives **40.05% more Fisher information per unit waiting time at one finite delay** than an ordinary receiver optimized over *every* delay. With 99.5% order-readout visibility the advantage is **14.24%**. The switch estimates the kick probability from its own data; the ordinary upper bound supplies that probability to the receiver. The comparison allows ancillary spins, coherent bypass of each captured contact and a quantum memory carried between independent packets.

This measures a rotational linewidth without a sinusoidal input. Dipole–dipole NMR relaxation and light scattering depend on second-rank orientational correlations. Correlation times and the distinction between rotational diffusion and jumps are established experimental quantities; the additional resource required here is coherent access to two captured orientations in exchangeable order. [Bloembergen, Purcell and Pound, relaxation and local Brownian motion](https://doi.org/10.1103/PhysRev.73.679) · [Rank-dependent orientational correlation functions](https://pmc.ncbi.nlm.nih.gov/articles/PMC3272066/) · [Single-molecule diffusion and jump measurements](https://doi.org/10.1103/PhysRevLett.80.2093)

## One fluctuating director, two captured orientations

Let \(\mathbf n(t)\) be an isotropically diffusing unit vector in equilibrium, with rotational diffusion coefficient \(D\). The contact is invariant under \(\mathbf n\mapsto-\mathbf n\), so the sensed quantity is a director. Write \(C_\ell(\tau)=\mathbb E P_\ell(\mathbf n(0)\cdot\mathbf n(\tau))\) for the Legendre correlations. The spherical diffusion generator \(D\Delta_{S^2}\) gives \(C_\ell(\tau)=e^{-\ell(\ell+1)D\tau}\). Thus the sensed quadrupole has correlation \(C_2=e^{-\Gamma\tau}\) and a Lorentzian spectrum of angular-frequency half-width \(\Gamma=6D\).

Capture the orientations at times \(0,\tau\). Each of the two labeled spin contacts implements the same response
\[
 {\cal A}_{n}(\rho)=(1-q)\rho+q(\mathbf n\cdot\boldsymbol\sigma)\rho(\mathbf n\cdot\boldsymbol\sigma).
\]
One realization applies \(U_\epsilon=\sqrt{1-q}\,I-i\epsilon\sqrt q\,\mathbf n\cdot\boldsymbol\sigma\), with an independently fair sign at each captured contact. Both order histories see that contact's same draw. A public coherent bypass has identity amplitude on the bypass path in this realization. The absolute common spin frame is private. Every packet starts a new independent stationary trajectory, and subsequent processing cannot resample either contact. The equal single-contact channels have temporal correlations within a packet.

Two literally interchangeable couplers driven by the **same live field** at the two encounter times are different equipment. Both switch paths then apply the chronological product \(U_{\rm late}U_{\rm early}\) on every realization, even when successive field directions fail to commute. The full switched readout can be obtained in chronological order. A sample-and-hold interface or two separately preserved field records are physical requirements for the positive example.

## Reading the linewidth and paying for the delay

Let \(z=C_2(\tau)\) and \(t=\mathbb E[1-(\mathbf n_0\cdot\mathbf n_\tau)^2]=2(1-z)/3\). Isotropy splits the pair of traceless Pauli vectors into angular momenta \(0,1,2\). Their weights depend only on \(t\), exactly as in the existing two-contact noise-anisotropy experiment. This statement holds for the full pair process. A Bell target/reference and a balanced order measurement give three probabilities
\[
 p_{\rm return}=(1-q)^2+q^2(1-t),\quad
 p_{\rm plus,changed}=2q(1-q),\quad
 p_{\rm minus}=q^2t .
\]
The middle count calibrates \(q\) on the branch \(q<1/2\). At ideal visibility, the efficient information about \(t\) after fitting \(q\) is \(q^2/[t+t^2q(2-3q)/(1-2q)^2]\). Multiply by \((2\tau z/3)^2\) for linewidth information, then divide by elapsed time. [Three-outcome readout and strength estimation](noise-anisotropy.md)

Take \(q=1/4,\ z=0.9\), so \(\Gamma\tau=\log(10/9)\). The ideal minus port occurs on one attempt in 240. If the order readout flips labels independently with probability \((1-V)/2\), it mixes only the two changed-Bell bins. The following are dimensionless rates, equal to \(\Gamma\) times linewidth Fisher information per unit time.

| Receiver | Information rate | Ratio to best ordinary rate |
|---|---:|---:|
| Best ordinary receiver, zero setup time, all lags | \(0.0234375\) | 1 |
| Switch at the stated lag, ideal | \(0.03282385\) | \(1.40048\) |
| Switch at the same lag, \(V=0.995\) | \(0.02677473\) | \(1.14239\) |
| Same noisy switch, with an additional \(0.01/\Gamma\) per packet | \(0.0244538\) | \(1.04336\) |

At \(V=0.995\), a local 10% relative standard error in \(\Gamma\) corresponds to approximately 35,449 packets, about 148 genuine minus outcomes, and \(3,735/\Gamma\) total waiting time. The optimal ordinary rate requires at least \(4,267/\Gamma\) for the same local precision. These are local-information calculations near the stated operating point.

The ordinary receiver may choose each lag using earlier data. The switch pays for every capture and reset in the stated extra time in the last row; the ordinary upper bound still gives those operations for free. For the noisy row the break-even additional time is about \(0.0150/\Gamma\). The finite delay is chosen at a nominal linewidth for local estimation. A single freely evolving sample requires enough time between packets to supply independent frames. Capture bandwidth, rethermalization, additional spatial channels and tunable rotation strength require explicit accounting. In particular at \(q=1\) an ordinary Bell return measures \((\mathbf n_0\cdot\mathbf n_\tau)^2\) at unit contrast: its complementary outcome has probability \(t\) and its short-delay rate tends to \(2/(3\Gamma)\). If full half-turns are freely available, this ordinary modification exceeds the rates in the table. The all-delay comparison fixes the two contacts at the specified, equal effective strength \(q\).

## Exact ordinary limit over every lag

For \(0<q<1\) let \(F_t\) be the one-pair ordinary information with the true \(q\) supplied. The following intermediate bound holds for \(q\le17/21\) and for either chronological order:
\[
 F_t\le q^2\left[\frac{9}{16t}+\frac1{1-t}
                       +\frac{q}{16(1-q)}\right].
\]
The bound also adds over consecutive independent pairs with retained quantum memory. For the measured switch, the \(V=1\) limiting linewidth rate as \(\tau\downarrow0\) is \(2q^2/(3\Gamma)\) on the regular weak branch, while the **optimal ordinary rate is exactly \(3q^2/(8\Gamma)\)**. The limiting ratio is \(16/9\). A nonzero setup time or order-readout error matters in extrapolating to short lags; the table uses a positive lag throughout.

To optimize the ordinary bound, put \(x=\Gamma\tau,\ z=e^{-x},\ d=q/[16(1-q)]\). Its rate multiplied by \(\Gamma/q^2\) is at most
\[
 \frac49 xz^2\left[\frac{27}{32(1-z)}+\frac3{1+2z}+d\right].
\]
Using \(x\le\sinh x=(1-z^2)/(2z)\), it suffices to show \(z(1+z)[3/(1+2z)+d]\le27(2+z)/32\). The left side is at most \(1+z+2d\), and \(d\le17/64\) gives the result on \(0\le z\le1\). A physical ordinary two-turn test has conclusive probability \(9q^2t/16\) for every \(t\). The Fisher information of this Bernoulli outcome reaches the stated ceiling as \(\tau\downarrow0\), proving attainability. A uniform rate ceiling also bounds a classically chosen mixture of lags by its expected total elapsed waiting time.

For completeness, the finite-slot certificate uses unnormalized Choi vectors in the virtual-spin basis. Write \(P_j\) for the angular-momentum-\(j\) subspaces of the two active triplets, \(k=2q^2/3\), and \(J\) for the pair process. On \(P_0,P_1,P_2\) its eigenvalues are \(2k(1-t),kt,k(4-t)/5\). The other eigenvalues are independent of \(t\). On the three virtual spins preceding the last output, take \(T_3\) equal to \(3/16\) on spin \(3/2\), \(3/8\) on spin \(1/2\) inside the first triplet, and \(1/4\) on the first singlet. Then \(T=T_3\otimes I\) normalizes an ordinary tester and \(P_1T^{-1}P_1=(32/9)P_1\). Thus \(E=(9/32)P_1\preceq T\) is the conclusive effect above.

Set \(R=(9/32)T^{-1}P_1,\ U=R-P_1,\ Q=[J'+k(U-U^\dagger)]/2\). The certificate checks \(Q+Q^\dagger=J'\), \({\rm Tr}_{B_o}Q=0\), and evaluates \(4QJ^+Q^\dagger\) on the Choi support, where \(J^+\) is the pseudoinverse. Tracing the causal slots successively bounds its score by the displayed \(F_t\). The vanishing last-output trace cancels cross terms from different pair derivatives after contraction, allowing arbitrary quantum memory between consecutive pairs. For the stated coherent bypass, lift the second scalar Bell vector in \(U\) to \((|{\rm vac},{\rm vac}\rangle+\sqrt{1-q}\,|I\rangle\!\rangle)/\sqrt{2(1-q)}\). The additional vacuum-input term in \({\rm Tr}_{B_o}RR^\dagger\) has coefficient \(1/[16(1-q)]\le9/16\); the other score terms are unchanged. The same gauge therefore gives the bound with coherent bypass. The verifier checks both the spin-only and lifted matrices. [Exact verifier](check_rotational_linewidth.py) · [Related angular comparison and matrix routines](../03-models/elliptical-filter-axes.md)

## Which motion produced this linewidth?

Compare the diffusion with a stationary director that holds its value until a Poisson clock of rate \(\Gamma\) rings, then redraws a uniform independent direction. This jump model gives \(C_\ell=e^{-\Gamma\tau}\) for every positive \(\ell\). Its second-rank linewidth equals that of diffusion at **every lag**.

Every use of the sign-randomized contact has only rank-zero and rank-two orientational dependence, including its phase-stable bypass. A component of a joint Choi process is the expectation of a product of functions with those ranks at the successive capture times. Between two times an isotropic Markov transition multiplies each spherical-harmonic component by its own \(C_\ell\). The end functions couple to the uniform distribution, so for three contacts the two intervening propagators encounter only rank zero or two from their respective ends. Equivalently, condition on the middle director and average the first and last functions separately using the reversible transition. **Every process with one, two or three contacts is therefore exactly the same in both models**, for arbitrary specified lags. Changing lags, coherent order or collective measurements across independent such packets preserves equality. A probe directly sensitive to the *oriented* vector can already use \(C_1\), which decays at \(2D\) in diffusion and \(6D\) in the matched renewal model. The three-contact limit concerns the specified director-sensitive transducer. More generally a gap after the \(j\)-th of \(m\) contacts can depend on ranks only up to \(2\min(j,m-j)\), by successive multiplication of rank-two functions from both ends.

Four contacts suffice to distinguish the mechanisms in ordinary order. Prepare the triplet of two sensing qubits maximally entangled with a three-level reference. Apply the first captured director once to each qubit, then the second director once to each. This requires two simultaneous probes per capture or two allowed reads of the same held orientation. At \(q=1\), both qubits see \(C=(\mathbf m\cdot\sigma)(\mathbf n\cdot\sigma)\). On the triplet \(C\otimes C\) is a real spin-one rotation in the Cartesian basis. Project its Bell output onto antisymmetric \(3\times3\) matrices. Its probability at \(c=\mathbf n\cdot\mathbf m\) is \(8c^2(1-c^2)/3\), the squared antisymmetric rotation component divided by three.

On averaging, \(\mathbb E c^2=(1+2C_2)/3\) and \(\mathbb E c^4=(7+20C_2+8C_4)/35\). Choose the lag with \(C_2=(5/6)^3\). Diffusion has \(C_4=(5/6)^{10}\), whereas complete renewal has \(C_4=(5/6)^3\). The antisymmetric outcome occurs with probability **0.40408643** for diffusion and **0.14979424** for renewal. In 21 independent four-contact packets report diffusion when at least six outcomes are antisymmetric. The false-diffusion probability is **8.230%** and the missed-diffusion probability **8.950%**. At fixed \(q<1\) the same outcome's probability difference shrinks by \(q^4\), reflecting the four contacts needed to reveal the higher rotational rank. The finite 21-packet example uses full-strength half-turns and 84 contacts. [Finite-probability and binomial checks](check_rotational_linewidth.py)

## A scalar fluctuator gives an ordinary echo

With the same known or hidden axis in both contacts, rotations commute on every realization and the full switch reduces to the ordinary product. An ordinary receiver can also measure the **difference** of the phases without knowing this common axis. Send the two halves of a singlet separately through the two contacts and test whether the singlet returns. For an unbiased stationary telegraph with signs \(s_j=\pm1\), let \(\Pr[s_1\ne s_2]=(1-e^{-\lambda\tau})/2\) and use spin rotation angle \(s_j\pi/2\) at each opening. Equal signs preserve the singlet; opposite signs take it into the triplet with certainty. Its information \(\tau^2/(e^{2\lambda\tau}-1)\) equals that from directly observing the two classical signs, an upper bound for every receiver in the captured-record model. For a known-variance Gaussian field with variance \(v\) and positive area covariance \(c\), the singlet's contrast is \(e^{-v+c}\), while a product rotation has contrast \(e^{-v-c}\). Measuring the singlet difference gives at least as much linewidth information when the parameter enters only through \(c\). [Bell-state noise comparison in silicon spin qubits](https://doi.org/10.1103/PhysRevB.101.235133) · [Measured cross-spectra with two superconducting qubits](https://doi.org/10.1103/PRXQuantum.1.010305)




