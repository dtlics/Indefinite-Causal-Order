# Spatial echo sensing with variable spin gain and finite spectral bandwidth

The [spatial echo model](spatial-echo-sign.md) permits two useful robustness checks. With finite correlation support and a **60°** angle between the couplings, the moving spin reads the echo sign with **56.9496%** one-shot success. The exact optimum for classically addressed contacts is **54.8113%**, even when their gains and timing can change after the first readout. In a separate **strictly bandlimited** model with perpendicular couplings, 347 independent pairs give **95.0050%** success against an ordinary upper bound of **56.9433%**. Coherent clocks on two stationary probes remain strong alternatives in both models.

## Any two classically addressed contacts with selectable gain

Retain the finite-support construction. The coupling vectors \(\mathbf n,\mathbf m\) have known inner product \(x\), while their common orientation is Haar random on each packet. Let \(v\) be the area variance at unit gain. The two spin-½ contacts accept arbitrary real gains \(g_1,g_2\) multiplying the fixed capture envelope. The receiver may choose its second site, time and gain from its first classical record. Separate probes, ancillary quantum memory and simultaneous sampling are allowed. A gate whose envelope coherently spans multiple alternative echo delays is a different contact.

Only lags on the delayed peak carry sign information. There, the unscaled covariance is \(+c\) or \(-c\), with \(|c|\le v/2\). Define \(f=e^{-v(g_1^2+g_2^2)/2}\sinh(g_1g_2c)\), and the signed single-spin map \(D_j(\rho)=-i[\sigma_j,\rho]\). Expanding the rotations and Haar averaging gives the positive-minus-negative two-port map

\[
 \Delta_\ell=\frac{xf}{6}\sum_{j=1}^3D_j\otimes D_j .
\]

At prompt lags or for same-site contacts \(\Delta_\ell=0\). Each \(D_j\) is the difference between the normalized channels for a \(+\pi/2\) and a \(-\pi/2\) rotation about \(j\). This supplies a bound for adaptive timing. In any measurement leaf with first outcome \(y\), the signed probability is a signed sum of the twelve auxiliary channel-pair probabilities with common multiplier \(xf(y)/6\). The first instrument is independent of the later setting. Bound \(|f(y)|\) by its maximum, and sum over all leaves. Each auxiliary pair, inserted into the same adaptive measurement, has total probability one. This gives total variation at most \(|x|\max|f|\). The argument also applies to continuous outcome measures. Conditioning on a classical first-site choice or ignoring a contact cannot increase the bound.

With \(t=v|g_1g_2|\), the arithmetic–geometric mean inequality gives \(|f|\le e^{-t}\sinh(t/2)\le1/(3\sqrt3)\). Equality is attained at the center of the echo with \(g_1=g_2=\sqrt{\ln3/v}\), sending one half of a Bell state successively through both sites and measuring its return. Thus **the exact ordinary one-pair distance is \(|x|/(3\sqrt3)\)**. If both individual axes are given to the receiver, it can align the two rotations with an intermediate control. The same expansion for fixed directions then yields the exact upper bound \(1/(3\sqrt3)\), or \(e^{-v}\sinh(v/2)\) if both gains must be one.

## The route fringe at general coupling angle

In the four-draw chain \(b-a-d-c\) of the core model, write \(q=v/8,\ t_q=\tanh q\), and \(H=e^{-v/2}\cosh^3q\). Direct multiplication of the spin rotations gives the route-bit distance

\[
 D_{\rm route}=H\big|2t_q^2+x\,t_q(1+t_q^2)\big|.
\]

In the elementary Fourier average, sign-dependent cross terms containing two sines are proportional to the product of one \(-\tanh q\) for each edge connecting the two corresponding vertices. The two distance-two terms give \(2t_q^2\). The neighboring \(a,d\) pair and the distance-three \(b,c\) pair supply the terms in \(x\). Four-sine terms are unchanged under flipping the middle edge. At \(v=8\ln2\), the formula reduces to \(|90+102x|/1024\). At \(v=4\ln3\) and \(0\le x\le1\) it gives

\[
 D_{\rm route}=\frac{4+5x}{27\sqrt3},\qquad
 D_{\rm route}-D_{\rm ordinary}^{\rm best\ gain}
 =\frac{4(1-x)}{27\sqrt3}.
\]

Every acute noncollinear angle retains a strict one-pair improvement over the stated ordinary class. Orthogonality gives exact ordinary blindness. At aligned couplings, the optimized-gain ordinary receiver attains equality. With the actual axes exposed, an ordinary receiver also reaches the angle-independent optimum above for any noncollinear setting.

**Coherent fixed-site clocks can reproduce the one-shot contrast for every \(x\)** when the sign of the second coupling can be reversed. Put stationary spins in a singlet, prepare one early and one late contact in a superposition of both assignments, and reverse the pulse polarity at site \(B\). For each realization the clock fringe is
\(\cos[(a-c)/2]\cos[(d-b)/2]-x\sin[(a-c)/2]\sin[(d-b)/2]\).
Its mean is \(e^{-v/2}\{\cosh[(2-s)q]+x\sinh[(2-s)q]\}\), giving the same distance as the moving spin. This uses two local spins, one contact at each site and one at each clock time on both histories. For \(x=0\) neither a singlet nor a polarity reversal is needed. [Matched resource comparison](spatial-echo-sign.md)

## A source with a strict frequency band and small time-domain tails

Now take perpendicular uniformly rotated axes and let each independent source have covariance

\[
 K(t)=v\,\frac{\sin(\pi t/L)}{\pi t/L}\cos(\omega_0t),\qquad T=64L.
\]

This is the covariance of a real stationary Gaussian signal with two rectangular frequency bands. The areas at the designated times have \(K(T)=K(2T)=0\); their four-sample joint law is exactly the one in the core model. The long covariance tails can give classically timed receivers a small signal at other lags. The result below includes their choice of any such lag and any spin gain.

The formula may specify the *integrated* area process after finite gates. A raw field realizing it has spectrum \(S_K/|H_w|^2\) on the two bands if the capture response \(H_w\) is bounded away from zero there. For a normalized rectangular window of width \(0.02L\) and carrier \(\omega_0/(2\pi)=9/L\), the bands extend to \(9.5/L\), before the first response zero at \(50/L\). The required raw spectral power differs from the desired band level by a factor below 1.14. An exactly rectangular spectrum is a mathematical source model with an infinitely long impulse response.

Set \(k(t)=K(t)/v,\ \rho_s=[k(t)+s k(t-T)]/2\). Up to reversing the lag when \(B\) is called first,

\[
 \epsilon=\sup_t\big||\rho_+(t)|-|\rho_-(t)|\big|
 =\sup_t\min(|k(t)|,|k(t-T)|)\le\frac{2L}{\pi T},
 \qquad |\rho_s|\le R=\frac{1+\epsilon_{\max}}2,
\]

where \(\epsilon_{\max}=2L/(\pi T)\). At least one argument of \(k\) is at least \(T/2\) from zero. For an upper bound, grant the first unit-variance area \(a\) and its oriented axis. The unobserved perpendicular axis is symmetric, so the second gate of a different-site contact can be generated from a scalar with distribution \(N(ra,1-r^2)\) at \(r=|\rho_s|\) and an independent uniform perpendicular direction. Giving this scalar to the tester can only increase its ability to decide. Same-site queries can be simulated from their common sign-independent conditional law.

Interpolate \(r\) linearly between the two endpoint values for each selected lag. Conditional on \(a\), the scalar's Fisher information along this mathematical interpolation is

\[
 (\dot r)^2\left[\frac{a^2}{1-r^2}+\frac{2r^2}{(1-r^2)^2}\right].
\]

This bound is pointwise in the adaptive lag choice. Fresh packets have \(\mathbb E a^2=1\). In the complete simulation history only the conditional second scalar draws depend on the interpolation parameter. Instruments and later quantum processing use the same kernels given that history. The conditional scores of successive fresh packets have zero conditional mean, so their Fisher informations add. For \(N\) independently prepared sources the total is at most \(N\epsilon_{\max}^2(1+R^2)/(1-R^2)^2\). This remains a bound with a quantum memory, since all the physical gates in the simulation are determined by its classical history. The angle between the two square-root probability distributions is at most half the integrated Fisher speed. It gives

\[
 P_{\rm ordinary}\le\frac{1+\sin\!\left(\min\{\pi/2,\sqrt N\,
 \epsilon_{\max}\sqrt{1+R^2}/[2(1-R^2)]\}\right)}2 .
\]

For \(v=8\ln2\), the specified routed receiver succeeds with **54.3945%** at \(N=1\), versus at most **50.3739%** by the bound. At \(N=347\) these become **95.0050%** and **56.9433%**. The real-frequency bandwidth comes with the long separation \(T=64L\); independent waveform realizations are assumed. A continuously running, strictly bandlimited source generally keeps correlations across any finite guard. Coherent temporal addressing at the fixed sites still accesses the four nominal samples and attains the comparison in the [core note](spatial-echo-sign.md).

The checker averages explicit spin rotations for seven angles and five strengths, verifies the stationary singlet comparator, and checks the ordinary gain bound, sinc envelope and finite-shot numbers. [Standard-library checker](check_echo_band_and_axes.py)
