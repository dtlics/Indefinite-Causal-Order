# Tracking a frequency that changes while it is being measured

An oscillator's frequency can change during acquisition. Long averaging then introduces a bias, even with noiseless computation. In a model with one forward visit to each of two phase-recording cells, a switch keeps a smaller tracking error because it reads the phase increment on every surviving capture. When the frequency can change by $0.001D$ per coherence time $1/D$, a finite switched estimator guarantees **RMS error at most $0.23109D$ at the reporting time**. Every ordinary receiver with the same two ports has worst-case RMS **at least $0.34854D$**, even with arbitrary previous observation time. A receiver with direct optical access to both time bins can obtain the same per-photon statistic as the switch.

## What is drifting, and what is accessible?

Let the physical field obey $d\phi(s)=\omega(s)\,ds+\sqrt{2D}\,dW_s$. The underlying frequency history is an unknown deterministic function with $|\omega|\le\Omega$ and Lipschitz constant $L$. The goal is its value **now**, at time zero. There is one serial stream. During an interval $I=[s,s+t]$ each of two cells holds one endpoint phase; a fresh independent uniform phase offset is common to that pair. The unknown side mode is independently drawn from $d$ modes on each capture. The cells have the same single-photon forward ports as in the [phase-diffusion model](phase-diffusion.md). The resulting increment has coherence $e^{-Dt}\exp(i\int_I\omega)$. Its starting phase carries no information across captures. Observations are committed before the first route-sensitive interaction, acquisition intervals are disjoint, and both endpoints have occurred before reporting. Feedback, quantum memory and reading the captured pairs in an interleaved order are allowed. Parallel emitters, access to the raw field and observations after the reporting time are different resources.

## A finite estimator for an arbitrary bounded drift

Take recent contiguous intervals of duration $\delta$, with $\Omega\delta<\pi/2$. A switched photon measured in the sine quadrature gives $Y_j\in\{-1,0,1\}$, where zero marks an erasure. Independent survival $\eta$ and visibility $v$ give $\mathbb E Y_j=b\sin(\delta\bar\omega_j)$, $b=\eta v e^{-D\delta}$, and $\mathbb E Y_j^2=\eta$. Here $\bar\omega_j$ is the actual mean frequency over that interval. Index the newest interval by $j=0$ and set $w_j=2(N-j)/[N(N+1)]$. Form $\sum w_jY_j/b$, project onto $[-\sin(\Omega\delta),\sin(\Omega\delta)]$, then apply arcsine and divide by $\delta$. This estimator uses neither a phase lock nor a predicted frequency trajectory.

The weights sum to one, their squared sum is $S_2=2(2N+1)/[3N(N+1)]$, and the weighted age of the measurements is $A=\delta/2+(\delta+r)(N-1)/3$ if a dead time $r$ separates successive capture intervals. Take the last interval to end exactly at reporting time. The bias of the weighted sine before inversion is bounded by $\delta L A$ since sine is 1-Lipschitz. The independent variance is at most $\eta S_2/b^2$. Projection cannot increase squared error and inverse sine has slope at most $1/\cos(\Omega\delta)$ on the clipped range. Thus

$$
\sup_{\omega}\mathbb E(\hat\omega-\omega(0))^2
\le\frac{e^{2D\delta}S_2/(\eta v^2\delta^2)+L^2 A^2}{\cos^2(\Omega\delta)}.
$$

Choose $\Omega=D,\ L=0.001D^2,\ d=128,\ v=0.90,\ \eta=0.80$ and $\delta=1/(3D)$. With zero dead time, **1,134 captures in the last $378/D$** give the $0.23109D$ bound. Even with dead time $r=0.75/D$, **517 captures** suffice for $0.34207D$ RMS. Both figures count all attempted captures. The ordinary lower bound below grants zero dead time.

## Why unlimited earlier observations cannot cure the ordinary tracking error

Take histories $\omega_\theta(s)=\theta q(s)$, where $q(s)=(1+s/h)_+$ for $s\le0$, $\theta\in[-a,a]$, $h=a/L$, and $a\le\Omega$. They agree identically before $-h$. Their frequencies at the reporting time equal $\theta$. Even a receiver that knows this whole family and its onset must obtain the parameter from the final ramp. For a committed interval $I_i$ of duration $t_i$ set $u_i=\int_{I_i}q$. Its ordinary information cost under the horizontal dilation of the phase port is at most $4u_i^2/[d(e^{2Dt_i}-1)]$. This bound grants the mode and the second endpoint phase after the first contact; the costs add under adaptive control because the local dilation derivative is orthogonal to its undifferentiated isometry. By Cauchy–Schwarz and $e^{2Dt_i}-1\ge2Dt_i$,

$$
 F_{\rm ord}(\theta)\le\frac{2}{dD}\sum_i\int_{I_i} q^2\,ds
 \le \frac{2h}{3dD}.
$$

The integral bound holds along every allowed adaptive schedule. It also covers arbitrary time spent outside the ramp. The statistical angle between output states for $-a$ and $a$ is therefore at most $x=\sqrt{2a^3/(3dDL)}$. Any measurement has classical Bhattacharyya coefficient at least $\cos x$ while $x\le\pi/2$. To obtain an RMS lower bound for *every* estimator, put equal prior weight on the endpoints and let $m(y)$ be the posterior mean of their signs. The minimum Bayesian squared error is $a^2\mathbb E[1-m^2]$. Cauchy–Schwarz gives $\mathbb E[1-m^2]\ge(\mathbb E\sqrt{1-m^2})^2$, which is the squared Bhattacharyya coefficient. Consequently the worst-case RMS is at least $a\cos x$. Optimizing gives $x\tan x=2/3$ and

$$
R_{\rm ord}\ \ge\ 0.6916092(dDL)^{1/3}
$$

when $a=0.9331491(dDL)^{1/3}$ fits inside the band (rounded constants; the exact optimizer is $(3dDLx^2/2)^{1/3}$). In the example $a=0.47028D$. If the band binds, use $a=\Omega$ in the angle bound. A final reporting latency $\tau$ changes $a^3$ in $x^2$ to $(a-L\tau)_+^3$. If $L\tau\ge\Omega$, the two band edges can have identical observable histories and the minimax RMS is exactly $\Omega$, even for a perfect receiver. Bounds on time-varying waveforms have a long history in quantum estimation. Here the additional $d$ follows from the physical hidden-mode access, and the risk is causal and worst case. [Waveform estimation bounds](https://arxiv.org/abs/1409.7877)

## Unknown contrast and linewidth

A failed phase reset need not invalidate the whole experiment. Consider an explicit leakage model: independently on fraction $p$ of pairs the receiver obtains a perfect reference for the captured initial phase. The flag is revealed after the duration is committed, before querying the held cells. All other captures still have independent hidden offsets. For the disclosed captures grant the ordinary receiver even the entire unwrapped Brownian path on that interval; its information is at most $\int_I q^2/(2D)$. For concealed pairs use $2\int_I q^2/(dD)$. Conditional averaging over the flag therefore replaces $d$ in the ordinary lower bound by

$$
d_{\rm eff}=\big[(1-p)/d+p/4\big]^{-1}.
$$

In the 128-mode example, even when **7.5% of captures expose the reference**, the ordinary floor is $0.23352D$ and the switch still guarantees $0.23109D$. The sufficient condition from these bounds is $p<0.07843$. When the flag is available before committing time, selectively waiting only on disclosed samples can change the result. A small measured between-pulse interference visibility does not identify a unique leakage probability; the flagged model is a separately specified imperfection.

The tracking signal need not be calibrated in amplitude. Randomly choose a sine or cosine analysis phase on each photon. Encode the resulting sign as $\pm 2i$ or $\pm 2$, and an erasure as zero. Its complex mean is $b e^{i\delta\bar\omega_j}$, with second moment $4\eta$. Suppose only $0<b_{\min}\le b\le b_{\max}$ is known. Project the weighted complex observation onto $\operatorname{Re}z\ge b_{\min}\cos(\Omega\delta)$ and report its angle divided by $\delta$, clipped to the frequency band. The true instantaneous fringe lies in that half-plane, and the angle function there has gradient norm at most $1/[b_{\min}\cos(\Omega\delta)]$. The same bias and variance argument gives RMS bounded by

$$
\frac{\sqrt{4\eta S_2+(b_{\max}\delta L A)^2}}
     {b_{\min}\delta\cos(\Omega\delta)} .
$$

For scale $D_0$, let the unknown diffusion rate lie in $[0.85D_0,D_0]$ and unknown visibility in $[0.8,1]$, with $\Omega=D_0,\ L=0.001D_0^2,\ \eta=0.8$. At $d=512$, $\delta=1/(3D_0)$, and $N=1623$, the switch guarantees RMS at most **$0.43461D_0$** throughout those ranges. The ideal ordinary lower bound is **$0.55328D_0$** already at the allowed point $D=D_0$. The model uses a stable instrument over the reporting window. [Tracking calculations and independent checks](check_frequency_tracking.py)

## Smoother and rougher frequency records

The access effect also has a matching scaling law. Suppose instead $|\omega(s)-\omega(t)|\le L|s-t|^\alpha$ with $0<\alpha\le1$ and $\Omega$ of order $D$. At fixed efficiency, use $\delta$ of order $1/D$. Over a window of length $H=N\delta$ the switch has variance of order $D/H$ and bias at most order $L H^\alpha$. An ordinary receiver that guesses a uniformly chosen route obtains the same phase bit on a flagged $1/d$ fraction. Recording a miss as zero on its original timestamp gives variance of order $dD/H$ without replaying any old interval. Balance the two terms for each receiver.

For the matching ordinary lower bound take $q(s)=[1-(|s|/h)^\alpha]_+$ and $h=(a/L)^{1/\alpha}$. The integral of $q^2$ is $h\,2\alpha^2/[(\alpha+1)(2\alpha+1)]$. The same construction bounds even a switched receiver from below by granting the entire underlying classical, unwrapped Brownian path. Its information for this drift is at most $\int q^2/(2D)$, since a time increment has variance $2D\,dt$ and mean derivative $q\,dt$. Both rate bounds therefore match in the regime with many observations in a tracking window and the optimizing amplitudes inside the band:

$$
R_{\rm sw}=\Theta_\alpha\!\left[(D^\alpha L)^{1/(2\alpha+1)}\right],
\qquad
R_{\rm ord}=\Theta_\alpha\!\left[((dD)^\alpha L)^{1/(2\alpha+1)}\right].
$$

For Lipschitz drift the **RMS improvement grows as $d^{1/3}$** in that regime. At fixed bandwidth and drift, taking $d$ arbitrarily large eventually saturates the ordinary error at the bandwidth scale. The formula does not predict unbounded error.

## Optical interpretation

Gain-switched laser experiments have obtained 92.4% interference visibility between time bins from one pulse and 0.8% across separately randomized pulses. That is evidence for the separation between within-capture coherence and across-capture phase renewal. A slowly varying Doppler modulator could supply a known trajectory for a laboratory test. Real Doppler lidar also encounters changing speckle while the wind supplies a common frequency shift; spatial and temporal correlations depend on the transmitter and atmosphere. [Measured time-bin coherence](https://doi.org/10.1140/epjqt/s40507-025-00428-0) · [Doppler-lidar covariance](https://opg.optica.org/ao/abstract.cfm?uri=ao-33-27-6472)

If the same two optical time bins arrive as accessible light, an ordinary delay interferometer measures their relative phase. In the single-photon model its equatorial state has coherence $e^{-D\delta+i\int_I\omega}$, the same statistic as the switched control. It can run the complete tracking estimator above at the same count of detected photons. The positive result requires physical storage of the endpoints as forward interactions and removal of raw-field access. A lidar return or an accessible laser pulse does not by itself implement those conditions. [Single-emitter delay interferometry](https://doi.org/10.1038/s41467-022-35332-z) · [Passive router operations](../03-models/passive-router.md)
