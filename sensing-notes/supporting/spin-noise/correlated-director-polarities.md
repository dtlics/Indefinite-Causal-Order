# How much correlation between local magnetic polarities can the detector tolerate?

In the broadband spin experiment the two local fields need only be *approximately* independent. Allow their polarities to agree with any probability between **44% and 56%**, unknown to the receiver and common to both hypotheses. At the same permitted false-alarm probability of **0.189%**, the switch has worst-case detection probability **at least 6.1498%** across the 32:1 frequency band. Every definite-order two-contact receiver has worst-case power **at most 5.8702%**. The switch includes 90% transmission and 99% readout visibility. The ordinary receiver may program nonnegative forward pulse strengths coherently. A single unknown spatial orientation is sufficient for this comparison. [Signal, frequency band and receiver definition](../../01-waveforms/precessing-noise-director.md)

Write \(\epsilon_i=\pm1\) for two equally likely local polarities and \(\rho=\mathbb E[\epsilon_1\epsilon_2]\). Their joint law is the independent law with weight \(1-r\), and a perfectly correlated or anticorrelated law with weight \(r=|\rho|\). Both marginals are unbiased. The model keeps the signs independent of the drive frequency, orientation, site placement and realized sampling time, with the same \(\rho\) throughout the compared experiments.

## The switched record

Let \(q=3/4,\ s=\sin^2\beta=1/16,\ c=\mathbf n_1\cdot\mathbf n_2,\ t=1-c^2\). With a Bell probe and the changed-Bell/minus-route event, the minus-order amplitude is proportional to \(\epsilon_1\epsilon_2(\mathbf n_1\times\mathbf n_2)\cdot\boldsymbol\sigma\). Its probability \(q^2t\) is independent of the local sign correlation. In the plus arm the changed-Bell probability is \(2q(1-q)(1+\rho c)\). Thus at visibility \(V\) and survival \(\eta\) the alarm probability is
\[
 p_{\rm sw}=\alpha_0(1+\rho c)+C_{\rm sw}t,\quad
 \alpha_0=\eta(1-V)q(1-q),\quad C_{\rm sw}=\eta(1+V)q^2/2.
\]
Under the quiet hypothesis \(c=1\). For a known upper bound \(r\le r_0\), allow both receivers false alarms up to \(\alpha=\alpha_0(1+r_0)\). Under precession, the random-lag design gives \(\mathbb E t\ge A=2s-3s^2/2\) at every frequency in the band. Hence the switched worst-case power is at least \(\alpha_0(1-r_0)+C_{\rm sw}A\).

## Bounding the ordinary receiver for the same unknown frequency

Average over a uniform spatial rotation and give harmonic \(j\omega_0,\ j=1,\ldots,K=32\), prior weight \(2(K+1-j)/[K(K+1)]\). This single prior supplies a bound for both sign components. It is supported inside the experimental frequency band. Write \(G=A(1+1/K)\), \(L^2=q/[16(1-q)]\), and \(M=7/12\). If the independent-sign component has null probability \(z_0\), its prior-average power is at most
\[
 z_0+G(q\sqrt M+L\sqrt{z_0})^2.
\]
This follows by the positive-weight tester bound at each lag and the nonnegative Fejér kernel at the fundamental and second harmonic. It applies to the coherent positive-gain receiver. [Ordinary tester and prior proof](../../01-waveforms/precessing-noise-director.md)

For the perfectly sign-linked component, let its null probability be \(z_1\). Couple a quiet sample and a precessing sample to have the same first axis and signs, and let only the second axis move. The first axis is uniformly oriented independently of frequency. Even after an intermediate measurement, the distribution of the chosen lag before the second contact is independent of frequency in this coupling. For a given lag, the second pulse differs in operator norm squared by at most \(2q(1-c)=2qs[1-\cos(\omega\Delta)]\). The bound holds block by block for a coherent forward gain register and also for opposite polarities. The frequency prior gives \(\mathbb E\cos(\omega\Delta)\ge-1/K\) at every lag. After purifying the first measurement, the squared norm of the output difference averaged over the prior and schedules is at most \(B=2qs(1+1/K)\). Applying the triangle inequality to the amplitude of a final alarm proves that the prior-average alternative power is at most \((\sqrt{z_1}+\sqrt B)^2\).

One may even tell the ordinary receiver which sign component was sampled before it designs its circuit. Use \((1-r)z_0+rz_1\le\alpha\) for the combined null constraint. Summing the two bounds and applying Cauchy–Schwarz to their square-root terms gives an upper bound for the worst-case detection probability:
\[
 \alpha(1+GL^2)+(1-r)Gq^2 M+rB
 +2\sqrt{\alpha\big[(1-r)G^2q^2ML^2+rB\big]} .
\]
Both the linear and square-root terms increase with \(r\) in this example. The bound therefore remains valid throughout \(0\le r\le r_0\) when evaluated at \(r_0\). At \(r_0=0.12\) it gives the comparison above; at \(r_0=0.14\) the bounds still separate. The certified range is sufficient. This argument does not determine the optimal sensing protocol at larger polarity correlation.

## Finite interaction and partial polarity correlation together

Allow \(r_0=0.05\) and rectangular pulse width \(\omega_{\max}w\le0.10\), or about 1.59% of the shortest period. Even discarding all alarm probability from the perfectly sign-linked component gives switch power at least \(0.95\times0.061052>0.057999\). On the ordinary side, each finite pulse is within \(a\sin\beta\,\omega_{\max}w/4\) of its midpoint pulse for maximum half angle \(a=\pi/3\). Apply the two-pulse perturbation to the square root of the prior-averaged alarm probability. The quiet sample is unchanged. This gives ordinary power **below 5.745%** at false-alarm probability at most **0.17719%**. The inequalities use the same half-period lag distribution and permit quantum memory, timing feedback and coherent positive gains. The assumption that both orders encounter the same stored local realization remains important. [Time-ordered pulse analysis](../../01-waveforms/finite-director-pulses.md) · [Rational bounds and polarity enumeration](check_correlated_director_polarities.py)
