# Broadband detection with pulses of finite duration

Consider a spin probe that must decide whether a fluctuating interaction points along a fixed line or along a line precessing at an unknown frequency. Give the receiver two complete interactions, each lasting \(w\). The drive frequency can be anywhere in a continuous \(32{:}1\) band. With \(w\) as long as **6.36% of the fastest period**, a two-order switch detects precession with probability **at least 6.1052%** per pair at **0.16875% false alarms**. Every ideal definite-order receiver of the same two fixed-amplitude pulses has worst-case power **at most 5.8861%** at that false-alarm level. These are bounds for continuously changing spin dynamics during each entire pulse. The switch calculation includes 90% survival and 99% readout visibility. [Instantaneous-sample model, detection theorem and physical assumptions](precessing-noise-director.md)

The signal is the precession of a *noise axis*. The two local fields have independent, equally likely polarities. The local polarity and the full pulse segment at each named contact must be shared across its two possible route histories. A spatial version uses a static conical texture, with position replacing time, wave number replacing angular frequency and interaction length replacing \(w\). Conical antiferromagnetic order has been observed with neutron diffraction. Access to coherent spin contacts with independent local polarities is a separate experimental requirement. Direct diffraction constitutes an ordinary readout of a repeatable bulk texture. [Neutron measurements of conical order](https://www.nature.com/articles/s41535-024-00665-z)

## Exact response during a rectangular pulse

Put \(a=\pi/3\), \(\sin\beta=1/4\), and \(k=\omega w\). Across the pulse the axis makes an angle \(\beta\) with its unknown rotation axis. The spin Hamiltonian in units of \(\hbar\) is \(\epsilon(a/w)\,\mathbf n(t)\cdot\boldsymbol{\sigma}\), with \(\epsilon=\pm1\). Choose coordinates at the center of the pulse. In the frame co-rotating about \(z\), the exact propagator is
\[
 U_\epsilon=e^{-ik\sigma_z/4}
  e^{-i(u\sigma_x+v\sigma_z)}
 e^{-ik\sigma_z/4},\qquad
 u=\epsilon a\sin\beta,\quad v=\epsilon a\cos\beta-k/2 .
\]
For \(r=\sqrt{u^2+v^2},\ c=\cos r,\ t=\operatorname{sinc}r\), write \(U_\epsilon=A_\epsilon I-i(x_\epsilon\sigma_x+z_\epsilon\sigma_z)\). Then
\[
 A_\epsilon=c\cos(k/2)-vt\sin(k/2),\quad
 x_\epsilon=ut,\quad z_\epsilon=c\sin(k/2)+vt\cos(k/2).
\]
A shift of the pulse center rotates its transverse component by the corresponding drive phase. The rotating-frame calculation retains the order of interactions within each pulse.

The detection event requires a changed Bell target and the minus route outcome. Define \(\mathbf b_i\) from the vector part of each propagator in the common frame. Its ideal minus-route probability is \(|\mathbf b_1\times\mathbf b_2|^2\). A readout flip also admits the plus-route probability \(|A_2\mathbf b_1+A_1\mathbf b_2|^2\) for the changed Bell target. The respective weights, including flagged transmission, are \(0.8955\) and \(0.0045\).

Write \(X=\mathbb E x_\epsilon^2,\ Z=\mathbb E z_\epsilon^2,\ B=\mathbb E x_\epsilon z_\epsilon\). At drive-phase lag \(\psi\) the ideal minus probability averaged over the independent polarities is
\[
2XZ+X^2/2-2B^2\cos\psi-(X^2/2)\cos(2\psi).
\]
Draw the nominal lag \(\Delta\) with density \((\omega_0/2)\sin(\omega_0\Delta)\) on \([0,\pi/\omega_0]\), where \(\omega_0\) is the lowest candidate frequency. Its cosine transform is nonpositive above \(\omega_0\). The averaged minus probability is consequently at least \(2XZ+X^2/2\). The averaged plus contribution is at least \(2\mathbb E[A_\epsilon^2](X+Z)-2(\mathbb E[A_\epsilon x_\epsilon])^2\), by bounding its single cosine below by \(-1\).

This bound also permits **independent identically distributed errors in the two capture times**, independent of the lag, waveform, polarities and readout. If their characteristic function is \(\varphi\), the cosine at the fundamental is multiplied by \(|\varphi(\omega)|^2\); the double-frequency term gets \(|\varphi(2\omega)|^2\). Their signs therefore still give the same lower bound. This statement assumes a stable precession throughout the possible capture times and the same realized timing offsets across both route histories. It concerns detection of the presence of precession. Timing error can affect phase or frequency estimation and wall-clock cost. Unknown unequal timing offsets at the two sites can change the signs of the cosine coefficients.

## Comparison with all ordinary controls between the pulses

For a quiet sample, a rectangular pulse gives exactly the same rotation as a point pulse of the same area, keeping the false-alarm probability unchanged. At the active sample define \(d=\sup_{\epsilon,\,k}\|U_\epsilon(k)-U_\epsilon(0)\|_{\rm op}\). This norm equals the Euclidean distance of the two real unit quaternions \((A_\epsilon,x_\epsilon,0,z_\epsilon)\). Replacing two gates in a purification changes its vector by at most \(2d\), including any auxiliary memory, feedback between contacts and a coherent vacuum bypass. For a specified alarm effect, the square root of the alarm probability can increase by at most \(2d\). The same bound holds after purifying the shared random variables. Independent timing errors can be simulated by an ordinary receiver choosing random capture times, since its ideal timing bound already grants arbitrary classical lag choices.

For every ideal ordinary fixed-area receiver there is a frequency and an allowed orientation for which its instantaneous power at this false-alarm level is at most \(0.043061\). This follows from the 32-harmonic prior contained in the continuous band. Thus finite-pulse power at that parameter is at most \((\sqrt{0.043061}+2d)^2\). The checker uses the slightly tighter instantaneous bound directly. Throughout \(0\le k\le0.40\) it certifies \(d<0.01755\), \(X>0.0464,\ Z>0.7028,\ \mathbb E A_\epsilon^2>0.2498,\ |\mathbb E A_\epsilon x_\epsilon|<0.0081\). This gives the stated separation. The quiet-sample probability is exactly \(27/16000\). [Numerical certificate and smoothness bounds](check_finite_director_pulses.py)

Even if the ordinary receiver can **classically choose each pulse's strength** from zero to the stated maximum (including after the first readout), the instantaneous ordinary bound continues to hold by the unequal-strength tester argument. For the finite pulse, integrating the norm of the difference from the midpoint Hamiltonian gives \(d\le a\sin\beta\,k/4\) uniformly over these strengths. At \(k\le0.25\), or **3.97% of the shortest period**, this gives ordinary power **below 5.7714%** against the same routed lower bound of 6.1052%. The sample port supplies forward rectangular pulses. Internal noncommuting control or phase-sensitive access to the full magnetic waveform would provide a different measurement resource. [Ordinary receiver and pulse strengths](precessing-noise-director.md)

If a quantum register can place the ordinary probe in a **coherent superposition of forward pulse strengths**, the larger instantaneous ordinary bound is 0.044545. The pulse unitary is block diagonal in the strength register, so its distance from the corresponding controlled midpoint pulse obeys the same uniform bound. For \(k\le0.25\) the resulting ordinary power is **below 5.9431%**, still below the verified 6.1052%. The gain register controls a nonnegative constant for the duration of each pulse. Controls that reverse the coupling coherently would expose additional information.

Finite pulse duration and polarity correlation can also occur together. For polarities agreeing in 47.5%–52.5% of pairs and pulses lasting at most 1.59% of the shortest period, the routed detection probability stays above 5.7999%. The ordinary ceiling is 5.745% at a common false-alarm ceiling of 0.17719%. [Combined pulse and polarity bounds](../supporting/spin-noise/correlated-director-polarities.md)

The checker bounds trigonometric functions with outward-rounded integer arithmetic and extends its frequency grid to the continuum. Differentiating the original time-ordered pulse bounds the quaternion derivative by \(a\sin\beta/4<0.066\) with respect to \(k\), since \(\int_{-1/2}^{1/2}|y|dy=1/4\). This supplies the interpolation error for both the propagator and its moments. Direct multiplication of 2,400 short lab-frame spin rotations independently checks the sign conventions and the time-ordered propagator.
