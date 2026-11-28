# Detecting a tilted magnetic axis before the spin fully dephases

**A spin-1 switch can detect a field-axis change while each magnetic contact still transmits coherence.** Suppose each contact preserves 25% of the coherence between adjacent spin levels. At a tilt of \(36.87^\circ\) and a 5% false-alarm allowance, the switch detects **15.198%** of tilted pairs. Any ordinary strategy using each contact once detects at most **13.207%**. This gives a **15.08% relative gain** in detection probability. Very short contacts favor an explicit ordinary receiver. Both effects follow from the physical dephasing strength. [Complete-dephasing benchmark](spin-axes.md) · [Verified bounds](../supporting/finite-dephasing/verified.txt)

## The magnetic contact and its readout

A spin crossing region \(i\) accumulates a random phase \(\chi_i=\gamma\int B_i(t)\,dt\) about its local axis. Take the phases to be independent centered Gaussians with variances \(\sigma_i^2\). In the local magnetic basis, the contact multiplies \(\rho_{mm'}\) by \(r_i^{(m-m')^2}\), where \(r_i=e^{-\sigma_i^2/2}\). Adjacent coherences retain a fraction \(r_i\) and the outer coherence retains \(r_i^4\). For Gaussian phase diffusion with adjacent-coherence lifetime \(T_{2,i}\), this gives \(r_i=e^{-t_i/T_{2,i}}\). Other Gaussian field histories enter through the variance of the integrated field. Spin-coherence experiments provide a way to calibrate a dephasing spectrum independently. [Álvarez and Suter](https://arxiv.org/abs/1106.3463)

The axes share an unknown three-dimensional orientation. The two hypotheses are alignment and a specified relative tilt \(\theta\). Both strategies receive one full, directed passage through each region. The pulse areas are hidden, and each region supplies the same phase realization on both switch paths. The switch uses a maximally mixed spin and reads the order qubit. Set \(y=\sin^2\theta\), \(u_i=(1-r_i)/2\), and \(w_i=(3-4r_i+r_i^4)/8\). Its ideal dark-port probability and measured alarm probability are

\[
p_{\rm dark}=\frac83\left(yu_Au_B-y^2w_Aw_B\right),\qquad
P_{\rm sw}=\alpha+(1-2\alpha)p_{\rm dark}.
\]

Here \(1-2\alpha\) is the calibrated order visibility. For each pulse pair, the spin-\(1/2\) commutator has half-trace \(z=1-2y\sin^2(\chi_A/2)\sin^2(\chi_B/2)\). Its normalized spin-1 trace is \((4z^2-1)/3\). Averaging gives the formula because \(u_i\) and \(w_i\) are the second and fourth moments of \(\sin(\chi_i/2)\). The aligned false-alarm probability is exactly \(\alpha\) for any two strengths. [Independent Cartesian rotation check](../supporting/finite-dephasing/check_spin_signal.py)

## How much dephasing is enough?

The ordinary receiver can use ideal readout, arbitrary ancillas, adaptive controls, and either temporal order. It can reoptimize for the actual strengths and tilt. The bounds compare true-positive probabilities per pair at the same false-alarm allowance. They hold averaged over a uniformly random common orientation, and for a worst-case orientation when no frame information is given. The switch's probability is independent of that orientation.

| Contact strengths | Tilt | False-alarm allowance | Switch / best ordinary, at least |
|---|---:|---:|---:|
| Each \(r_i\) anywhere in \([0,0.4]\) | \(\cos\theta=4/5\) | 5% | 1.0840× |
| Each \(r_i\) anywhere in \([0,0.5]\) | \(\cos\theta=4/5\) | 5% | 1.0200× |
| Each \(r_i\) anywhere in \([0,0.75]\) | \(\cos\theta=4/5\) | 0% | 1.0676× |
| \(r_A=r_B=0.25\) | \(0.7\le\cos\theta\le0.9\) | 5% | 1.1171× |
| \(r_A=r_B=0.25\) | \(0.5\le\cos\theta\le0.95\) | 5% | 1.0650× |

The first three rows allow unequal contact durations or field variances. The second row requires only \(t_i\ge T_{2,i}\ln2\) in the diffusion model. The last row covers all tilts from approximately \(18.2^\circ\) to \(60^\circ\). At the individual point \(r_A=r_B=0.5\), \(\cos\theta=4/5\), and 5% false alarms, the switch detects 9.851% and the ordinary upper bound is 9.655%. [Exact certificates and checker](../supporting/finite-dephasing/finite_verify.py)

The ordinary bound includes dephasing in both hypotheses and both contacts. In the spin ranks \((0,1,2)\), a single channel's unnormalized Choi matrix on its three axis-aligned components is

\[
M(r)=\begin{pmatrix}
1+(4r+2r^4)/3 & 0 & \sqrt2(r^4-r)/3\\
0 & 1-r^4 & 0\\
\sqrt2(r^4-r)/3 & 0 & 1-4r/3+r^4/3
\end{pmatrix}.
\]

Rotating these components into the two physical directions and averaging over the common frame gives the ordinary tester's two hypothesis matrices. Their entries are polynomials of degree at most four in each coherence, and of degree at most four in \(\cos\theta\) at fixed strengths. Expressing these matrices and the switch signal in a Bernstein basis gives exact certificates throughout each row of the table. The checker verifies all 25 coefficients of each coherence rectangle or all five of each angular interval by rational matrix inequalities. [Tester and proof](../supporting/finite-dephasing/finite_dephasing.tex) · [Ordinary tester normalization](../supporting/symmetry/spin_certificate.tex)

## Where short contacts favor the ordinary receiver

An ordinary receiver can send half of a spin singlet through each contact, measure each returned pair's spin rank, and test the two rank-one states for antisymmetry. On aligned axes this outcome is impossible. Its tilted-pair probability is

\[
p_{\rm ord}=\frac{(1-r_A^4)(1-r_B^4)}{18}\sin^2\theta.
\]

It beats the ideal switch whenever \((1+r_A+r_A^2+r_A^3)(1+r_B+r_B^2+r_B^3)>12\), with \(r_A,r_B<1\) and nonzero \(\sin\theta\). This follows by dropping the negative term in \(p_{\rm dark}\). The same comparison holds after symmetric output-bit noise gives both strategies a common false-alarm rate below 50%. For equal strengths this condition is \(r>0.90479\), or roughly \(t<0.1000 T_2\) under phase diffusion. The precise crossover between the certified regions remains open.

The comparison assumes intact magnetic contacts and an unknown common orientation for the tested pair. A calibration record revealing the field axes or individual rotations, separately controllable segments of a contact, backward passages, and persistent spatial frames across repeated trials provide additional resources for ordinary sensing. A rate per second would also require measured routing loss, cycle time, and correlations of the field between the two possible arrival times. [Directional and timing assumptions](spin-axes.md)
