# Spatial angular noise in an addressed spin experiment

A single-position fringe measures the variance of the relative angle at that position. A coherent spatial query also depends on how relative angles fluctuate *between* positions. For a smooth Gaussian director field, a row of addresses transverse to the contact separation can have three times less differential phase variance than a parallel row, while the local fringe is identical. If each director can be imaged, ordinary measurements at a few chosen pixels can also solve an addressed inference problem in one exposure.

## Two phase conventions

Consider two equatorial spin-\(j\) half-turns. On a highest-weight input they return the spin to its initial state. Let \(\epsilon_p\) denote the fluctuation of the relative director angle at address \(p\), frozen during the pair, and put \(k=4j\). Up to a known common phase, the two orders acquire phases with opposite slopes \(s_0=-k/2,\ s_1=k/2\). We call this the *centered* convention. A gate whose inactive branch bypasses the fluctuation has \(s_0=0,\ s_1=k\), the *controlled* convention. The two conventions have identical order visibility at every individual address. Converting between them across a superposition of addresses requires correcting the fluctuating address phase \(e^{\pm ik\epsilon_p/2}\). The spin construction and its conventional reference requirement are derived in the [coherent-angle decision note](../supporting/response/coherent-angle-decision.md).

The following errors are relative to the **actual, calibrated zero-jitter gate**. Even in that limit, an unknown director offset \(2\pi l_p/k\) contributes \((-1)^{l_p}\) to both centered order branches. The local fringe hides that address phase. An application requiring a prescribed Boolean gate must resolve any such parity or establish a common parity across the aperture.

## Exact error from the measured covariance

Let the vector of angular errors be a centered Gaussian with covariance \(K_{pq}\). One use multiplies the density-matrix element between \(i=(p,b)\) and \(j=(q,c)\) by

\[
M_{ij}=\exp[-(s_b^2K_{pp}+s_c^2K_{qq}-2s_b s_c K_{pq})/2].
\]

The worst-case half diamond error, including an arbitrary external reference, is

\[
\boxed{\displaystyle D=1-\min_{w_i\ge0,\ \sum_iw_i=1}w^\top M w.}
\]

This is a convex quadratic minimization for any finite aperture. To see it, write a pure input as a superposition of address-and-branch labels with probabilities \(p_i\). Each labeled vector remains orthogonal to the others even if the reference states overlap. Restricted to these vectors the ideal-minus-noisy output is \(D_p(\mathbf1\mathbf1^\top-M)D_p\), with \(D_p=\operatorname{diag}\sqrt p\). The matrix has trace zero and at most one positive eigenvalue because \(M\) is positive semidefinite. Its half trace norm is its largest eigenvalue. All entries of the difference matrix are nonnegative, so a maximizing eigenvector \(v\) may be chosen nonnegative. Setting \(w_i=\sqrt{p_i}v_i\) gives \(\sum_i w_i\le1\). Normalizing \(w\) to a probability vector can only increase the quadratic form in \(\mathbf1\mathbf1^\top-M\). Conversely, setting \(p=w,\ v_i=\sqrt{w_i}\) attains that form for every probability vector. A superposition with the optimizing weights, followed by projection on its ideal output, witnesses the error.

On a stationary periodic array with \(K_{pq}=K(q-p)\), set \(K_0=K(0)\), \(a=k/2\), and let a bar denote the spatial average over shifts. In the centered convention translations and branch exchange make uniform weights optimal, by convexity. In the controlled convention all inactive labels are identical, and the active weights may be uniform. The resulting expressions are

| Query | Half diamond error |
|---|---|
| Centered, full address and order | \(1-e^{-a^2K_0}\overline{\cosh(a^2K(s))}\) |
| Fixed branch of slope \(h\) | \(1-\overline{e^{-h^2(K_0-K(s))}}\) |
| Controlled, full address and order | \(1-\min_{0\le t\le1}[(1-t)^2+2t(1-t)c+t^2m]\), where \(c=e^{-k^2K_0/2}\), \(m=\overline{e^{-k^2(K_0-K(s))}}\) |

The last minimizer is \(t=\min\{1,(1-c)/(1-2c+m)\}\) for positive denominator. Zero denominator gives the ideal channel. The fixed-branch formula is also the one-shot failure probability for a uniform Fourier-label experiment whose calibrated noiseless spatial phase is the required character. If the same differential-angle offset occurs everywhere, this failure is zero, while the full gate error is \((1-e^{-k^2K_0/2})/2\) under either convention. For independent *differential* errors on \(N\) addresses, the centered error becomes \(1-[(N-1)e^{-a^2K_0}+(1+e^{-2a^2K_0})/2]/N\). A common rotation of *both physical contacts* is a different case: the differential fluctuation itself then vanishes. Quenched disorder can recur across many calls, so one-use averaged channels should only be multiplied when the field is independently refreshed.

## How to place the contacts

Suppose address \(p\) compares two parts of one stationary planar director field, at \(p\) and \(p+d\). For its unwrapped angular fluctuation \(F\) with scalar covariance \(C\), one has

\[
\epsilon_p=F(p+d)-F(p),\qquad K(s)=2C(s)-C(s+d)-C(s-d).
\]

Independent tap errors give independent address errors only for disjoint tap sets. For the smooth model \(C(s)=\sigma^2 e^{-|s|^2/(2\ell^2)}\),

\[
K(s)=2\sigma^2 e^{-|s|^2/(2\ell^2)}
\left[1-e^{-|d|^2/(2\ell^2)}\cosh(s\cdot d/\ell^2)\right].
\]

At fixed \(|s|\), transverse spacing maximizes same-branch address coherence. When \(s,d\) are both small compared with \(\ell\), the leading differential variance is

\[
\operatorname{Var}(\epsilon_{p+s}-\epsilon_p)
=\frac{\sigma^2}{\ell^4}\big(|d|^2|s|^2+2(d\cdot s)^2\big)+O\!\left(\sigma^2[(|s|+|d|)/\ell]^6\right).
\]

For \(|s|=|d|=0.4\ell,\ \sigma=0.25\) rad and \(k=4\), the predicted local order visibility is 0.926 in both orientations. The exact two-address error on the active controlled branch drops from **1.656% parallel to 0.588% transverse**. This design criterion applies to fixed-branch spatial comparisons. The centered full gate involves \(\cosh(a^2K)\), which also weights negative correlations.

The factor of three depends on smoothness. If \(C(0)-C(s)\sim A|s|^\alpha\) with \(0<\alpha<2\) and \(|d|=|s|\), the leading parallel/transverse variance ratio is \((2+2^{\alpha/2})/2\). For \(\alpha=1.5\) it is 1.84. Direct imaging of a SiOₓ-anchored nematic found quenched orientational correlations with a fitted compressed-exponential exponent of 1.5 and length of a few micrometers. That measurement motivates checking the material's actual spatial law. Applying the numerical ratio to a particular film requires measuring the covariance of its angular *fluctuation* at the working harmonic and accounting for phase wraps. [Nespoulous, Blanc and Nobili, *Physical Review Letters* (2010)](https://doi.org/10.1103/PhysRevLett.104.097801)

## What conventional microscopy can already obtain

In a different material, Ge and colleagues measured the projected orientation and retardance of a flowing liquid crystal in a single frame, at 506 frames per second and approximately \(2\,\mu\mathrm m\) spatial resolution. If the proposed specimen is optically accessible with adequate retardance, spatial resolution and angular precision, parallel imaging is a direct comparator. In a magnetic system, simultaneous spin-to-charge readout from two diamond NV centers has experimentally distinguished correlated and local applied noise. The respective experiments establish practical spatial readouts. Coherent routing of a spin through an array of unknown rotations remains a separate apparatus requirement. [Ge et al., *ACS Photonics* (2021)](https://doi.org/10.1021/acsphotonics.1c00788) · [Rovny et al., *Science* (2022)](https://doi.org/10.1126/science.ade9858)

For example, suppose a known angular encoding produces the relative offsets \(\pi f_u(x)/k\bmod 2\pi/k\), with \(f_u(x)=u\cdot x\bmod2\). Reading only the \(n\) coordinate addresses \(x=e_i\) recovers all bits \(u_i\) in a single resolved image. An unknown common zero can be removed by also imaging the origin and including the reference noise. With centered Gaussian total differential angular error of standard deviation at most \(\nu\) at each decoded address, nearest-phase decisions give

\[
\Pr(\text{any error})\le 2n\,\Phi[-\pi/(2k\nu)].
\]

The bound allows correlated pixel errors. At \(n=8,\ k=4,\ \nu=5^\circ\) it gives \(5.44\times10^{-5}\). This is an illustrative precision requirement for the combined material, camera and reference error. A physical comparison should report photons or sensor readouts per resolved spot, spatial bandwidth, total acquisition time and coherence across the aperture. With individual sensor access restricted, the exact quadratic formula quantifies the remaining one-query coherence cost.

[Reproduce the finite examples](check_spatial_angle_noise.py)
