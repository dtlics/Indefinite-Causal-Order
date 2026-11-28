# Does reversing two lenses improve a rotation measurement?

**A forward image already contains the signed rotation from two misaligned lenses.** For a laboratory analogue with independently accessible plates, a fixed-order single-photon interferometer reaches the local quantum information bound even when both shear tensors are unknown. In an example with fixed free propagation and a Gaussian input, the forward order gives **8.5** units of angular Fisher information per photon and the balanced switch gives **6.25**. Reciprocity also supplies an exact ordinary control for a commonly used switched probe.

## What the forward image measures

Let an initially collimated ray at transverse position $x$ cross two thin lenses separated by $\ell$, then travel $D$ to the camera. Lens $j$ changes its slope by $-K_jx$, where

$$
K_j=\kappa_j I+
\begin{pmatrix}a_j&b_j\\ b_j&-a_j\end{pmatrix},
\qquad h_j=(a_j,b_j)=g_j(\cos 2\theta_j,\sin 2\theta_j).
$$

The camera position is $Jx$ with $J=I-(\ell+D)K_1-DK_2+D\ell K_2K_1$. The antisymmetric component is

$$
\omega=\frac{J_{21}-J_{12}}2
      = D\ell\det(h_1,h_2)
      = D\ell g_1g_2\sin[2(\theta_2-\theta_1)] .
$$

This is the weak image-rotation component. For a general orientation-preserving $J$ the polar rotation is $\operatorname{atan2}(J_{21}-J_{12},J_{11}+J_{22})$. The two thin scalar phase masks commute in contact. The intervening propagation produces the lens–lens term. Four known collimated spots at $\pm R e_x,\pm R e_y$ recover $\omega$ from the differences of their measured centroid positions in one forward arrangement. For independent photons with equal per-coordinate image variance $\sigma_{\rm img}^2$ at each spot and balanced allocation, $\operatorname{Var}\hat\omega=\sigma_{\rm img}^2/(NR^2)$.

Astronomical multi-plane lensing has the same ordered Hessian product with angular-diameter distance weights. The light from a source traverses its deflectors in a fixed redshift order. Pen and Mao proposed measuring differential rotations with resolved structure in multiply imaged sources. The six images of quasar J1721+8842 provide observed evidence for two deflectors. Separating a weak rotation from unknown source orientation requires additional structure or images. Astigmatic two-lens mode converters are established laboratory optical elements. [Differential rotation proposal](https://arxiv.org/abs/astro-ph/0506053) · [Observed compound lens](https://doi.org/10.1051/0004-6361/202452970) · [Laboratory cylindrical-lens converter](https://doi.org/10.1016/0030-4018(93)90535-D)

## A fixed-order measurement attains the local rotation bound

Assume stable lossless phase plates, wavenumber $k$, and incident light confined within a circular pupil of radius $R_j$ at each plate. Each plate applies $\exp[-ik x^TK_jx/2]$. Both sides get one photon and one visit to each plate. At a nominal set of shears, write $u_j=\nabla_{h_j}\omega$ and suppose both are nonzero. A unit variation of $h_j$ has a phase generator with eigenvalues between $-kR_j^2/2$ and $+kR_j^2/2$. The pure-state quantum Fisher information is at most the square of that eigenvalue range, including an ancillary system. In a routed superposition both branches contain a single visit to the varying plate, with its generator conjugated by routing and fixed optics. The same bound applies. Varying only plate $j$ along $u_j/\|u_j\|$ changes $\omega$ at rate $\|u_j\|$. Any estimator locally unbiased in all the unknown shears therefore satisfies

$$
\operatorname{Var}\hat\omega\ \ge\frac1{\Lambda^2},\qquad
\Lambda=\min_{j=1,2}\frac{k R_j^2}{\|u_j\|}.
$$

An ordinary spatial interferometer attains this as the narrow-spot limit. Split one photon coherently into two paths. At plate $j$ their spots have equal radius $r_j$ and azimuths $\gamma_j,\gamma_j+\pi/2$. A known relay maps the first pair of spots to the second. Their differential phase, up to the choice of output-port sign, is $k\sum_jr_j^2h_j\cdot(\cos2\gamma_j,\sin2\gamma_j)$. Isotropic focusing cancels. Set $k r_j^2(\cos2\gamma_j,\sin2\gamma_j)=\Lambda u_j$ and bias the output fringe at quadrature. A signed detector outcome divided by $\Lambda$ and added to the nominal rotation has the required derivatives in all four shear coordinates and variance $1/\Lambda^2$. Alignment and bias are local calibrations. Spot size, numerical aperture, visibility and clipping set the attainable laboratory precision.

For $\lambda_{\rm light}=633$ nm, $R_1=R_2=1$ mm, $\ell=0.10$ m, $D=0.30$ m, $g_1=1\,{\rm m}^{-1}$, $g_2=0.5\,{\rm m}^{-1}$ and $\theta_2-\theta_1=22.5^\circ$, the forward rotation component is $0.010607$. The ideal ordinary spot radii are $0.707$ and $1.000$ mm. For 1,000 independent photons the local limiting RMS error is $9.56\times10^{-5}$ in the dimensionless rotation component. The relay measures the plate shears needed to infer the calibrated forward map. Access between two real astronomical lenses is unavailable. [Numerical check](check_two_plane_lensing.py)

## Two controls for experiments with fixed propagation

**Use the same Gaussian illumination in each direction.** At nominal lens-axis alignment let plate 2 alone turn by $\theta$. Its orientation generator is $2kg_2xy$. A centered Gaussian aligned with the axes has $\langle xy\rangle=0$ in both orders, so the full joint information of a balanced switch is the mean of the two fixed-order informations. Each equals $16k^2g_2^2\operatorname{Var}(x)\operatorname{Var}(y)$ for the illumination incident on plate 2 in that order. For per-axis incident RMS width $\sigma$, choose $\ell/(k\sigma^2)=1$, $\ell K_1=\operatorname{diag}(3,0.5)$ and $k g_2\sigma^2=0.5$. The forward, reverse and switched values are **8.5, 4 and 6.25 rad$^{-2}$** per photon. The forward value is attained by interfering the nominal outgoing mode with its orthogonal angle-derivative mode and counting both ports. The calculation assumes negligible clipping. [Independent Fresnel-field and readout checks](check_two_plane_lensing.py)

**Test the reciprocity of the entire optical train.** For a lossless closed set of $d$ modes, take scalar phase screens $T_1,T_2$ diagonal in a common position basis and a reciprocal propagator $P=P^T$ in the matched input/output bases. The two itineraries are $U=T_2PT_1$ and $U^T$. Send half the mode-entangled state $\sum_j|j,j\rangle/\sqrt d$ through the ordinary forward $U$, storing the other half. Swapping the output and reference transposes the coefficient matrix from $U$ to $U^T$. A known controlled swap after the lenses therefore gives exactly the entire Bell-input switch state for each specimen, even if its shears vary between shots. Measuring only the antisymmetric subspace gives the switch's dark probability $\|U-U^T\|_F^2/(4d)$. This equality concerns a Bell input and matched reciprocal modes. Extending a claim to other probes, lossy environmental records, or physically nonreciprocal samples requires their own comparison. [Measured multimode transpose reciprocity](https://arxiv.org/abs/2007.06996)
