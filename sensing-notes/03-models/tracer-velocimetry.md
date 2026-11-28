# A drift-velocity measurement and its ordinary imaging benchmark

The line-center calculation has a direct interpretation in transport physics. A tracer undergoing Brownian motion has a mean drift velocity and a diffusion tensor. Its scattered field acquires phase as it moves. If the tracer can imprint its phase only on a hidden side mode of the paired optical router, a switch extracts the drift at a rate independent of the number of possible side modes. Direct position measurements can outperform it when those measurements are available.

For drift $\mathbf u$ and positive-definite diffusion tensor $\mathsf D$, the displacement in time $t$ has mean $\mathbf u t$ and covariance $2\mathsf D t$. The field's intermediate scattering function at wavevector $\mathbf k$ is

$$
z(\mathbf k,t)=\mathbb E\exp[i\mathbf k\cdot(\mathbf R_t-\mathbf R_0)]
=\exp[i t\,\mathbf k\cdot\mathbf u-t\,\mathbf k^\mathsf T\mathsf D\mathbf k].
$$

This function is a conventional experimental observable. Microfluidic dynamic light scattering has been used to infer diffusion under flow. Laser Doppler velocimetry has measured diffusion-broadened velocities in suspensions of charged spheres. These experiments offer ordinary comparison measurements on the very quantity motivating the proposed switch. [Microfluidic dynamic light scattering](https://doi.org/10.1039/D3LC00062A) · [Colloidal laser Doppler experiment](https://pubmed.ncbi.nlm.nih.gov/23113974/)

## Drift and spatial resolution

Let the parameter be $a$ in $\mathbf u=\mathbf u_0+a\mathbf e$ with fixed unit direction $\mathbf e$. In the router model let $d$ count hidden side modes, and let $\eta,v$ denote independent outcome survival and conditional visibility. Each pair holds a fresh tracer's two phases, with a common independent uniform phase offset. Each visit uses at most one photon. An incident probe must commit the observation delay before accessing the route. At a local reference velocity, for fixed $\mathbf k$ the switched rate is maximized at $t=1/(2\mathbf k^\mathsf T\mathsf D\mathbf k)$:

$$
\frac{F_{\rm sw}(a)}T=
\frac{\eta v^2}{2e}\frac{(\mathbf e\cdot\mathbf k)^2}{\mathbf k^\mathsf T\mathsf D\mathbf k}.
$$

Even if an ordinary receiver chooses both its delay and scattering direction afresh after each completed measurement, its rate obeys

$$
\frac{F_{\rm ord}(a)}T\le\frac2d\,\mathbf e^\mathsf T\mathsf D^{-1}\mathbf e.
$$

Indeed each choice satisfies the [phase-diffusion bound](../01-waveforms/phase-diffusion.md), then Cauchy–Schwarz gives $(\mathbf e\cdot\mathbf k)^2/(\mathbf k^\mathsf T\mathsf D\mathbf k)\le\mathbf e^\mathsf T\mathsf D^{-1}\mathbf e$. The switch attains the optimal angular factor by taking $\mathbf k$ along $\mathsf D^{-1}\mathbf e$ if the optics permits it. For isotropic diffusion, increasing the scattering wavevector shortens the best delay while leaving drift information per unit exposure unchanged. Finite recording time or a limited tracer residence time breaks this wavelength invariance.

Learning the entire three-dimensional drift uses three perpendicular scattering directions in isotropic diffusion. Splitting exposure equally yields a switched information matrix $\eta v^2 T I_3/(6eD_{\rm tr})$. Every ordinary adaptive design has information trace at most $2T/(dD_{\rm tr})$ because each measurement bound carries the unit-trace projector onto its chosen direction. The matrix Cramér–Rao inequality and $\mathrm{tr}(F^{-1})\ge9/\mathrm{tr}(F)$ consequently give the same factor $d\eta v^2/(4e)$ for the sum of local component variances, comparing an asymptotically efficient switch fit to any locally unbiased ordinary fit. The time cost here is serial exposure across all directions.

## Concrete scales and a direct optical control

Take illustrative values $D_{\rm tr}=0.5\ \mu{\rm m}^2/{\rm s}$, $|\mathbf k|=2\ \mu{\rm m}^{-1}$ parallel to the drift, $d=128$, $\eta=0.80$ and $v=0.90$. The phase diffusion rate is $2\ {\rm s}^{-1}$ and the best center-frequency delay is 0.25 s. Distinguishing velocities separated by $1\ \mu{\rm m}/{\rm s}$ in the chosen direction gives **80.19% success in 12.25 seconds of switched exposure**. The ideal ordinary hidden-port receiver needs at least **53.00 seconds** for 80%. These are values for an example design, not measured apparatus performance. [Finite binomial rule](../01-waveforms/phase-diffusion.md)

Now give an ordinary camera two calibrated independent endpoint positions with Gaussian localization error $\sigma$ per endpoint along the drift. A displacement measurement at delay $t$ then has variance $2D_{\rm tr}t+2\sigma^2$. Its information per second for drift is $t/[2(D_{\rm tr}t+\sigma^2)]$. In this simplified camera model its best delay is the longest available tracer residence time $t_{\max}$. With perfect localization the rate is $1/(2D_{\rm tr})$, greater than that of a switched signed phase readout. If $t_{\max}$ permits the switch optimum, the latter exceeds this particular camera benchmark only when

$$
\sigma^2>\left[\frac{e}{\eta v^2}-1\right]D_{\rm tr}t_{\max}.
$$

For $t_{\max}=0.25$ s in the example, the threshold is **0.632 μm per endpoint**. A hypothetical 0.10 μm localization gives 0.926 in information per second for drift expressed in μm/s, compared with 0.238 for the switch. This calculation supplies a way to assess whether an independently accessible position record already decides the proposed experiment. Comparing real instruments requires matching the photons, reference fields, usable tracers and acquisition overheads needed to obtain that localization. Shear, transit through a finite beam and a persistently trackable tracer also change the likelihood.

The physical link still to be demonstrated is a tracer that supplies two storable, forward-routable phase samples on a common hidden mode, with independently reset offsets and no adequately precise camera or heterodyne record. Particle diffusion supplies the phase law. The two optical devices remain an experimental requirement. [Passive router hardware analysis](transient-atom-router.md) · [Numerical check](../01-waveforms/check_phase_diffusion.py)
