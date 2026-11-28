# Flexing optical arms and gravitational-wave timing

**The order of two changing delays measures a weighted difference of arm velocities.** A fixed-order, single-photon interferometer can reproduce the same local timing information using positive storage delays. It takes twice as long to return the photon in the passive two-path model below. Standard time-delay interferometry (TDI) also reconstructs the laser-phase commutator from ordinary link measurements. A sensitivity advantage for gravitational waves would need to survive both comparisons.

## A photon through two moving delay lines

Write $f_i(t)=s_i t+b_i$ for the arrival time of a pulse launched at $t$ into arm $i$. The positive stretch $s_i=1+u_i$ gives the local delay rate $u_i$, and $b_i$ is the propagation time at the reference epoch. The lossless wavepacket transformation is $U_i\psi(t)=s_i^{-1/2}\psi((t-b_i)/s_i)$. Both orders stretch time by $s_As_B$. Their arrival-time difference is exactly

$$
\delta=(f_B\circ f_A)(t)-(f_A\circ f_B)(t)=u_B b_A-u_A b_B.
$$

For a balanced coherent superposition of the two paths, a photon resolved at angular frequency $\omega$ has a relative path phase $\omega\delta$, up to readout convention. Counting both outputs at a calibrated quadrature gives local Fisher information $\langle\omega^2\rangle$ per detected photon. This also attains the pure state's differential-delay bound in the presence of an unknown common arrival time. It requires a stable differential path phase, matched output modes and a resolved fringe. Unknown constant phase drift would remove the carrier contribution unless independently referenced.

A conventional Sagnac loop with clockwise and counterclockwise light visits the modules in the two orders. If each module has the same time-dependent transfer in both directions and the connecting paths are matched, the ordinary optical fringe equals the switch fringe for every input pulse. In a query accounting by module order, this loop itself supplies coherent order. Rotation of the apparatus adds the usual geometric Sagnac delay, $4\boldsymbol\Omega\cdot\mathbf A/c^2$ to leading order, which must be separated from module flexing. Ring-laser experiments routinely resolve rotation with this geometry. [Terrestrial Sagnac measurement](https://doi.org/10.1038/s41566-023-01286-x)

## The fixed-order timing control

Let $b_{A0},b_{B0}$ denote calibrated nominal propagation times. Both paths of an ordinary interferometer visit $A$ then $B$ once. One waits $b_{A0}+b_{B0}$ between visits. The other waits $b_{B0}$ before entering $A$ and $b_{A0}$ after leaving $B$. These positive storage intervals use the same photon and give the differential arrival time

$$
\delta_{\rm ord}=(s_B-1)b_{A0}-s_B(s_A-1)b_{B0}.
$$

At $b_i=b_{i0}$ the exact error is $\delta_{\rm ord}-\delta=-u_Au_B b_B$. Around static arms the two responses agree to first order in **both** velocities, including when small errors in the initial ranges are nuisance parameters. The ordinary frequency-resolved fringe then attains the same local information per photon. The ordinary branches have the same output spectrum as the switch because they have the same stretch.

The nominal latency is $2(b_A+b_B)$ for this circuit and $b_A+b_B$ for the switch. The factor of two is tight among passive two-path circuits that use each arm in the same fixed order on each path and adjust only the waiting times. To match the two slope coefficients, one path must enter $A$ earlier by $b_B$ and enter $B$ later by $b_A$. Starting the earliest $A$ visit at zero puts the later $A$ visit at $b_B$, the earlier $B$ visit no sooner than $b_A+b_B$, and the final arrival no sooner than $2(b_A+b_B)$. This latency bound concerns one returned photon. A pipelined instrument's throughput also depends on the repetition rate, losses and detector dead time.

For a laboratory example, take $b_A=40$ ns, $b_B=30$ ns, $u_A=2\times10^{-8}$ and $u_B=-10^{-8}$. The switch gives $-1.00$ fs and the ordinary correction is $6\times10^{-24}$ s. The local shot-noise RMS at 1,064 nm with 10,000 independent detected photons is **5.65 attoseconds** in either ideal narrowband readout. Nominal return times are **70 ns and 140 ns**. The stipulated affine motion must persist across the relevant return time. Storage loss and differential phase noise were set to zero in this calculation. [Reproduce the timing and shot-noise examples](check_flexing_delays.py)

If both stretches are known and the offsets are the unknowns, an ordinary receiver with calibrated time-scaling optics can reproduce the entire switched wavepacket. For $S_s\psi(t)=s^{-1/2}\psi(t/s)$, the reverse-order branch can be compiled as $U_AU_B=S_{s_A}U_BS_{1/(s_As_B)}U_AS_{s_B}$. Both physical visits run in order $A$ then $B$. Broadband controlled time scaling is an additional laboratory resource.

## What a gravitational-wave experiment would see

Let a weak perturbation of each physical travel time be $q_i(t)$ on top of a static delay $b_i$. To first order, reversing the two arms gives the timing response

$$
\delta_q(t)=q_B(t+b_A)-q_B(t)-q_A(t+b_B)+q_A(t).
$$

For equal light times $b$, the Fourier amplitude is $(e^{i2\pi f b}-1)(q_B-q_A)$. Constant shifts cancel. At $b=8.33$ s and $f=1$ mHz the response magnitude is **0.0523 times** the direct differential travel-time perturbation. This number is a transfer-function ratio. The link geometry converts gravitational-wave strain into the $q_i$, and laser noise matters when comparing strain sensitivities. LISA's planned inter-spacecraft distances of about 2.5 million km set a one-way light time of this order. [NASA's LISA instrument description](https://lisa.nasa.gov/NASA-Activities.html)

Ordinary TDI operates on recorded phases. In a two-effective-arm, common-laser model use retarded-time operators $D_i$ on phase histories and write each heterodyne record as $y_i=(D_i-I)p+h_i+n_i$. Here $p$ is the shared laser phase, $h_i$ the per-link signal and $n_i$ the readout noise. Exact postprocessing gives

$$
(I-D_B)y_A-(I-D_A)y_B
=[D_A,D_B]p+(I-D_B)(h_A+n_A)-(I-D_A)(h_B+n_B).
$$

The commutator is a laser-noise residual in this measurement. Second-generation TDI cancels first-order arm flexing while retaining a gravitational-wave response. Digital reconstruction needs calibrated or fitted delays. Reusing a sample reuses its noise, so the output covariance is $F C_n F^T$ for $F=(I-D_B,D_A-I)$. A physical optical recombiner has a separate shot-noise and serial-transmission budget. Actual LISA uses directed links, independent clocks and several lasers. [Moving-spacecraft delay algebra](https://arxiv.org/abs/gr-qc/0310017) · [Second-generation TDI](https://arxiv.org/abs/2212.05967) · [Ranging from the phase records](https://doi.org/10.1103/PhysRevD.71.041101)

Laboratory experiments have demonstrated laser and clock noise removal in postprocessing. A later hardware test used electronic duplication of moving-arm delays and optical heterodyne measurements, reporting ranging accuracy better than 2 m and sensitivity meeting an $18$ pm/$\sqrt{\rm Hz}$ target. These experiments establish an ordinary benchmark. The two-path latency result applies to coherently routable laboratory delay lines. [Laser and clock testbed](https://arxiv.org/abs/1005.2176) · [Flexing-arm hardware test](https://doi.org/10.1103/PhysRevD.86.122006)
