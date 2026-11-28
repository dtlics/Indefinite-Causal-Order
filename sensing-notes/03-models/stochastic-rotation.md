# Reading the direction of a stationary stochastic rotor

A rotor can carry a steady clockwise or counterclockwise current while two fixed angular sensors report identical power spectra and cross spectra. A coherent superposition of their visit orders can recover the current direction. For a Brownian rotor and a specified pair of optical sampling ports, the best fixed-order one-carrier reader succeeds **83.56%** of the time and the switched reader **97.46%**. A conventional interferometer can recover the full signal if it can illuminate two neighboring angles or bring both visits close together. The case for a switch therefore turns on two measurable properties of the available ports, their angular isolation and their temporal exclusivity.

## Stationary process and optical access

Divide the circle into four equal sectors and denote two readings by $J_0,J_\tau$. A uniform starting angle and rotation-invariant dynamics give $\Pr_+(J_0=i,J_\tau=i+k)=P_k/4$, with indices modulo four. Under reversed drive, $P_k$ becomes $P_{-k}$. Write $d=P_1-P_3$ and $D=|d|$. The equal-prior optimal success for an observer who sees **both sectors perfectly** is $(1+D)/2$. Only increments $+1$ and $-1$ favor different hypotheses.

At a fixed sampling azimuth, two binary phase tracks have angular patterns

$$
a=(+,+,-,-),\qquad b=(+,-,+,-).
$$

Each of two short windows admits one contact per path. Each named track can be visited once per path, and a path can bypass either track. A visit to a track with value $s$ acts as $\exp(i sG)$ on an otherwise freely controlled carrier and memory. The caps are $\|G_A\|\le\pi/2$ and $\|G_B\|\le\beta$, with $\beta=\pi/4$ for the comparison. These bounds include the phase relative to bypass. Opposite signs of the generator on different meter states are allowed. A single probe carrier and arbitrary memory, path delays, time-bin superpositions and coherent optional visits are available to both protocols. The classical motion is unaffected by the probe. Optical leakage that images a second azimuth or the unencoded rotor gives additional access.

Both tracks have zero mean. The discrete angular Fourier transform of $a$ has only odd harmonics, and $b$ has only the alternating harmonic. Their two-time cross correlations vanish for either direction. Each real track's own autocorrelation is invariant under reversal. For the endpoint signs $a_0,a_1,b_0,b_1$, the only products whose averages change under reversal are

$$
\mathbb E_+[a_0a_1b_0]=d,\qquad
\mathbb E_+[a_0a_1b_1]=-d.
$$

Here the subscript 1 denotes the late window. These identities follow by averaging each product over four possible starting sectors at each increment. They explain why even a perfect ordinary readout of $a_0,b_1$ alone sees identical data under the two drives.

## Exact one-carrier comparison

Send a balanced path superposition through $A_0B_1$ and $B_0A_1$. Choose scalar phase areas $\pi/2$ and $\beta$. The path coherence, normalized to one before contact, is $\mathbb E[F_{J_0}\overline{F_{J_\tau}}]$ with $F_j=\exp[i(\pi a_j/2-\beta b_j)]$. At $\beta=\pi/4$, $F_j=\exp[i(\pi/4+\pi j/2)]$. Measuring the imaginary path quadrature reads the sine of the angular increment. It attains the perfect sector-camera success $(1+D)/2$. At arbitrary $\beta\in[0,\pi/2]$ this particular receiver has trace distance $D|\sin(2\beta)|$ between drive signs. The camera equality concerns this binary, single-interval decision.

A fixed-order reader can already recover the third moment. Interfere $A_0B_1$ with a path that waits and reads $A_1$. The resulting coherence is $\mathbb E[a_0a_1\exp(i\beta b_1)]$. Its imaginary quadrature attains $D\sin\beta$ in trace distance. This is **optimal for fixed order** under the stated access.

To see the upper bound, expand each signed visit as $\cos G+i s\sin G$ and purify the receiver. With $A$ before $B$, its conditional final ket is a multilinear polynomial supported on $1,a_0,b_0,a_1,b_1,a_0b_1$. Of all ket–bra cross terms, the only term whose mean changes is between the coefficient $f$ of $a_0b_1$ and the coefficient $g$ of $a_1$. Thus the difference of output density matrices is $\pm 2d(|f\rangle\langle g|+|g\rangle\langle f|)$. If $p$ is the incoming probability in early-$A$ paths, $\|f\|\le\sin\beta\sqrt p$ and $\|g\|\le\sqrt{1-p}$. Early-$A$ paths cannot visit late $A$. The trace distance is at most $2D\|f\|\|g\|\le D\sin\beta$. With $B$ before $A$, the pair is $b_0a_1$ against $a_0$ and the same bound follows.

A classical intermediate measurement may also select which order survives in each record. For a purified instrument with operators $K_o$, let $u_A,u_B$ be the odd components from early $A,B$, and $u_I$ the early bypass component. In an $AB$ record the product of the two relevant coefficient norms is at most $\sin\beta\,\|K_ou_A\|\|K_ou_I\|$. In a $BA$ record it is at most $\|K_ou_A\|\|K_ou_B\|$. Summing over records, Cauchy–Schwarz and $\sum_o K_o^\dagger K_o=I$ bound the sum by $\sin\beta\sqrt{p_A(p_I+p_B)}\le\sin\beta/2$, using $\|u_B\|\le\sin\beta\sqrt{p_B}$. This covers feedback retaining a single physical order in each classical record. The case $\beta=0$ follows directly.

## Size of the gain

Take the stationary diffusion $d\theta=\pm\Omega\,dt+\sqrt{2D_r}\,dW$ modulo $2\pi$, with uniform starting angle. At a mean quarter-turn $\Omega\tau=\pi/2$ and rms increment noise $\sqrt{2D_r\tau}=0.10$ radians, the positive-drive sector increments have probabilities $(0.02539745,0.94920509,0.02539745,<10^{-12})$. These come from averaging the triangular overlap of two equal sectors over the Gaussian increment.

| Single-interval receiver | Correct direction |
| --- | ---: |
| Perfect endpoint-sector camera or ideal switched path | 97.4603% |
| Switched path with 80% survival and 90% conditional visibility | 84.1714% |
| Optimal ideal fixed-order reader with the stated ports | 83.5595% |
| Fixed schedule reading only $A_0,B_1$ | 50% |

Independent flagged erasure and fringe visibility multiply the switched distance by $\eta v$. To beat the ideal fixed-order reader at $\beta=\pi/4$ requires $\eta v>1/\sqrt2$. For a **90% success target**, one ideal switched interrogation suffices. Every one-carrier fixed-order interrogation is below 85.36% even if its lag is optimized, since $D\le1$. Three independent explicit fixed-order runs with majority vote reach 92.78%. The optimal ordinary sample count for this target lies between two and three. A continuous-angle camera or full trajectory can contain more information than the two sampled sectors.

A second stationary example is a four-state continuous-time jump ring with clockwise and counterclockwise rates $k_+,k_-$. Writing $K=k_++k_-$ and $u=k_+-k_-$ gives $D=e^{-K\tau}|\sin(u\tau)|$. For $k_+=9$ and $k_-=1$ per second, the best lag is 84.34 ms. Success is 63.44% switched and 59.50% fixed-order. Both currents dissipate at the same steady entropy production rate $k_Bu\log(k_+/k_-)$ under local detailed balance. This decision measures the handedness of the current. Entropy production from trajectories has been measured for a driven colloidal particle and a light-driven micropropeller. [Speck et al.](https://doi.org/10.1209/0295-5075/79/30002) · [Box et al.](https://arxiv.org/abs/2008.00835)

## What a conventional optical bench can do

- **A second sampling angle suffices with the original $A$ track alone.** Illuminate two neighboring azimuths in a coherent spatial superposition. A single traversal at phase area $\pi/2$ gives the spatial pair $(a_j,a_{j+1})$ up to normalization and a common phase. The circular output modes read $a_j\pm i a_{j+1}=\sqrt2\exp[\pm i(\pi/4-\pi j/2)]$. Send a photon in an early–late superposition through this element, measure its circular spatial mode, and use the known mode sign when reading the temporal quadrature. Both spatial outputs are retained. This reproduces the switched direction statistic on **every trajectory**, with one encounter per path. A redesigned quadrature track $b'_j=a_jb_j$ provides a second solution: two chronologically read signs $a_0,b'_1$ already have correlation $-d$. Optical rotary encoders based on diffractive patterns and direction-sensitive structured-light experiments on rotating microparticles provide concrete ordinary precedents. [Diffractive optical rotary sensor](https://doi.org/10.1364/AO.50.005169) · [Structured-light direction measurement](https://doi.org/10.1364/OL.39.005415)
- **Closely spaced contacts suffice with the original isolated ports.** If a path can traverse both tracks within one frozen sample, send it through $A$ then $B$ in a superposition of the two possible visit times. Write $A_t=ia_t$ and $B_t=\exp(i\beta b_t)$. Since $A_0^2=A_\tau^2=-1$, the late-to-early phase ratio $(A_\tau B_\tau)/(A_0B_0)$ is exactly the switch's ratio $(A_0 B_\tau)/(B_0 A_\tau)$ on every trajectory. This chronological implementation uses the same two gates, dose and carrier. For a finite relay delay a second construction uses just one extra subwindow. Route $A$ at time zero on one path and at $\tau-\epsilon$ on the other. Apply $B_\tau$ on both with opposite signed areas $\pm\beta$. The relative phase is $a_0a_{\tau-\epsilon}\exp(2i\beta b_\tau)$. At $\epsilon=0$ this gives distance $D|\sin(2\beta)|$. For the continuous rotor the change in single-shot success is bounded by the probability of a sector mismatch, at most $(|\Omega|\epsilon+2\sqrt{D_r\epsilon/\pi})/(\pi/2)$ from uniform angle and the mean absolute increment. At $\epsilon=0.01\tau$ this ordinary reader already achieves at least 95.95% in the example.
- **A larger phase area or a trajectory readout also closes the gap.** The explicit fixed-order protocol attains $D$ if $\|G_B\|$ can reach $\pi/2$. A perfectly imaged sector pair achieves the same binary success at the original two sample times. Comparisons with actual cameras must count the dose required to resolve those sectors. The published rotor and optical experiments establish the motion and optical ingredients. Identifying a physical system whose available measurements enforce both restrictions remains open.

The two tracks imprint scalar phases. Time-dependent phase modulation and ordinary coherent paths implement the switched statistic in classical wave optics as well. The theorem quantifies information per carrier under the specified routing constraints. A demonstration of intrinsically quantum motion or device-independent causal order would require different evidence. [Reproduce the endpoint probabilities, optimal-receiver values and ordinary countercontrols](../supporting/rotor-current/check_current.py)
