# What detuning does to a closed force loop

The four-window search of 64 tone frequencies succeeds with 96.76% probability on its exact Fourier grid. Displacing the tone by **one hundredth of a bin** drops the worst probability of finding the nearest bin in the same search to **44.16%** from a vacuum oscillator. The loss is present with ideal pulses and no detector noise. A second loop can suppress the residual oscillator motion without removing the shift in geometric phase. Both changes matter to a coherent search. [On-grid model and search algorithm](force-frequency-search.md)

## The derivative has a definite sign

In time units set by one rectangular window, write the controllable complex force as $w(t)$, including its magnitude. At detuning $\lambda$ in radians per time unit, let $z(t)=\int_0^t w(s)e^{i\lambda s}\,ds$. The oscillator displacement after duration $t_f$ is $z(t_f)$ and its continuous unwrapped geometric phase is

$$
\theta(\lambda)=\operatorname{Im}\int_{t>s} w(t)w(s)^*e^{i\lambda(t-s)}\,ds\,dt .
$$

At any operating point where the path closes, differentiating this expression gives an exact identity

$$
\frac{d\theta}{d\lambda}=-\int_0^{t_f}|z(u)|^2du,\qquad
\left|\frac{d\theta}{d\lambda}\right|\int_0^{t_f}|w(t)|^2dt\ \ge\ \theta(\lambda)^2 .
$$

To see the sign, write $t-s=\int_s^tdu$. The derivative is the integral of $\operatorname{Re}[(z(t_f)-z(u))z(u)^*]$. The inequality follows by Cauchy–Schwarz from $\theta=\operatorname{Im}\int\dot z z^*dt$. For vacuum input, the integral on the right of the derivative formula is the time integral of the force-generated occupation. A loop enclosing nonzero area therefore has a first-order phase slope relative to an idle reference. Two active reference paths could have equal occupation integrals and cancel the relative slope. This calculation does not rule that out.

For the square $w=\sqrt{\pi/2}(1,i,-1,-i)$, each step lasts one time unit. The accumulated resonant phase is $\pi$ and $\int|z|^2du=5\pi/3$. An offset of $\epsilon$ **bins** means $\lambda=2\pi\epsilon$, so the slope is $-10\pi^2/3=-32.899$ radians per bin. For a composite loop concatenate the square and its negative at $1/\sqrt2$ strength. The square's final displacement is zero at resonance, so the composite's residual displacement changes from $O(\epsilon)$ to $O(\epsilon^2)$ owing to the additional factor $1-e^{8\pi i\epsilon}$. The two halves' signed geometric areas add; the occupancy integral and the first-order phase slope are unchanged. The composite takes eight windows rather than four at the same integrated drive intensity.

## How this affects an actual address search

The calculation starts the address in the uniform superposition and runs six oracle and diffusion iterations. It grants one freshly initialized thermal oscillator per iteration, and phase coherence of the tone within each four- or eight-window pulse sequence. The random common source phase can renew each iteration without changing the address channel. At offset $\epsilon$ from center $h$, integrate the finite drive at $k=h-j+\epsilon$ to obtain motional amplitude $\alpha_j$ and phase $\theta_j$ for each address $j$. After discarding the oscillator, each address density-matrix element is multiplied by

$$
\exp\{i[\theta_j-\theta_l+\operatorname{Im}(\alpha_j\alpha_l^*)]-(N+\tfrac12)|\alpha_j-\alpha_l|^2\}.
$$

Here $N$ is the initial thermal occupation. Each entry below is the minimum success over all 64 actual line centers and both signs of the specified offset. These are finite results for the stated decoder.

| Distance from grid, in bins | Square, vacuum | Opposite squares, vacuum | Square, $N=10$ | Opposite squares, $N=10$ |
|---:|---:|---:|---:|---:|
| 0 | 96.76% | 96.76% | 96.76% | 96.76% |
| 0.005 | 75.65% | 75.91% | 68.40% | 75.85% |
| 0.010 | 44.16% | 41.47% | 46.29% | 42.51% |
| 0.025 | 15.56% | 3.30% | 27.73% | 27.68% |

The search time is $24T$ for the square and $48T$ for the composite, where $T$ is one Fourier window. Improving displacement closure does help a hot sensor close to resonance. It leaves coherent phase mismatch large enough to spoil the unmodified search. Prescribing one nearest-bin label with fixed confidence at arbitrarily small distance from a bin boundary would also be ill-posed: two frequencies approaching the boundary from opposite sides give arbitrarily close data in a finite-energy, finite-time experiment. A physically meaningful continuum benchmark can specify an absolute frequency tolerance or a guard interval.

The table concerns one receiver and its fixed analysis phases. It gives neither a lower bound on sensing an off-grid tone nor an exclusion of other switch protocols. The ideal Fourier-grid scaling, the cost of synthesizing a coherent mark, and the off-grid line shape are separate performance claims. [Finite-drive integration, search and slope verifier](check_off_grid_force.py)

With a selectable conjugate sideband, ordinary pairs of force loops cancel the odd detuning phase. Trying shifted frequency grids then gives a constructive sublinear-time continuum search with a specified localization tolerance. A receiver with a single forward sideband can instead scan bins and count photons. Its different control resources and error tolerance are priced explicitly. [Off-grid search with both receivers](off-grid-force-search.md)
