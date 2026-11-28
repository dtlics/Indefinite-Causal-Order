# How much common orientation jitter suffices?

The [quarter-wave-plate sign test](passive-mixer-phase.md) can retain a packet advantage when each plate's *absolute* angle is approximately known. Suppose both are rigid during each packet and the uncertainty in their common physical orientation is a fresh Gaussian of RMS $1^\circ$. The nine-packet ideal switch still works. The chronological receiver now needs **at least 913 packets** at 95% confidence, even when it is told the absolute orientation of the second plate after the first visit. With $0.1^\circ$ RMS the corresponding lower bound is 20. These are the same mean-$1000$-photon inputs and the same relative fast-axis alternatives $90^\circ\pm0.02865^\circ$.

The optical conversion phases are $\Phi$ and $\Phi+\pi+h\epsilon$ for $h=\pm1$, with $\epsilon=.001$. Common physical-axis uncertainty of RMS $s$ radians means $\sigma=2s$ in $\Phi$. The native switch cancels this common offset within a packet for any prior on $\Phi$. A chronological receiver can choose the first plate and has arbitrary post-first optical controls, but must use the supplied circular thermal input at its first contact. Give it the initial photon count $n$ and the second plate's angle. Conditional on those records the first pure outputs under the two signs have overlap $(1-z)^{n/2}$, $z=4\eta(1-\eta)\sin^2\epsilon$ for conversion probability $\eta$. A common canonical pair of pure states can simulate either choice of first plate by a known rotation depending on the disclosed angle. Averaging over the thermal count gives program root fidelity $F=[1+N(1-\sqrt{1-z})]^{-1}$.

For independent orientations drawn from a wrapped Gaussian of known center, one added classical sample $Y\sim\mathcal N(h\epsilon,\sigma^2)$ per packet suffices to simulate the angle disclosure. Use its shifted wrapped value when plate $A$ goes first; sample an independent sign-blind angle when $B$ goes first. Those classical programs have root fidelity $e^{-\epsilon^2/(2\sigma^2)}$. The output trace distance of *any* adaptive reading of $T$ independent packets is therefore at most $\sqrt{1-F^{2T}e^{-T\epsilon^2/\sigma^2}}$.

Alternatively, let the first common angle be uniform and the change **between packets** a wrapped Gaussian random walk with independent step RMS $\sigma$. Process packets in physical release order. After removing known constants the disclosed angle is $y_t=\Phi_t+h\epsilon x_t$, with $x_t=1$ if $A$ goes first. Choose $y_1$ uniformly. To simulate each increment use one signed Gaussian sample, its negative, or independent zero-mean Gaussian noise, as $x_t-x_{t-1}$ equals $1,-1,0$. No observation of the sign is required by the simulator. All first-output pure-state programs remain available as before. There are now only $T-1$ signed Gaussian samples instead of $T$, giving the Brownian lower bounds below.

| RMS physical-axis uncertainty or between-packet rotation | Chronological minimum, independent jitter | Chronological minimum, Brownian steps |
|---:|---:|---:|
| $5^\circ$ | 1,609 | 1,609 |
| $1^\circ$ | 913 | 913 |
| $0.5^\circ$ | 388 | 389 |
| $0.25^\circ$ | 118 | 119 |
| $0.1^\circ$ | 20 | 21 |
| $0.075^\circ$ | 12 | 13 |
| $0.05^\circ$ | 6 | 7 |

These are lower bounds; small entries alone do not establish an achievable conventional decision. At $\epsilon=\kappa/N$, an RMS orientation of order $N^{-1/2}$ or greater suffices for a chronological lower bound of order $N$. When $\epsilon\ll\sigma\ll N^{-1/2}$ the bound is of order $N^2\sigma^2$. A fixed sample frame or an external encoder providing the true angle can remove the uncertainty. The moving-mount model treats motion **within** a packet using two half-wave interactions and a different comparator. [Executable jitter checks](check_retarder_drift.py) · [Relative angle during motion](../../03-models/relative-axis-in-motion.md)
