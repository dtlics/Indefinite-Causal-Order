# Half the light can escape between the two retarders

At mean incident occupation 1,000, the passive quarter-wave-plate model distinguishes relative fast-axis angles $90^\circ\pm0.02865^\circ$ in nine lossless switched packets. Suppose **half the light escapes between the plates**. A calibrated polarization phase applied before and undone after the lossy section on one route restores 95% discrimination in **11 packets**, using the order qubit alone. The same compulsory circular input still costs an ordinary chronological receiver at least 1,662 packets, even when it can collect the escaped photons. The 11-packet prediction requires that escaped light from the two routes occupy the same spatial, temporal and spectral modes. Equal attenuation by itself is insufficient. [Lossless model and first-input comparison](passive-mixer-phase.md)

## A path-conditioned phase can erase the polarization record

Let $\ell$ be the probability that an individual photon escapes between the plates. The loss is polarization-independent and its auxiliary input is vacuum. One thermal optical mode enters in circular polarization $b$, with mean occupation $N$; $a$ denotes the opposite circular polarization. The two plates share a freshly random absolute orientation in each packet. In conversion-phase units their difference is $\delta=\pi+h\epsilon$, $h=\pm1$. Set $w=e^{-ih\epsilon}$, $c^2=\cos^2(\epsilon/2)$. In the two orders the ratios of the outgoing single-photon amplitudes are as follows, up to exchanging the sign convention.

| Optical outcome | Probability | Ratio of branch amplitudes |
|---|---:|---:|
| Survives in $b$ | $(1-\ell)c^2$ | $w$ |
| Survives in $a$ | $(1-\ell)(1-c^2)$ | $1$ |
| Escapes in $a$ | $\ell/2$ | $-w$ |
| Escapes in $b$ | $\ell/2$ | $1$ |

At $\epsilon=0$, even a single escaped photon can therefore carry an order record in its polarization. Apply a $\pi$ relative phase to polarization $a$ on one route just after its first specimen, then undo that phase on the surviving beam before it reaches the second specimen. Photons that escape in the intervening section experience the first correction only. Their corrected ratio becomes $w$. For example, the phase correction can be a known helicity-dependent phase operation inside a spatially distinguished control arm. It is separate from the unknown retarders. If the loss is inside the specimen, these bracketing operations need not be available.

Let the real overlap of the corresponding escape modes of the two arms be $\mu\in[0,1]$ for both polarizations. After the correction the single-photon branch overlap is

$$
g_h=(1-\ell)[1-c^2+c^2w]+\mu\ell(1+w)/2.
$$

The $n$-photon overlap is $g_h^n$. A thermal input gives the control coherence

$$
C_h=\frac{1}{1+N(1-g_h)}
=\frac{1}{1+N\ell(1-\mu)+N[(1-\ell)c^2+\mu\ell/2](1-w)} .
$$

The signed $Y$ readout has contrast $|\operatorname{Im}C_h|$. At $\epsilon=\kappa/N$ and $\mu=1$ this contrast tends to $a/(1+a^2)$ with $a=\kappa(1-\ell/2)$. It stays finite even at fixed high attenuation. Matched escape modes let the known polarization correction act on all photons without collecting them. At $\ell=1$ the second plate sees only vacuum. In that limiting circuit the signal comes from a coherent choice of the *first* plate, an important change in the physical interpretation.

| Loss | Escape-mode overlap | Packets for 95%, $N=1000,\epsilon=.001$ |
|---:|---:|---:|
| 10% | 1 | 9 |
| 50% | 1 | 11 |
| 50% | 0.999 | 37 |
| 50% | 0.995 | 791 |
| 90% | 1 | 15 |

These integer budgets use independent packets and an odd-sample majority. The sensitivity to mode mismatch is explicit: $N\ell(1-\mu)$ must stay bounded for this receiver to retain constant contrast as $N$ grows. Two ordinary spatially separate absorbers whose excitations identify their locations do not provide the matched escape mode.

## An alternative that measures the escaped polarization

Leave out the correcting phase operations and instead count the escaped $a$ photons. Their parity supplies the sign correction $(-1)^k$ to each $Y$ outcome. With perfect collection this gives **exactly the same control statistics** as coherent correction with matched paths, even if every other optical output is ignored. Counting the surviving $b$ photons can refine the decision. Merely tracing the unmatched polarization of the escaped light has a very different cost.

For independent detection efficiency $\xi$ in the escaped $a$ mode, put $t=(1-\ell)c^2+\xi\ell/2$ and $u=(1-\xi)\ell/2$. If the observed counts are $m$ surviving $b$ and $k$ escaped $a$, their sum $S=m+k$ is geometric with mean $Nt$. After applying $(-1)^k$, the conditional qubit coherence is

$$
w^S\left[\frac{1+Nt}{1+Nt+Nu(1+w)}\right]^{S+1}.
$$

This follows by conditioning the thermal multinomial count law on $S$ and averaging the sign and phase of each unobserved escaped $a$ photon. With the count pair available the best signed qubit contrast is the expectation of the absolute imaginary part of this expression. With only the escaped parity the contrast is the absolute imaginary part of $[1+Nt(1-w)+Nu(1+w)]^{-1}$. At 50% attenuation, collecting 99.9% of the escaped $a$ light gives 37 packets and collecting 99.5% gives 793 with the parity rule. Measuring a complementary set of modes or learning the incident number can infer missing counts. The partial-efficiency formulas refer to the specified records.

Both receivers use the same sample couplings. The switched model still requires a single coherent order choice for the entire incident thermal packet. Giving the chronological receiver the whole first-plate output already grants it more than any post-first loss monitor; this is why the 1,662 lower bound carries over. Coherent polarization control **before** the first plate, including an ordinary interferometer with an addressable polarization swap, can close the original scaling gap. [Independent finite Fock count sum, control contrasts and packet budgets](check_passive_retarder_loss.py)
