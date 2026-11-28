# How much orientation information reveals a hidden detailed-balance violation?

In the four-sector spin experiment, a 5% imbalance in an independently redrawn polarity still leaves every chronological receiver needing **at least 24,875 specimens** for 95% success under each hypothesis. The switched order quadrature reaches the same target in **100** raw specimens at 90% visibility and 80% survival. But when that same polarity persists across the whole acquisition, an ordinary two-sided Ramsey test succeeds in **160 specimens**, even though the polarity is marginally fair. Which label gets refreshed is an experimental distinction. [Original model and spectra](four-sector-kms.md)

## What leaks through an ordinary contact

The specimen is a spin with Hamiltonian $\hbar\omega Z/2$. Independent classical signs $r,u$ set the second transverse axis by $e^{i\theta}=r e^{iu\pi/4}$. Write $\nu=\mathbb E r$ and take $u$ fair. Given $u$, the energy sign $z=\pm1$ has mean $m+\lambda u$. The equilibrium hypothesis is $\lambda=0$. The two named contacts supply $A=X$ and $B=X_\theta$. An ordinary receiver can store quantum memory, control or bypass its pulses, and vary arrival times, with the same named order in the interfering paths of a given specimen. Each receiver lacks direct transverse readout of that specimen.

In a fixed chronology every even spin history has orientation frequency $0,+1$ or $-1$. Odd histories have zero trace. This remains true for a shaped pulse and arbitrary meter controls throughout a contiguous $B$ window when the interaction is covariant under changing the transverse axis, $V_\theta=R_z(\theta)V_0R_z(\theta)^\dagger$. If $B$ is first, the initially diagonal spin fixes its input energy across interfering paths. If it is last, tracing the spin fixes its output energy. Coherent time superpositions within the same named order preserve this property. A coherent selector sending $A$ first in one history and $B$ first in another already implements the order resource.

The chronological experiment is fixed by the energy probabilities and first conditional angular moment.

$$
\Pr(z)=(1+zm)/2,\qquad
\mathbb E[e^{i\theta}\mid z]=\frac{\nu}{\sqrt2}
            \left(1+i\,\frac{z\lambda}{1+zm}\right).
$$

Construct a classical simulator with sign $w=\pm1$, angle $w\arccos(\nu/\sqrt2)$, and joint probabilities $\Pr(w,z)=[1+z(m+w\delta)]/4$, where $\delta=\nu\lambda/\sqrt{2-\nu^2}$. It reproduces this moment and its conjugate for every $z$. Giving its complete record to the receiver therefore dominates the entire chronological experiment, even with adaptive memory across independently drawn specimens. The simulator angles are points on a chord of the unit disk. They need no physical extra port.

For an alternative with strength $\lambda$, the single-record affinity is $F=\sum_{w,z}\sqrt{(1+zm)[1+z(m+w\delta)]}/4$. The total variation for $N$ records is at most $\sqrt{1-F^{2N}}$. Requiring at most 5% error under each hypothesis requires total variation at least 0.9. The switched figures below use the likelihood ratio of recorded positive, negative and erased outcomes, with threshold randomization to equalize the two errors. The original equal-prior likelihood rule also suffices in 102 and 43 specimens.

| $m$ | $\lambda$ | Minimum switched budget for this recorded statistic | Certified ordinary lower bound, $|\nu|\le0.05$ |
|---:|---:|---:|---:|
| $-0.5$ | $0.4$ | 100 | 24,875 |
| $-0.2$ | $0.6$ | 42 | 14,152 |

These ordinary bounds hold pointwise for a common signed bias under both preparations. If each preparation has its own unknown bias, the common-bias cases give a minimax lower bound. At exact balance and independent refresh the ordinary experiments coincide. At a calibrated nonzero $\nu$, an ordinary controlled $A$ then $B$ against a bypass has signed Ramsey contrast $-\nu\lambda/\sqrt2$ at a calibrated Larmor phase. This gives the matching inverse-square dependence on $|\nu|$. [Finite risk and history verification](check_orientation_leakage.py)

## Calibration, persistence and imperfect directions

A single global calibration estimates $\nu$. A pilot that measures the **current** specimen polarity $\hat r$ can multiply that specimen's Ramsey outcome by $\hat r$. Its contrast is $-\lambda\mathbb E[r\hat r]/\sqrt2$ when the pilot error is conditionally independent of $u,z$ given $r$. Storage of a shared polarity can supply similar information. With fixed but unknown $r$ and freshly drawn $u,z$ throughout a block, the ordinary Ramsey mean is $-r\lambda/\sqrt2$. At $\lambda=.4$, count positive results in 160 visits to independent spin preparations. Calling the alternative at $K\le67$ or $K\ge93$ gives false-positive and false-negative probabilities **.04777 and .04870**. At $\lambda=.6$, the rule $K\le25$ or $K\ge42$ on 67 visits gives **.04980 and .04965**.

Exact angular spacing is also unnecessary for a local comparison. For a calibrated joint distribution of $u,\theta$ with $\mathbb E u=0$, set $a=\mathbb E e^{i\theta}$ and $d=\mathbb E[u e^{i\theta}]$. At fixed $z$, the first angular moment is $a+z\lambda d/(1+zm)$. Use the endpoints of the chord through $a$ along $d$ to simulate this entire interval. Rotate the complex plane so that $d$ is positive real and write $a=x+iy$. The endpoint weights given $z$ are

$$
\Pr(w\mid z)=\frac12\left[1+
       w\,\frac{x+z\lambda |d|/(1+zm)}{\sqrt{1-y^2}}\right].
$$

The classical Fisher information of the revealed $(w,z)$ record bounds the full ordinary information at $\lambda=0$ by $N|d|^2/[(1-m^2)(1-|a|^2)]$ for $|a|<1$. If each of the four nominal, equally weighted angles has an arbitrary fixed error of at most $5^\circ$, pair the two opposite polarities to get $|a|,|d|\le\sin5^\circ$. The derivative of the switched $Y$ mean is at least $\cos10^\circ$ before visibility loss. At $m=-.5$, 90% visibility and 80% survival, the switched readout therefore has **at least 0.62846 information per raw specimen**, while the ordinary upper bound is **0.010206**. This is a local sensitivity bound with common calibrated orientation statistics. An unknown preparation-dependent drift can itself change the mean of the readout.

## A dwell scan measures both spectral lines

Let $d_0>0$ be the time from $A$ to $B$ on one path and $d_1>0$ the time from $B$ to $A$ on the other. Pad the paths to a common final time. In the interaction picture $X_\theta(t)=X_{\theta-\omega t}$. With $W=ABA=X_{-\theta}$, the measured overlap is

$$
\Gamma(t)=\langle e^{i(2\theta+\omega t)Z}\rangle
         =\langle W(t)B(0)\rangle,\qquad t=d_1-d_0 .
$$

Stationarity gives $\langle B(t)W(0)\rangle=\Gamma(-t)^*$. For ideal angles $\Gamma(t)=i\lambda\cos(\omega t)$. A perturbation $-fW$ has retarded response $\chi_{BW}(t)=2\lambda\Theta(t)\cos(\omega t)/\hbar$. With the Fourier kernel $e^{+i\nu t}$, the $BW$ line at $-\omega$ is $-i\lambda/2$ and the $WB$ line at $+\omega$ is $+i\lambda/2$. Equivalently, the circular observable $(B+iW)/\sqrt2$ selects opposite spin transitions in the two $u$ sectors. At $m=-.5,\lambda=.4$, their positive emission-to-absorption ratios are $9/11$ and $1/19$ at the same transition frequency. They cannot share a Gibbs temperature. For nonzero polarity bias a Gibbs null can include a calibrated spectator-energy term $-\beta^{-1}\operatorname{artanh}(\nu)\,r$ at finite nonzero $\beta$. This term commutes with both ports. [Lab-frame evolution, rate signs and response checks](check_kms_dwell_scan.py)

At balanced dwell the same free spin precession cancels between the two paths. A common drive-phase error at the two early ports and a different common error at the two late ports also cancel. A residual differential phase $\Delta$ independent of the sectors multiplies the ideal $Y$ contrast by $\mathbb E\cos\Delta$. If the Larmor frequency itself is $\omega+u\Delta\omega$, ordinary spectroscopy can resolve the two sector populations. The change in $\langle A(t)A(0)\rangle$ is $i\lambda\cos(\omega t)\sin(\Delta\omega t)$. The common-frequency assumption can therefore be tested directly.

A final longitudinal energy measurement preserves the ordinary moment bound. A transverse readout changes it. Apply a quarter turn about $A$, a full $B$ kick, then measure the specimen along $-X$ with equal spacing between operations. This chronological spin echo has mean $\lambda$ and the same ideal binary law as the switch. Experiments have extracted fourth-order single-nuclear-spin correlations using repeated weak interactions with a nitrogen-vacancy sensor. This provides an ordinary benchmark whenever the specimen admits repeated access. [Single-spin fourth-order spectroscopy](https://doi.org/10.1038/s41467-022-32610-8)
