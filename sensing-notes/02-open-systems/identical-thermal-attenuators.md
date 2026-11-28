# Self-illuminated sensing with two identical attenuators

**For one isolated pair of nearly opaque attenuators, the switch gains at least 14.77% in local information about transmission.** Its only light is the thermal radiation from the devices, and its measurement also estimates the unknown background. The advantage depends on starting each pair without stored photons. An ordinary receiver that saves one thermal photon over six contacts beats the repeated switched measurement at a slightly lower incident dose. For detecting whether a cold bath has warmed up, ordinary photon counting already wins with two contacts.

## What the switch measures

Each contact mixes a signal mode $a$ with its own inaccessible thermal mode $e_i$ on a lossless beamsplitter, giving $a_{\rm out}=t a+\sqrt{1-t^2}\,e_i$. Here $0<t<1$ is a real, phase-calibrated field transmission, $\eta=t^2$ the transmitted power fraction and $n$ the mean bath occupation. The two baths are independent. Within each contact the **same bath mode** participates whichever path visits it first. Define $w=(1-t^2)n$, the mean occupation emitted on a vacuum input. Holding $w$ fixed removes a direct brightness clue to transmission. Treating $w$ as a nuisance parameter also covers an unknown physical bath occupation because $(t,n)$ and $(t,w)$ are locally equivalent coordinates.

Start with vacuum and a balanced order qubit. The full output is diagonal in outgoing photon number $k$ and the control's $X$ basis. Its probabilities are $(D_k\pm X_k)/2$, where

$$
\sum_k D_k z^k=\frac1{1+w(1+t^2)(1-z)},\qquad
\sum_k X_k z^k=\frac1{(1+w)^2-2twz}.
$$

The number distribution measures $w(1+t^2)$. The signed zero- and one-count probabilities give $X_0=(1+w)^{-2}$ and $X_1=2tw/(1+w)^4$. Together they identify $w$ and $t$ even where counting output photons alone confounds them. The term linear in the field transmission is measurable in the one-photon control fringe.

For a thermal input of known mean $b$ the same number/control measurement suffices. Let $U,V$ be the two real three-mode matrices for the two beamsplitter orders, $T=\operatorname{diag}(b,n,n)$ and $Z=\operatorname{diag}(z,1,1)$. The signed generating function is $\det[I+T(I-V^T ZU)]^{-1}$, obtained by integrating coherent amplitudes over the thermal Gaussian. Replacing $V$ by $U$ gives the ordinary number generating function with output mean $t^4 b+(1-t^4)n$. The matrix multiplying $z$ is rank one in each determinant. Common phase symmetry makes the outputs number-diagonal, and exchanging the two equal baths makes each cross term real. [Three-mode determinant checks](check_identical_thermal_attenuators.py)

Explicitly, the signed function for thermal input is $1/(A-Lz)$ with $A=(1+w)^2+b[(1+w)^2-2t(w+1-t^2)]$ and $L=2tw+b[t^4+2tw(1-t)+w^2]$. For a signal initially in equilibrium with the baths ($b=n$), the outgoing mode alone stays thermal for every $t$. One way to test loss against perfect transmission is to accept a dark order port. Its zero-false-alarm success probability is $\tfrac12[1-(1+n(n+1)(1-t)^2(4-(1-t)^2))^{-1}]$. An ordinary measurement of photon-number parity before and after just the first contact does better. A parity change signals loss with probability $\tfrac12[1-(1+4(1-t^2)n(n+1))^{-1}]$. This follows by inserting the signal parity matrix $\operatorname{diag}(-1,1)$ before and after the beamsplitter in the two-mode thermal determinant. Since $4(1-t^2)>(1-t)^2(4-(1-t)^2)$ for $0\le t<1$, the ordinary advantage is strict at positive occupation.

## Estimating transmission on one fresh pair

At $t=0.1,\ w=1/48$, each device transmits 1% of incident power. At 6 GHz the specified bath occupation corresponds to approximately 74 mK. Retain $(k,\pm)$ for $k=0,1,2$ and merge all $k\ge3$ outcomes. The Fisher information for $t$ after eliminating the unknown $w$ is **0.07413016 per pair**. This is the Schur complement $F_{tt}-F_{tw}^2/F_{ww}$ of the seven-outcome information matrix calculated from the generating functions.

For the ordinary comparison, both devices have the same calibrated phase, baths and timing. The first input and all accessible signal-frequency memories start in vacuum. Allow arbitrary intermediate measurements, quantum memory, and controls conserving total signal-frequency photon number, including nonlinear processing of the first emitted field. No external excitation enters the sensing modes. Even granting the ordinary receiver the true value of $w$, its information is **at most 0.06458505**. Both protocols have two contacts. A switched photon emitted at the first visit enters the second visit, giving mean incident dose $w$ per pair.

The bound accounts for the most useful ordinary probe, the first emitted photon. Give the receiver its first photon count $j$ for free. The distribution is geometric of mean $w$ and independent of $t$. For $j=0$ a vacuum second input contains no transmission information at fixed $w$. For $j\ge2$ the conditional information is at most $4j/(G-t^2)$ with $G=1+w$. Indeed the channel factors into pure loss of amplitude $t/\sqrt G$ followed by a known quantum-limited amplifier of gain $G$. Granting the pure-loss bath output and purifying the input bounds its information by four times the incident occupation divided by $G-t^2$.

For $j=1$, the most general pure input to the second contact splits a single excitation between the signal and a stored reference, with probability $y$ in the signal. The two memory sectors are orthogonal. Put $z=w/G$, $m=1-t^2/G$ and $p_k=z^k/G$. For each $k\ge1$ the accessible output has a block

$$
p_{k-1}\begin{pmatrix}
y[z+t^2(k-w)/G^2] & t\sqrt{k y(1-y)}/G\\
t\sqrt{k y(1-y)}/G & 1-y
\end{pmatrix}
$$

and an isolated zero-total-excitation outcome of probability $ym/G$. For a real block $R$ with entries $a,c,c,b$, its information contribution is $\big[(a'-b')^2+4(c')^2+(\det R)'^2/\det R\big]/\operatorname{Tr}R$, where primes differentiate $t$. Bound the trace below by $p_{k-1}(1-y+dy)$ with $d=z+t^2(1-w)/G^2$, then sum the geometric moments. This gives

$$
F_1\le \frac{A y(1-y)+B y^2}{1-y+dy}+Cy,\quad
A=\frac4G+\frac{4t^2z}{G^2m},\quad
B=\frac{4t^2(1+wG)}{G^4},\quad C=\frac{4t^2}{G^3m}.
$$

At the specified point the right side is at most $383/125$ for every $y$. After clearing the denominator, the bounding quadratic has positive leading coefficient and negative discriminant. Since the one-photon probability is $w/G^2$, the sum of these conditional bounds gives the stated 0.06458505. This is a local sensitivity comparison for real field transmission with calibrated coupling phase. [Rational certificate and Fisher calculation](check_identical_thermal_attenuators.py)

## What an ordinary receiver can recover across pairs

Start empty and use **five chronological contacts** with vacuum inputs. Record every thermal count and store one photon if at least one of those counts equals exactly one. At the sixth contact, when a photon is available, split it with signal probability $y=225/346$ and keep the other path as a reference. Analyze the two balanced superpositions in the one-excitation output sector and retain all other events as a third outcome. No external probe photons enter. The probability of finding a usable photon is $P=1-(1-w/G^2)^5$. The mean dose per two contacts is $Py/3=0.02081809$, below the switch's $0.02083333$.

The initial five counts give $5/[w(1+w)]$ information for $w$. Add $P$ times the conditional three-outcome information matrix and eliminate $w$. The result is **0.07606819 per two contacts**. The full switched record has known-$w$ information below **0.07424289** at the same point. Thus a six-contact cycle of ordinary measurements already surpasses three independently reset switches. It requires a number-resolving herald and a one-photon memory spanning the short sequence. A separate ordinary option uses a coherent probe of mean energy $w$ in one contact and vacuum in the other. Phase-aligned homodyne gives $4w/(1+2w)=0.08$ per pair even with unknown $w$. It uses an external probe but the same total incident dose. [Storage receiver and full switch comparison](check_identical_thermal_attenuators.py)

## Detecting the onset of thermal noise

For a true vacuum bath versus a warmer bath at known $t$, an ordinary receiver can save the first output, send fresh vacuum through the second device, and report any detected photon. Its false-alarm probability is zero and its miss is $(1+w)^{-2}$. This is optimal for ordinary receivers whose input is vacuum at each null encounter. A warm channel on that input emits a state at least $(1+w)^{-1}|0\rangle\langle0|$ in positive operator order. Applying the inequality at each encounter bounds the null-state weight after any intervening control. The balanced switch instead misses with probability $\tfrac12\{[1+w(1+t^2)]^{-1}+(1+w)^{-2}\}$, strictly larger at positive $w$ and $t<1$. At $t=0.5,\ w=0.1$, ordinary detection succeeds on **17.36%** of warm trials versus **14.23%** for the switch. Both have zero false alarms.

Experiments have measured 0.001–0.4 thermal photons in 5 GHz microwave lines, demonstrated coherent beamsplitters between microwave cavities, and monitored microwave cavity photon number without absorbing the photon. These establish components for the comparison. Switching two attenuators would additionally require early and late access to the same reservoir mode and adequate control visibility. An ordinary propagating loss line can couple the two itineraries to different bath wavepackets. Prior photonic switch experiments have simulated thermalizing channels on qubits. The calculations above concern a bosonic transmission and occupation measurement. [Microwave thermometry](https://doi.org/10.1103/PhysRevX.10.041054) · [Cavity beamsplitter](https://doi.org/10.1038/s41467-023-41104-0) · [Photon-number monitoring](https://doi.org/10.1038/nature05589) · [Optical switch of thermalizing qubit channels](https://arxiv.org/abs/2406.02236)
