# Coherent accumulation of weak mechanical kicks

At a fixed mechanical delay, a mobile sensor can maintain one order qubit across successive fresh oscillators. If each pair of kicks transfers a small signed phase $\pm\chi$, it takes **order $1/\chi$ switched packets** to identify the sign at fixed confidence and fixed oscillator occupation. **Every fixed-order receiver needs order $1/\chi^2$ packets** when both local phase references have a fixed visibility strictly between zero and one. Perfect local references restore the $1/\chi$ scaling for ordinary receivers. Independent loss or dephasing of the order qubit at a fixed rate per packet also returns the switched cost to order $1/\chi^2$. [Underlying mechanical experiment and conventional alternatives](../../03-models/dynamical-mechanical-susceptibility.md)

Each packet supplies a fresh centered isotropic oscillator with mean occupation $\bar n$ per mode and the same unknown rotation sign. It provides one binary-occupancy contact at each of two stations. The early and late slots have fixed separation $\omega\tau=5\pi/2$, and the two hypotheses are $\Omega=\pm\omega/5$. The kick parameter is $\chi=\hbar k^2/(m\omega)$, with impulse $\hbar k$. The local phase zeros are shared by the two possible paths within each packet, independent between stations and renewed independently between packets. Their common first-harmonic visibility is $\lambda$. The reader retains arbitrary protected quantum memory across packets. A two-carrier time-entangled receiver or a reference shared across successive visits has a different access model. [Chronological recovery with persistent phase references](mechanical-phase-memory.md)

## Two uniform query bounds

Put $g=2\bar n+1$. A switched packet acting on the order qubit preserves populations and multiplies its coherence by $r e^{\pm i\chi}$, with $r=v e^{-g\chi}$. Here $v$ is an extra independent dephasing visibility per packet. With probability $1-\eta$ the outgoing qubit is erased and a loss flag is returned. This models loss of the actual phase-carrying qubit after the gate. A missed detector event only at the end of a coherent sequence has a different cost. Define $q=\eta r^2$ and $h=\lambda e^{-g\chi/4}$. For fixed error $0<\epsilon<1/2$ and $0<\chi\le1/8$ the following constants can be chosen independently of $v,\eta,\lambda,\chi$ and $g\ge1$.

| Access to each packet | Required packet count up to fixed factors |
|---|---:|
| Arbitrary adaptive use of the extracted noisy order-qubit channel | $\displaystyle\max\left\{\frac1\chi,\frac{1-q}{q\chi^2}\right\}$ |
| Arbitrary chronological single-carrier strategy on the two contacts, with ideal external control and readout | $\displaystyle\frac{1-h^2}{h^2\chi^2}$ |

At $q=0$ the extracted channel is identical for both signs. At $h=0$ every chronological strategy in this model is blind. When $g$ is fixed, the order-qubit scaling $1/\chi$ requires $1-\eta v^2=O(\chi)$. Near unit efficiency and visibility the shot cost grows as $(g\chi+1-\eta v^2)/\chi^2$ up to constants. Thus the allowable per-packet external error is set by the phase one is trying to accumulate.

For example, take $\chi=.02$, $\lambda=.2$ and the ground state. With ideal external transmission and coherence, 33 independent groups of 23 successive packets give sign error $0.048905$ in **759 switched packets**. Every chronological strategy needs **at least 160,165 packets** for 95% success. With $v=.96$ and $\eta=.97$, 469 groups of six give error $0.049965$ in **2,814 switched packets**. The receiver takes a majority of the surviving groups and uses a fair coin on a tie. All launches count. [Executable checks](check_weak_mechanical_kicks.py)

## Measuring blocks and bounding arbitrary order-qubit receivers

Start an order qubit on its equator. After $L$ packet uses the group survives with probability $\eta^L$. Its signed $Y$ readout then has mean $\pm r^L\sin(L\chi)$. A lost group supplies a common flag. The two group outcome distributions have square-root affinity

$$
B_L=1-\eta^L\left[1-\sqrt{1-r^{2L}\sin^2(L\chi)}\right].
$$

The likelihood test on $R$ independent groups has error at most $B_L^R/2$ for either sign by symmetry. Choose $L=\max\{1,\lfloor1/[2\max(1-q,\sin\chi)]\rfloor\}$. If $q\ge1/2$, $q^L$ stays bounded below and $|\sin(L\chi)|$ is bounded below by a constant times $L\chi$. Then $1-B_L\ge q^L\sin^2(L\chi)/2$. If $q<1/2$, single-packet measurements already attain the stated order. The simple choice $L\simeq\pi/(4\chi)$ gives a constant group contrast when $v=\eta=1$ and $g$ is fixed.

The converse permits entangled inputs, feedback and joint final measurements. For clarity interpolate the phase continuously as $\phi$ while holding $r,\eta$ fixed. On the surviving branch of a channel purification, the environment for charge sign $j=\pm1$ has state

$$
|u_j\rangle=\sqrt{(1+r)/2}\,|0\rangle+j\sqrt{(1-r)/2}\,|1\rangle .
$$

The lost branch records $j$ in an orthogonal environmental basis and leaves an erasure flag in the output. Attach the phase $e^{-ij\phi/2}$ to both branches. The environment is inaccessible, so a compensating environmental rotation can be chosen freely in the proof. Use generator $\sqrt{1-r^2}\,X/[2(1-q)]$ in the surviving sector and $Z/[2(1-q)]$ in the loss sector. Its mean on input $j$ is $j/2$ and its mean square is $1/[4(1-q)]$. For the gauged isometry $V_\phi$ this gives

$$
V_\phi^\dagger\dot V_\phi=0,\qquad
\dot V_\phi^\dagger\dot V_\phi=\frac{q}{4(1-q)}I .
$$

In a purified $T$-use circuit the derivative is a sum over the differentiated slots. Terms from distinct slots are orthogonal because $V_\phi^\dagger\dot V_\phi=0$. Hence the output quantum Fisher information is at most $Tq/(1-q)$. The Bures-angle length along $[-\chi,\chi]$ must reach at least $\arcsin D$, where $D=1-2\epsilon$ is the required total variation. A separate hybrid bound uses the exact single-query half diamond distance $\eta r|\sin\chi|$, attained by an equatorial input. Together these imply

$$
T\ge \max\left\{\frac{D}{\eta r|\sin\chi|},\
\frac{(1-q)\arcsin^2 D}{q\chi^2}\right\}.
$$

Loss and dephasing bounds of this type arise in optical phase estimation. The binary decision here uses a finite phase interval and a flagged coherent-block measurement. [Noisy metrology by channel simulation](https://doi.org/10.1038/ncomms2067) · [Adaptive channel bounds](https://doi.org/10.1103/PhysRevLett.113.250801)

The clean $1/\chi$ lower bound also applies to the full two-path device if both contacts allow coherent bypass within either route. There are at most eight histories, labeled by route, early charge and late charge. At the revival one route couples the position and conjugate momentum of the $x$ mode, and the other couples those of the $y$ mode. Reversing the gyroscopic sign reverses every momentum coefficient. The centered thermal overlap of any two histories keeps the same magnitude while its Weyl phase reverses. The relative four-pulse product has at most four position–momentum commutators of magnitude at most $\chi$, each entering with factor $1/2$. Thus a single overlap changes by at most $4\chi$. Write $K_j$ for the public operator along history $j$. Projectively recording each route and charge would give $\sum_j\|K_j\psi\|^2=1$ for any purified input. The trace-distance change after the port pair is therefore at most $2\chi(\sum_j\|K_j\psi\|)^2\le16\chi$, independent of ancillary controls between visits. Replacing fresh packets one at a time gives $T\ge D/(16\chi)$. The sharper loss-dependent constants above apply to the specified noisy order-qubit channel.

## Why chronological receivers have a different crossover

An unconditional early kick followed by a late Ramsey readout supplies the chronological qubit channel with multiplier $h e^{\pm i\chi}$. The same block construction, with survival one and visibility $h$, gives the ordinary upper bound. The mechanical contribution ensures $1-h^2\ge1-e^{-\chi/2}$, so the second term of the query bound controls the order throughout the weak-kick range.

For the converse let $n,m\in\{0,1\}$ denote the early and late charges. Their private history vectors have Gram matrix

$$
G^\pm_{nm,n'm'}=h^{|n-n'|+|m-m'|}
 e^{\pm i\chi(n+n')(m-m')/2}.
$$

Write $V=-2\log h\ge\chi/2$. A causal simulation of both endpoints first measures the early charge weakly with an outcome $y$ and diagonal Kraus amplitude

$$
M_{y,s}(n)=(2\pi V)^{-1/4}\exp[-(y-s\chi n)^2/(4V)] .
$$

Independently add Gaussian early-charge phase noise of variance $V-\chi^2/(4V)\ge0$. At the late visit apply $e^{imy}$. For $s=\pm1$, integrating the cross-history product $M_{y,s}(n)M_{y,s}(n')e^{i(m-m')y}$ gives the required cross phase. Its early and late Gaussian attenuation, including the added early noise, gives exactly the two powers of $h$ in $G^\pm$. This simulation tolerates arbitrary operations between visits. Reversing chronology changes the sign of $s$, and a simulator can keep a separate $y$ for each open packet.

Interpolate $-1\le s\le1$ in this physical simulation. Only the early measurement depends on $s$. Its purified Kraus derivative has zero overlap with the isometry because each normalized Gaussian density has mean $s\chi n$. Its squared norm on charge $n$ is $\chi^2 n^2/(4V)$. The same orthogonality of distinct differentiated slots yields quantum Fisher information at most $T\chi^2/V$, including for adaptive interleavings. Integrating over the interval of length two gives the finite bound

$$
T_{\rm chronological}\ge V\,\frac{\arcsin^2(1-2\epsilon)}{\chi^2}.
$$

This suffices for $h\ge1/2$, where $V$ is comparable to $(1-h^2)/h^2$. At small $h$ use the classical sign-bit simulation of the history matrix. Briefly, with $A_{nn'}=h^{|n-n'|}$, $\operatorname{Re}G^+$ differs from $A\otimes A$ by an operator of norm at most $(h+h^2)\chi^2/2$, while $\|\operatorname{Im}G^+\|\le(h+h^2)\chi$. These estimates follow from row sums. Thus $\operatorname{Re}G^+\pm i\operatorname{Im}G^+/t$ are positive for

$$
t=\frac{(h+h^2)\chi}{(1-h)^2-(h+h^2)\chi^2/2}.
$$

For $0<h\le1/2$ and $\chi\le1/8$, $t<1/2$ and $t=O(h\chi)$. Both endpoint matrices have the same early Gram matrix within each fixed late charge. They can be implemented by causal sequential isometries. Choosing between them with an independent classical bit of mean $\pm t$ reproduces every physical packet. These directly revealed bits have affinity $(1-t^2)^{T/2}$, proving $T=\Omega(1/(h^2\chi^2))$. This complements the Gaussian bound at small $h$. [Construction of the two causal endpoint processes](../../03-models/dynamical-mechanical-susceptibility.md)

For the finite example the Gaussian bound already gives 10,122 chronological packets. Direct positivity of the two four-dimensional endpoint matrices allows the smaller coin bias $t=.00411$. Even a receiver given the coins themselves falls short of 95% success with 160,163 coins or with a fair tie at 160,164. This gives the stated 160,165-packet floor. The distinction matters because a weak local reference makes even the best admissible single-packet signal small.

At fixed trap, every packet in this accounting has the same delay $\tau$ and the stipulated weak kick. Serialized operation uses $T\tau$ of mechanical evolution, and the nominal sum of squared kick strengths is proportional to $T\chi$. Allowing a receiver to concentrate a total impulse budget into a few stronger packets changes the optimization. Actual mechanical heating, optical losses before the interaction, time to reset the oscillator, qubit-storage time, and the cost of parallelizing the preparations need measurements in a specific apparatus.
