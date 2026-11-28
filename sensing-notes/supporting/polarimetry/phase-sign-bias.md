# Estimating the occupation of two optical phase states

A single photon interrogates two lossy optical devices. In the sensing polarization the transmission amplitude is $+t$ or $-t$, with intensity transmission $\eta=t^2$. The positive phase state has probability $(1+\mu)/2$. We estimate its population bias $\mu$ near zero. A calibrated orthogonal polarization or a separate optical mode can serve as a reference.

For two independent copies of the same fluctuating channel, at $\eta=1/25$ the switch yields Fisher information $48/325$ per photon. Every ordinary one-photon protocol across $N$ successive packets has quantum Fisher information at most $5N/36$, including adaptive controls and coherent memory. The switch gains **6.34%**. If the two devices share their sign within each packet, an analogous bound certifies a **6.67%** gain at $\eta=1/9$. An ordinary protocol using two incident photons reverses both comparisons while matching the expected sample exposure and absorbed dose.

## What the switch measures

Each packet starts with one optical excitation. The order qubit occupies a separate memory that survives absorption. Each device has an inaccessible loss reservoir shared by its two possible arrival times, and the two devices have independent loss reservoirs. In ordinary order we permit coherent bypass, arbitrary ancillary memory and photon-number-preserving controls, intermediate measurements and collective readout. Each device is available once per packet. A photon absorbed in a packet cannot be replaced. Different packets draw independent signs and can share control memory.

The survival probability is $\eta^2$. The joint probabilities of absorption and the two order-qubit $X$ outcomes are

$$
 p_{\mathrm{loss},\pm}=\frac{1-\eta}{2}(1+\eta\pm 2t\mu).
$$

For signs $s_A,s_B$, absorption at $A$ gives order amplitudes proportional to $(1,t s_B)$, and absorption at $B$ gives amplitudes proportional to $(t s_A,1)$. The formula thus holds for both independent and shared signs. The three outcomes give $F_{\rm sw}=4\eta(1-\eta)/(1+\eta)$ at $\mu=0$. The score for $\mu$ changes sign between the two order outcomes, while the score for $\eta$ stays the same. Estimating transmission alongside the bias preserves the information about $\mu$. An implementation that stores the order only in the absorbed photon would lose these outcomes.

## Two independent copies of the channel

Let $P$ project onto the photon entering the sensing polarization and $Q=I-P$ onto its bypass. At $\mu=0$ one device has Kraus operators $Q,tP,\sqrt{1-\eta}\,LP$, where $L$ transfers the photon to a loss flag. For any real $x$ choose the local Kraus derivatives $(1-x)tP,xQ,0$. The choice reproduces the channel derivative $t(P\rho Q+Q\rho P)$ and differs from $x=1/2$ by an infinitesimal rotation of the Kraus operators. Since $PQ=0$, the Kraus sum $\sum K^\dagger\dot K$ vanishes. The squared derivative costs $\sum\|\dot K\psi\|^2$ are $x^2$ on bypass and $\eta(1-x)^2$ on the sensing polarization.

At the second call, choose $y=t/(1+t)$ to give the same cost $m=\eta/(1+t)^2$ for every surviving state. A branch absorbed at the first visit carries no photon to the second and its second-call cost is zero. Conditional Kraus choices on orthogonal reservoir flags are legitimate purifications. At the first call choose $x$ freely. Adding the cost of the two calls bounds the total by

$$
 \max\{x^2+m,\ \eta(1-x)^2+\eta m\}.
$$

In the first alternative the photon bypassed the first sample, so it reaches the second with certainty. In the second it survived first contact with probability $\eta$. At $t=1/5$, use $y=1/6$, $m=1/36$ and $x=1/12$. Both costs equal $5/144$.

To extend the bound to repeated packets, purify each call by $W=\sum_j |j\rangle K_j$. The identity $W^\dagger\dot W=0$ makes derivative terms from distinct calls orthogonal even with intervening parameter-independent control isometries. Four times the squared norm of the total derivative bounds the quantum Fisher information. Thus $F_{\rm ord}^{(N)}\le 5N/36$ whereas the product switch achieves $48N/325$. The information ratio is at least $1728/1625$. For independent channel uses, Kurdziałek et al. established the same asymptotic precision limit for parallel, adaptive and causal-superposition strategies when parallel inputs are unrestricted. The bound here imposes one incident excitation across two channel calls. The two-photon construction below shows why the restriction changes the comparison. [Kurdziałek et al.](https://doi.org/10.1103/PhysRevLett.131.090801)

## Two devices sharing one fluctuating sign

Here each packet uses the same classical sign in its two devices. Write $P_i,Q_i$ for the sample and bypass projectors at visit $i$. Let the isometry $V$ between visits include any receiver memory and measurement records. The two surviving sign-conditioned Kraus operators have the form $E+sO$, where

$$
 E=Q_2VQ_1+\eta P_2VP_1,\qquad O=t(P_2VQ_1+Q_2VP_1).
$$

For absorption at the second visit use $E_L=\sqrt{1-\eta}\,L P_2VQ_1$ and $O_L=t\sqrt{1-\eta}\,L P_2VP_1$. Orthogonal loss labels are summed. Absorption at the first visit is independent of the sign. Granting the receiver the loss time can only increase its information.

At zero bias, $E,O$ are Kraus operators and we may choose $\dot E=(1-x)O,\ \dot O=xE$. Choose $x$ for survival and $y$ for second-visit loss. With $C=Q_1V^\dagger P_2VP_1$, the products are $E^\dagger O=t(-C+\eta C^\dagger)$ and $E_L^\dagger O_L=t(1-\eta)C$. Thus the complete collection satisfies $\sum K^\dagger\dot K=0$ when

$$
 x(1+\eta)-y(1-\eta)=\eta.
$$

For an arbitrary unit input $\psi$, let $A,B,C_0,D$ be the squared norms of $Q_2VQ_1\psi,\ P_2VQ_1\psi,\ Q_2VP_1\psi,\ P_2VP_1\psi$. They sum to one. In $\sum\|\dot K\psi\|^2$ their respective coefficients are

$$
 x^2,\quad \eta(1-x)^2+(1-\eta)y^2,\quad
 \eta(1-x)^2,\quad \eta^2x^2+\eta(1-\eta)(1-y)^2.
$$

Taking $x=2\eta/(1+3\eta)$ and $y=\eta/(1+3\eta)$ bounds each coefficient by $\eta/(1+3\eta)$. Orthogonality of different packet derivatives gives

$$
 F_{\rm ord}^{(N)}\le \frac{4N\eta}{1+3\eta}
 < N F_{\rm sw}\qquad (0<\eta<1/3).
$$

At $\eta=1/9$ this gives $N/3$ versus $16N/45$. For a single packet the orthogonality condition between packets is unnecessary. With $x=1/4,y=1/8$ the same coefficients give $F_{\rm ord}^{(1)}\le 11/36$, certifying a **16.36%** gain for one interrogation.

## Matching dose with two incident photons

An ordinary interferometer sends a photon through each device with probability $f=(1+\eta)/2$ and coherently bypasses it with the remaining amplitude. This uses two incident photons, with $2f=1+\eta$ expected sample encounters and $2f(1-\eta)=1-\eta^2$ expected absorptions, exactly matching the switched exposure and absorbed dose.

For each photon the probability of loss is $f(1-\eta)$, and its normalized surviving states for the two signs have overlap $(1-f-\eta f)/(1-f+\eta f)$. The mean squared overlap, counting the identical lost states with their probability, is

$$
 Q_1=1-\frac{4\eta f(1-f)}{1-(1-\eta)f}.
$$

For an equal mixture of two pure states with bias parameter $\mu$, the local bias information is one minus their squared overlap. Conditional on the two survival flags, the state for each shared sign is a product. Averaging those products' squared overlaps gives $F_2=1-Q_1^2$. For independent signs the two informations add, giving $2(1-Q_1)$. The smaller, shared-sign value already exceeds the switch throughout $0<\eta<1$, since

$$
 \frac{F_2}{F_{\rm sw}}-1=
 \frac{\eta[(1-\eta)^2+\eta^2(1+\eta)^2]}{(1+\eta^2)^2}>0.
$$

The one-photon budget therefore matters even when both comparisons count sample encounters and absorption. Practical implementation also requires coherence between loss amplitudes for early and late arrival at each device. Conventional multipass phase and loss metrology provides a related experimental benchmark. [Birchall et al.](https://doi.org/10.1103/PhysRevLett.124.140501) · [Reproduce the finite-matrix and resource checks](check_phase_sign_bias.py)
