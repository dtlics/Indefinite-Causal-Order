# A forward receiver for a spatial pump-phase oracle

A two-mode squeezer with a coherently addressable pump phase can apply an exact **relative** Boolean phase gate to unknown data. The receiver uses a fixed order, counts generated pairs, and repeats a small ancilla measurement until it heralds completion. With power gain 2, mean input idler occupation 100 and phase offset 0.01 radians, a conservative bound is **74.82 forward packets in expectation**, independent of the number of addresses. A known reference bit also gives the absolute gate. This provides an ordinary comparator when extending the scalar squeeze-order experiment to a spatially programmable pump. [Scalar pump-phase experiment](../03-models/pump-phase-chirality.md)

## What one forward packet supplies

Let $s_x=(-1)^{h(x)}$ for the stable unknown Boolean function $h$. Squeezer $A$ has phase $\Phi$ and $B$ has phase $\Phi+\pi+\epsilon s_x$. They have the same calibrated power gain $G>1$. Each packet brings a common vacuum signal and thermal idler of mean occupation $\bar n$. The phase $\Phi$ and the two optical output modes must be shared across the coherent address branches. The receiver keeps its logical address $x$ and response bit $b$ in memory, routes the physical address reversibly, and can read the signal count immediately after $B$. Separate sources that retain a record of the selected address would change the experiment. Two-mode microwave squeezing has been demonstrated. Coherent address routing and a number-resolved intermediate read are further requirements. [Microwave pair-source experiment](https://arxiv.org/abs/1204.0732)

Visit $B$ first. For input $|0,n\rangle$, the amplitude at $|k,n+k\rangle$ is

$$
\sqrt{\binom{n+k}{k}}\,G^{-(n+1)/2}\left(\frac{G-1}{G}\right)^{k/2}
e^{ik(\Phi+\pi+\epsilon s_x)}.
$$

Measuring $k$ gives the data the phase $e^{ik\epsilon s_x}$ up to a common factor. The conditional optical state, including any inaccessible purification of the input, is independent of the address. If both contacts are compulsory, a nondestructive count leaves these modes available for the address-independent $A$. Its subsequent action preserves the gate on the data. Averaging the displayed number law over the thermal input gives independent geometric counts across packets, with $\Pr(k=j)=(1+\bar k)^{-1}[\bar k/(1+\bar k)]^j$ and $\bar k=(G-1)(\bar n+1)$.

## Turning the random angle into an exact gate

Fix a reference address $x_0$. Its bit may be unknown. The desired operation is $O_{\rm rel}|x,b\rangle=(-1)^{b[h(x)\oplus h(x_0)]}|x,b\rangle$. Write $d=b(s_x-s_{x_0})/2$, so $d\in\{0,1,-1\}$. The target phase vector in that order is $w=(1,-1,-1)$.

Prepare a qutrit uniformly over $j=0,1,2$. In the first packet supply $x$ only if $b=1$ and $j\ge1$. In the second supply $x$ only if $b=1$ and $j=2$. Supply $x_0$ otherwise. Keep and uncompute the physical addresses after each packet. For the observed counts $k_1,k_2$ the data component with value $d$ is now accompanied by the normalized qutrit state

$$
|u_d\rangle=\bigl(|0\rangle+e^{2id\epsilon k_1}|1\rangle+
e^{2id\epsilon(k_1+k_2)}|2\rangle\bigr)/\sqrt3.
$$

The factors from $s_{x_0}$ are common to every branch. An ordinary measurement trying to read $d$ would destroy superpositions. Instead the receiver uses the $3\times3$ Gram matrix $K_{dd'}=\langle u_{d'}|u_d\rangle$ to choose a measurement whose outcomes preserve every amplitude magnitude. For **any** requested phase vector $w$ with $|w_d|=1$, set $p=\lambda_{\min}(K)/3$. Then $K-pww^\dagger$ is positive semidefinite because $\|w\|^2=3$.

The residual matrix divided by $1-p$ is a complex correlation matrix, with all diagonal entries one. Every such $3\times3$ matrix is a convex mixture of $vv^\dagger$ with $|v_d|=1$. To see this, factor a rank-$r$ matrix as $LL^\dagger$. At $r\ge2$, a Hermitian $r\times r$ perturbation has $r^2>3$ real degrees of freedom, so there is a nonzero $H$ with $\operatorname{diag}(LHL^\dagger)=0$. Perturb $I$ in both directions along $H$ to a positive-semidefinite boundary. The original correlation matrix is a mixture of the two lower-rank matrices obtained this way. Iteration terminates at rank one. [Li and Tam, extreme correlation matrices](https://doi.org/10.1137/S0895479892240683)

Include the designated success term to obtain $K=\sum_o p_o v_o v_o^\dagger$. The vectors $\sum_o\sqrt{p_o}(v_o)_d|o\rangle$ have the same Gram matrix as the $|u_d\rangle$. A known isometry on the qutrit and a clean ancilla maps one set to the other. Measuring $o$ now has probability $p_o$ on **every** data state. It applies exactly the diagonal unitary with entries $(v_o)_d$, including when the data is entangled with an external reference. When $K$ is singular one can instead read $j$ directly and record its phase function as a byproduct.

After any unsuccessful outcome the controller records the three phase values just applied. If their cumulative product at value $d$ is $a_d$, the next attempt targets $w_d/a_d$. Success completes $O_{\rm rel}$ exactly on the original data. An unsuccessful attempt can leave a phase that the receiver cannot undo locally, because its index $d$ depends on the unseen object. The record makes continued attempts possible on the same data. At a fixed deadline, success is exact and the incompletion flag has input-independent probability. If the data is returned immediately on that flag, its worst-case half-diamond error averaged over all outcomes is bounded by the incompletion probability.

## Finite packet cost and reference calibration

Write $x'=\epsilon k_1$, $y'=\epsilon k_2$. The qutrit matrix is a normalized Vandermonde matrix and hence

$$
\det K=\frac{64}{27}\sin^2 x'\sin^2 y'\sin^2(x'+y').
$$

Since $\operatorname{Tr}K=3$, the two largest eigenvalues have product at most $9/4$. Thus the success probability for one fresh two-packet attempt is at least $256\sin^2 x'\sin^2 y'\sin^2(x'+y')/729$. Its mean is computable without truncating either geometric distribution. Expand each $\sin^2 t=\sum_{j=-1}^1 b_j e^{2ijt}$ with $b_0=1/2$, $b_{\pm1}=-1/4$. Define $\Phi_j=[1+\bar k(1-e^{2ij\epsilon})]^{-1}$. The mean of the product of sines squared is $\sum_{i,j,l}b_i b_j b_l\Phi_{i+l}\Phi_{j+l}$.

At $G=2,\ \bar n=100,\ \epsilon=0.01$ this gives mean success at least **0.02673336 per attempt**, hence at most 74.82 packets on average and at least 95% completion by 222 packets. The estimate applies after every previous measurement record. Direct numerical averaging of $\lambda_{\min}(K)/3$ gives approximately **53.19 packets in expectation and 95% completion by 158 packets**. The checker sums through $k_1,k_2\le1500$ in floating point. Larger counts can add at most $2.52\times10^{-7}$ to the mean success probability per attempt.

More generally if $\epsilon=\kappa/\bar n$ for fixed $G>1,\kappa>0$, $\epsilon k$ converges to an exponential random variable of positive mean $\kappa(G-1)$. The continuous limit gives this product a strictly positive mean, so the expected packet count stays bounded even as $\epsilon$ shrinks. Each packet uses one $B$ contact, plus one $A$ contact if the hardware requires it. Increasing thermal occupation, resolving the count exactly and maintaining phase coherence remain physical costs. [Reproduce the gate and packet bounds](check_relative_pump_oracle.py)

If $h(x_0)$ is already known, only two values of $d$ are possible. A single ancillary qubit and one packet then give two program states of overlap magnitude $|\cos(\epsilon k)|$. The same construction guarantees success at least $(1-|\cos(\epsilon k)|)/2$ for any requested residual phase. Using $1-|\cos t|\ge\sin^2 t/2$ gives mean success at least $(1-\operatorname{Re}\Phi_1)/8$, or **0.1000960** for this example. This is at most 10.00 packets in expectation. Apply the known response-qubit correction $Z_b^{h(x_0)}$ to obtain the absolute gate $O_h|x,b\rangle=(-1)^{b h(x)}|x,b\rangle$.

For the intermediate-count receiver, the two constant objects contribute only global phases and are indistinguishable. If two particular addresses are promised to have opposite signs, a coherent superposition of routes to them gives two possible qubit phases $\pm2\epsilon k$. A count-dependent unambiguous read can identify the signs with probability $1-|\cos(2\epsilon k)|$ and otherwise try a fresh pilot. Locating such a pair in an arbitrary unknown array is a separate search problem. A calibrated anchor or the scalar two-contact discrimination experiment can also supply the missing bit. The fixed-order construction therefore needs to be included whenever the apparatus offers coherent routing and an intermediate signal-count record.

## One hidden defect in the coherently addressed pump

Consider the null $\delta_x=\pi$ at every address and the alternative $\delta_h=\pi\pm\epsilon$ at exactly one unknown address $h$. Keep the same physical two output modes for every address amplitude. A fixed-order receiver can **locate one of 64 possible defects in 217 packets** at 95% confidence without detecting a single output photon. Prepare a uniform address state $|u\rangle$, visit $B$ first and let $A$ act on the optical modes. Trace the modes out. An emitted-count sector $k$ would give the address state $|u\rangle+(e^{\pm i k\epsilon}-1)|h\rangle/\sqrt M$. Project the address onto $|u\rangle$ and its orthogonal complement. The null always gives the former outcome. On the latter outcome the address is proportional to $|h\rangle-|u\rangle/\sqrt M$ for every $k$, so measuring it returns the defect with probability $1-1/M$. The probability of that informative outcome is

$$
p_{\rm dark}=\frac{2(M-1)}{M^2}\left(1-\operatorname{Re}
\frac{1}{1+\bar k(1-e^{i\epsilon})}\right).
$$

For $G=2$, $\bar n=1000$, $\epsilon=.001$ and $M=64$, $p_{\rm dark}=0.0153962242$. Stopping at the first dark event and otherwise reporting the null after $T$ packets gives perfect null specificity and marked-location success $(1-1/M)[1-(1-p_{\rm dark})^T]$. Presence alone needs 194 packets at the same confidence. These are sufficient counts for this simple receiver.

With number-resolved intermediate access, the asymptotically optimal packet cost is $\Theta(\sqrt M)$ at fixed confidence for $\epsilon=\kappa/\bar n$, fixed $G>1$, $\kappa>0$ and sufficiently large $\bar n$. Put $s_x=0$ off the defect and $s_h=\pm1$. Then $d=b(s_x-s_{x_0})$ again takes only the three values $0,\pm1$. Apply the qutrit protocol above with $\epsilon$ replaced by $\epsilon/2$ in its program states. Its successful gate is the phase flip for differing addresses. With $b=1$ this gives the usual Grover mark up to a global phase even when $x_0$ itself is the defect. A candidate can be verified by comparing it with a different address. If Grover found the defect, that comparison always differs. The expected cost is constant per logical gate, and a fixed multiple of the **total** expected cost suffices at fixed confidence.

For the converse, compute the unknown mark bit into a work qubit with an ideal Boolean query, apply the appropriate known squeeze, then uncompute with a second query. The common pump phase and thermal state can be drawn inside the simulator. A packet with coherently controlled timing can reserve two bit calls at each possible time of the addressed contact. Thus even the switched packet can be simulated with at most four ordinary **coherent** Boolean queries. The usual unstructured-search lower bound applies. This is a query-count result for one common pair of physical modes selected through a coherent address. A parallel array illuminates $M$ independent thermal pairs in a single packet and has different search statistics. [Unstructured quantum search bound](https://arxiv.org/abs/quant-ph/9701001) · [Detection and location with distinct spectral modes](../supporting/analogue/broadband-pump-search.md)

Independent photon-count thinning has a controlled effect on number-assisted search. If each of the $k$ photons registers with probability $\xi$, the observed $\ell$ has mean $\xi\bar k$. The mean conditional variance is $\mathbb E\,\operatorname{Var}(k\mid\ell)=\bar k(1-\xi)(1+\bar k)/(1+\xi\bar k)$. Use the calibrated posterior mean $\widehat k(\ell)$ to choose the qutrit measurement. Relative to that idealized known-angle packet, the hidden centered phase generates an additional dephasing channel. Taylor expansion in $k-\widehat k$ cancels its first order. For a charge generator of norm at most two, the one-packet half-diamond difference is at most $4\epsilon^2\mathbb E\,\operatorname{Var}(k\mid\ell)$, including the observed count in the output. These errors add over a fixed total packet budget. For fixed $\xi>0$ the rescaled posterior mean has the same exponential limit as $k/\bar k$, so the idealized success per qutrit attempt stays bounded below. In particular the coherent search keeps a constant advantage over guessing when $\bar n$ is much larger than $\sqrt M(1-\xi)/\xi$. The simpler dark-outcome receiver above needs no photon-count record at any efficiency.
