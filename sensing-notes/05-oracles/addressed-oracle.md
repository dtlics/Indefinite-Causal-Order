# Reading a Boolean phase object through a quantum switch

A sensor can supply a *working oracle* when it preserves superpositions of the settings being sensed. In the model below, two switched packets reproduce a Boolean phase object's action on arbitrary data, even when a fresh random phase corrupts one known address bit on every packet. For a hidden linear object, the two packets identify an entire \(n\)-bit label exactly. With \(d\) equally likely routes, ordinary access to the same ports requires \(\Theta(d)\) packets for the same task at fixed bounded error. The physical resource behind this result is a stable, coherently addressed pair of phase masks.

## What each sensor packet contains

An \(n\)-qubit address \(x\) selects the point on the object. A separate single-particle register has a hub \(0\) and \(d\) side modes. For each packet draw a private side mode \(J\) with known probabilities \(p_j\), a common carrier phase \(\alpha\) and a binary mask \(s\). A router \(T_J(a)=S_{0J}\exp(ia|J\rangle\langle J|)\) sends \(0\) to \(J\), sends \(J\) to \(e^{ia}0\), and fixes the remaining modes. The two ports preserve the address and act on its \(x\) block as

\[
A_x=T_J(\alpha_x),\qquad B_x=T_J(\beta_x),\qquad
\alpha_x=\alpha+\pi(s\cdot x),\qquad \beta_x=\alpha_x+\pi f(x).
\]

The unknown Boolean response \(f\) is stable while the protocol runs. Binary inner products are evaluated modulo two. The same private settings apply to both ports, every address amplitude and both orders within a packet. The physical interaction must preserve cross-address coherence. An environment that records \(x\) multiplies each cross term by the overlap of its two records. A spatial implementation of an arbitrary table can require \(2^n\) resolvable addresses, plus the router modes and coherent controls. The packet comparison holds these resources fixed on both sides and counts each encounter with a port once.

## The switched oracle and the distillation theorem

Initialize the mode in the hub. For order bit \(b=0\), visit \(B\) then \(A\), returning to the hub with phase \(e^{i\alpha_x}\). For \(b=1\), visit \(A\) then \(B\), returning with \(e^{i\beta_x}\). Both branches leave the target in precisely the same mode. On an address-response input, including one entangled with a reference, the induced gate is

\[
 e^{i\alpha} Z^s O_f,\qquad O_f|x,b\rangle=(-1)^{b f(x)}|x,b\rangle .
\]

Here \(Z^s\) acts on the index alone. Independent masks of weight at most \(w\) therefore give Kraus operators \(\sqrt{\Pr(s)}Z^s\) after the ideal oracle. This places the physical channel in the bounded-weight index-noise model of Shen and Choi. **Their oracle distillation theorem applies** under its control and independent-query assumptions. For constant \(0<\lambda\le0.16\), sufficiently large \(n\), and \(w\le\lfloor\lambda n/2\rfloor\), Corollary 14 gives one oracle within diamond-norm error \(\epsilon\) in \(O(2^{n[H_2(\lambda)+2\lambda]}\log(4/\epsilon))\) noisy calls. Here \(H_2\) is binary entropy, and each call uses one switched packet with two port encounters. Faults on the order/response qubit, loss during a query and larger index errors need their own channel models. [Shen and Choi, *Oracle Distillation*, Corollary 14](https://arxiv.org/html/2609.31596v1#A2.SS5)

## Two packets for a known noisy address bit

Assume \(s=r e_1\), where the error bit \(r\) can change on every use. Store the logical first address bit \(x_1\) in protected memory. In the first packet, supply physical address \((0,x_2,\ldots,x_n)\). In the second, supply \((1,x_2,\ldots,x_n)\). For fixed first bit \(c\), compute the response \(a_c=b[x_1=c]\) into a clean order qubit, use the switch and uncompute. Every amplitude in this packet acquires the same nuisance phase \(e^{i\alpha}(-1)^{rc}\). Its signal phase is \((-1)^{a_c f(c,x_2,\ldots,x_n)}\). Multiplying the two signal phases gives exactly \((-1)^{b f(x)}\). The ancillas reset and hidden packet settings contribute only global phases. More generally \(2^{|S|}\) fixed assignments suffice when a known set \(S\) contains all possibly noisy address positions.

For a hidden linear response \(f_u(x)=u\cdot x\), set \(b=1\), prepare a uniform address and apply this corrected query. The amplitude at \(z\) after \(n\) Hadamards is \(2^{-n}\sum_x(-1)^{(u\oplus z)\cdot x}=[u=z]\). Two packets recover the full label with unit probability. The exact correction and the chronological bounds below follow from this router model directly.

## What an ordinary quantum sensor can do

Allow either chronological order, unlimited coherent memory, superpositions over all addresses, adaptive controls, and interleaved visits to independent packets. Give each packet one single-particle use of each port. Write \(p_*=\max_j p_j\). For the lower bound, draw \(J,\alpha,r\) independently on every packet, with \(r\) fair, and compare two objects \(f_h(x)=hx_1\) for \(h=0,1\). The two ports' address-profile bits are \(r\) and \(r\oplus h\). Whichever port the sensor chooses first, the second port's entire profile has the same distribution under each hypothesis.

Strengthen the ordinary sensor by disclosing \(J,\alpha\) and the second profile immediately **after** the first visit. The second port can then be simulated for free whenever the strategy wants it. Couple the disclosed records identically across hypotheses and purify the draw using an orthogonal copy of the record. Given the record, the two possible first gates differ by a sign only on inputs with \(x_1=1\) and mode \(J\). Thus the two first-visit isometries have overlap operator

\[
 V_0^\dagger V_1=I-2\Pi_{x_1=1}\otimes\sum_j p_j|j\rangle\langle j|,
 \qquad \|I-V_0^\dagger V_1\|=2p_* .
\]

Either first-port choice gives this expression. Adaptively choosing the order puts the expressions in separate classical-control blocks. Common operations preserve overlap in a purification. At each new first visit, Cauchy–Schwarz bounds the change in overlap by \(2p_*\), even for different pre-query states entangled with all earlier records. A strategy using at most \(N\) packets consequently has final pure-state overlap of magnitude at least \(1-2Np_*\). Success \(1-\delta\) on the balanced pair requires overlap at most \(2\sqrt{\delta(1-\delta)}\) by binary state discrimination. For \(0\le\delta<1/2\), an ordinary protocol therefore needs at least

\[
 \boxed{\left\lceil\frac{1-2\sqrt{\delta(1-\delta)}}{2p_*}\right\rceil\text{ packets}.}
\]

A learner for every \(u\) must solve this pair. A protocol that produces a functioning \(O_f\) with half-diamond error at most \(\delta\) must also solve it, by applying it at \(x_1=1\) to a response \(|+\rangle\) and measuring \(X\). The argument charges just the hardest index bit.

**An ordinary upper bound.** Guess the most probable side \(k\). For either fixed-address slice above, let \(a\) be its required response and use a protected branch bit \(\ell=1-a\). For \(\ell=0\) send the hub through \(A\), and for \(\ell=1\) send \(k\). Coherently test the single predicate “\(\ell=0\) and output \(k\), or \(\ell=1\) and output hub.” It equals \([J=k]\) on both branches, so it reveals only the hit. On a hit, pass the output through \(B\) and reset the mode with a controlled swap. For \(a=0\) the amplitude is \(e^{i\alpha_x}\) and for \(a=1\) it is \(e^{i\beta_x}\), precisely the required slice up to its common phase.

On a miss, prepare a protected mode in \(k\). If \(\ell=0\), swap the first output \(J\) into this memory, then send \(k\) through \(B\). If \(\ell=1\), retain \(k\) in memory, change the first output \(k\) to the hub, send it through \(B\), then swap the returned \(J\) into memory. Both branches end with mode \(k\), memory \(J\) and phase one. This garbage is identical for all addresses. The data survives, so the same slice can be retried on a fresh packet. Two hits complete the oracle in \(2/p_*\) packets on average. At a deadline \(N\ge2\), its abort probability is \((1-p_*)^N+Np_*(1-p_*)^{N-1}\). For uniform routes this proves \(O(d)\) at fixed confidence, matching the lower bound's scale.

**A cheaper ordinary learner for the linear label.** An ordinary \(A\)-then-\(B\) hub query at uniform \(x\), followed by Hadamards, returns \(u\oplus r e_1\). This reads the other \(n-1\) bits exactly. Fix the physical address \(x=e_1\) for subsequent attempts, prepare a response \(|+\rangle\), and use the guessed-route protocol until its first hit. An \(X\) measurement then reads \(u_1\) exactly. Guessing the single missing bit if time expires gives worst-case error \((1-p_*)^L/2\) for \(1+L\) total packets.

| Uniform routes | Required success | Switched packets, exact | Ordinary lower bound | Ordinary sufficient for linear label | Ordinary sufficient for functioning oracle |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 95% | 2 | 19 | 148 | 302 |
| 256 | \(2/3\) | 2 | 8 | 105 | 586 |

The oracle budget counts an unfinished protocol as a failure. The lower bound allows the ordinary sensor to use any strategy in the specified model. The results concern one-particle packets with independently refreshed private routes. Establishing the wall-clock advantage in hardware requires measuring the time and loss of a coherently addressed implementation.

## A baseline that removes the separation

Set \(s=0\), giving all addresses the same offset. Ordinary \(A\) then \(B\) on the hub already applies \((-1)^{f(x)}\) to every address in one packet, up to \(e^{i\alpha}\). This alone suffices to recover the linear label in one query. When a calibrated address \(x_0\) has a known response, route the inactive response branch to \(x_0\), keep the logical address in protected memory and uncompute after the packet. A known correction on the control gives the full \(O_f\). At the other extreme, independent uniform offsets at every address erase all cross-address coherences on averaging. The structured mask is what permits distillation and simultaneously hides an informative bit from ordinary access.

The accompanying standard-library Python check enumerates all 256 truth tables on three address bits, verifies the two-slice and Fourier output identities, checks the chronological hit and miss including their final modes, evaluates the genie overlap for two route distributions, and reproduces both rows of the table using exact arithmetic. [Run the finite checks](check_addressed_oracle.py)
