# Choosing an optical delay after the first route measurement

A receiver that learns whether it reached the right rail before it commits to a delay can wait only on successful trials. For a fresh router with $d$ equally likely rails, the relevant time per successful interval is then $t+d t_c$, where $t_c$ is the fixed acquisition cost per initiated pair. The following bound applies to all ordinary one-photon receivers, including those that use a partial indication of the rail, interleave pairs, and keep quantum memory. It shows how closely a simple heralded receiver approaches the best possible rate. [Fixed-delay model and spectroscopy examples](../01-waveforms/phase-diffusion.md)

## A causal model for choosing the delay

Each pair has a fresh hidden rail $j$, shared by its two cells, and a private uniform circular phase. At either opening the cell applies $S_j\exp(i xP_j)$ with its own phase $x$, where $P_j=|j\rangle\langle j|$ and $S_j$ swaps the hub and rail $j$. A receiver chooses which named cell to visit first. It may then choose a classical lag $t$ using observations made since that visit. Given the first phase and the chosen lag, the increment has the prescribed law, independent of the private offset and of other pairs. Its first circular moment in the orientation A to B is $z_\theta(t)$. In the reverse orientation the increment has conjugate moment. A physical system offering both orientations must supply this conditional response, for example by allowing access to a suitable held record. Chronological sampling of a running field directly supplies only its forward orientation. There is one encounter per cell. No phase or route pilot is supplied before the first input.

The time charged is the sum of the lags plus $t_c$ for every initiated pair, including discarded pairs. It is serial acquisition time. Parallel devices could give a different elapsed time. The detector has arbitrary reference rails and external memory, with at most one photon on an encounter.

To simulate a pair, draw $j$ privately and start a counter in $|0\rangle$. At the first visit coherently add $h=1$ to the counter if the incoming photon occupies $P_j$, and add $h=0$ otherwise. Apply the swap and return the output. At the second visit the lag has already been chosen. Attach an environment vector $e_h$ to the stored counter, then add the second incoming side occupation $k$ to the counter and apply the second swap. Discard the counter and environment. The final counter holds $n=h+k\in\{0,1,2\}$. Histories with unequal $n$ lose coherence, just as they do after averaging the common uniform phase. For fixed $n$, the phase in a history is $nx+k\delta$ for chronological increment $\delta$. Two histories contribute the factor $\mathbb E\exp[i(k-k')\delta]$. Choose $e_0=|0\rangle$ and $\langle 0|e_1\rangle=\xi$, where $\xi=\bar z$ when the second phase minus the first has moment $z$, and $\xi=z$ in the reverse orientation. Since $k-k'=-(h-h')$ at fixed $n$, these are exactly the required inner products. The construction reproduces the conditional probabilities and quantum states for every intervening instrument. It never reveals a phase from a future visit.

## An information bound with branch-dependent waiting

Take a scalar parameter direction, indicated by a dot. At any regular point with $|\xi|<1$ use

$$
e_1=\xi|0\rangle+\sqrt{1-|\xi|^2}\,e^{i\gamma}|1\rangle,\qquad
\dot\gamma=-\frac{\operatorname{Im}(\bar\xi\dot\xi)}{1-|\xi|^2}.
$$

This choice gives $\langle e_1|\dot e_1\rangle=0$ and $\|\dot e_1\|^2=g_\theta(t)=|\dot z_\theta(t)|^2/(1-|z_\theta(t)|^2)$. The same $g$ applies in either chronology. A zero lag with parameter-independent increment is assigned $g=0$. A noiseless phase of unknown drift at positive lag requires a separate bound.

For the controlled isometry $V$ attaching this environment, $V^\dagger\dot V=0$ and $\dot V^\dagger\dot V=g_\theta(t)|1\rangle\langle1|$ on the stored first-visit counter. Purify the receiver's instruments, retaining their classical records. Lag selection is a parameter-independent operation on those records. In the norm of the total derivative, a cross term from two visits vanishes when the later differentiated isometry is contracted with its undifferentiated copy. Later operations preserve the inner product. This works for any interleaving, with visits to different pairs controlled by classical records. Four times this derivative norm bounds the output quantum Fisher information.

Let $r_i$ be the conditional probability weight of $h_i=1$ in the actual branch state just before the lag-dependent isometry. A partial rail observation can change $r_i$ all the way to one. Summing over branches instead gives $\mathbb E\sum_i r_i\le\mathbb E[N]/d$ for $N$ initiated pairs. Indeed, the first input of each newly initiated pair is independent of its private rail, and $\sum_j P_j/d\preceq I/d$. Intervening instruments act outside this pair's stored counter and preserve its marginal when their outcomes are summed. Aborted trials can be completed with a dummy zero-lag visit. Thus

$$
 F_{\rm ord}\le 4\,\mathbb E\sum_i r_i g_\theta(t_i)
 \le 4T\sup_{t\ge0}\frac{g_\theta(t)}{d t_c+t},\qquad
 T=\mathbb E\sum_i(t_c+t_i).
$$

The last step uses $r_i\le1$ and $d t_c\,\mathbb E\sum_i r_i\le t_c\,\mathbb E N$. The inequality depends on the physical tangent $\dot z$, so it transforms as Fisher information under reparameterization. It applies in any scalar direction of a multiparameter model. For two finite alternatives on a scalar path with a common budget $T$ throughout, the Bures angle is bounded by $\sqrt T\int\sqrt{\sup_t g_\theta(t)/(d t_c+t)}\,d\theta$. Equal-prior success $p>1/2$ requires angle at least $\arcsin(2p-1)$.

## Attainable rates for diffusion and drift

The ordinary guessed-rail circuit produces a sign-independent success flag at its first visit. A hit has probability $1/d$ and gives the actual differential-phase gate on a stored qubit at the second visit. On a miss the circuit preserves the logical input. Choose lag $t$ on hits and zero on misses. The mean time per hit is $d t_c+t$. The switch obtains the same gate on every hub-input pair and pays $t_c+t$. These rates concern independently refreshed acquisitions and ideal readout. [Ordinary herald and its failure branch](../03-models/passive-router.md)

For $z=e^{-Dt+i\omega t}$ with $D>0$, let $G(t)=t^2/(e^{2Dt}-1)$ and $W(t)=t^2 e^{-2Dt}$. For the linewidth $D$ at known drift, the switched one-control information is $G(t)$, attained by measuring along the equatorial fringe. The ordinary asymptotic rate lies between $\sup_t G(t)/(d t_c+t)$ and four times that value. The switched readout attains $\sup_t G(t)/(t_c+t)$. For the frequency $\omega$ at known linewidth, quadrature readout gives $W(t)$. Its heralded ordinary rate is $\sup_t W(t)/(d t_c+t)$, while the converse is $4\sup_t G(t)/(d t_c+t)$. Their ratio is at most $4e$. To see this for any overhead $A\ge0$, split at $t_*=1/(2D)$. Below $t_*$, $G(t)/(A+t)\le t_*^2/(A+t_*)=eW(t_*)/(A+t_*)$. Above $t_*$, $G(t)\le W(t)/(1-e^{-1})$. The switched quadrature readout attains $\sup_t W(t)/(t_c+t)$.

With $t_c=0$ the herald can reproduce the switched hub-input readout at the same charged waiting time, using $d$ attempts per success on average. With fixed $t_c>0$ and fixed $D>0$, the optimal ordinary rate is of order $1/d$ for either scalar parameter as $d$ increases, and the exhibited switched rates stay positive. A persistently correlated common phase, a pilot of the private rail, or multiple photons at an opening changes the model. Source reset, storage, losses and access to the two phase records must be included in a laboratory time comparison.
