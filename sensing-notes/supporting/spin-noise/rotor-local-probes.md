# Local probes, time bins and rereading a stored rotational field

Two stationary spin sensors can measure rotational noise with one encounter apiece. At the short lag used in the [linewidth proposal](../../02-open-systems/rotational-linewidth.md), even an optimal entangled pair with joint readout catches only **53.59%** of the decorrelation events that an ideal switch catches at zero false alarms. A chronological interferometer with one extra available opening, however, reproduces the entire switch while sending exactly one excitation through each held record. The distinction matters for experiments on reusable spin rotations or waveplates.

## Two stationary sensors, one available opening per record

Freeze the two directions \(\mathbf n,\mathbf m\) of an isotropic rotor a time \(\tau\) apart. Write \(t=\mathbb E[1-(\mathbf n\cdot\mathbf m)^2]=2(1-e^{-\Gamma\tau})/3\). Each held spin rotation is \(U_{\epsilon,n}=\sqrt{1-q}\,I-i\epsilon\sqrt q\,\mathbf n\cdot\sigma\), with independent private fair signs fixed for the duration of the packet. Vacuum passes with unit amplitude. A qubit wavepacket can occupy several input rails or time bins on which the same forward rotation acts as \(I_{\rm bin}\otimes U\). Arbitrary joint preparation, reference systems, placement of delays and recombination fit inside the single-opening model when one global precedence for the two openings exists. With one signal at each site the resource is two sample encounters, as for a carrier that visits both sites. Independent two-qubit noise spectroscopy already has experimental implementations. [von Lüpke et al.](https://doi.org/10.1103/PRXQuantum.1.010305)

Take the null \(t=0\). Each sensor can start with its own Bell reference. After its encounter the identity and traceless Pauli sectors give orthogonal flags. Both flags are traceless with probability \(q^2\). Conditional on that event the two spin-one records have total-angular-momentum \(0,1,2\) with probabilities \((1-t)/3,\ t/2,\ (4-t)/6\). Isotropy makes this measurement optimal for these inputs. The kick counts also determine \(q\). At \(q=1/4,\ e^{-\Gamma\tau}=0.9\), their dimensionless linewidth information per unit waiting time is \(0.01872668\). The measured switch gives \(0.02677473\) at visibility \(0.995\), and \(0.03282385\) at ideal visibility, while fitting \(q\) in both cases.

| Ideal, zero-false-alarm receiver at this lag | Probability in one packet |
|---|---:|
| Independent local Bell preparations | 0.00208333 |
| Optimal simultaneous probes, ancillas and coherent bypass | 0.00223291 |
| Optimal one-opening-per-record definite-order circuit, including adaptation between the openings | 0.00234375 |
| Balanced switch | 0.00416667 |

The ideal probabilities here concern the onset of director decorrelation. The separate linewidth information numbers include all measured outcomes. Simple path interference in which a single excitation visits either record gives no linewidth information in this model. The two diagonal arms have fixed marginal laws. Their off-diagonal amplitude contains \(\mathbb E_\epsilon U_{\epsilon,n}=\sqrt{1-q}I\) independently at both sites. A circuit that sends a spin through both records can do more.

### Optimal parallel dark probability

In unnormalized Choi coordinates let \(P\) project the two active spin-one Pauli records onto their odd spin-one sector. The null spans its orthogonal complement on the active Choi space. Rotational twirling therefore makes a compressed conclusive effect \(wP\), with signal probability \(2q^2t\,w\). For two occupied probes, a twirled input puts mass \(s\) on the input singlet and \(1-s\) on the input triplet. The latter has eigenvalue \((1-s)/3\). Writing \(T=\rho_{\rm in}^{\mathsf T}\otimes I_{\rm out}\), the constraint \(wP\preceq T\) yields
\[
 w\le\big[1/(2s)+3/(2(1-s))\big]^{-1}.
\]
Indeed \(P P_{\rm in,singlet}P=P/2\), as verified by the four-spin projector. The maximum is \(2-\sqrt3\) at \(s=1/(1+\sqrt3)\). A purification of this input and the measurement \(T^{-1/2}wPT^{-1/2}\) attain the bound.

With coherent vacuum paths the optimal probability is
\[
 q^2t\max\!\left\{4-2\sqrt3,\frac{1}{(1+2\sqrt{1-q})^2}\right\},\qquad 0<q<1 .
\]
For the derivation set \(a=\sqrt{1-q}\). Average over spin rotations, port exchange and independent vacuum phases. The input density then has eigenvalues \(s,e\) on the active singlet and triplet, \(f\) on each singly occupied polarization, and \(g\) on double vacuum, with \(s+3e+4f+g=1\). The sign-averaged scalar Choi vector at each port contains a vacuum component \(1/(\sqrt2 a)\) relative to its normalized active component. Compressing \(T\) to the active Choi coordinates shifts the odd, single-kick diagonal by \(f/(2a^2)\). In the odd spin-one multiplicity, the other diagonal is \((s+e)/2\) and the off-diagonal is \((s-e)/2\), up to the basis sign. The Schur complement is the minimum over real \(k\) of
\[
 \tfrac{s}{2}(1-k)^2+\tfrac e2(1+k)^2+\tfrac{f}{2a^2}k^2 .
\]
Maximizing over the probability simplex and interchanging this linear maximization with convex minimization gives \(\min_k\max\{(1-k)^2/2,(1+k)^2/6,k^2/(8a^2)\}\). The intersection of the decreasing parabola with the larger increasing one gives the displayed formula. Every feasible compressed effect lifts to a measurement by the polar isometry of \(T^{1/2}L\), where \(L\) appends the vacuum scalar amplitudes. Bypass first increases this optimum at \(q>1-(2-\sqrt3)/8\).

At the table's \(q\), the [two-slot causal certificate](../../02-open-systems/check_rotational_linewidth.py) gives the optimal adaptive dark effect \((9/32)P\) on the active inputs. For its bypass upper bound write the certificate's lifted \(R=P+U\): \(U\) has range in the null's bright Choi support, so a dark effect \(E\) obeys \(\operatorname{Tr}(EP)=\operatorname{Tr}(ERR^\dagger)\). The causal partial-trace inequality for \(RR^\dagger\) gives \(\operatorname{Tr}(EP)\le27/32\), hence \(p_{\rm dark}\le9q^2t/16\). This is a one-packet power statement. The [linewidth bound with retained memory](../../02-open-systems/rotational-linewidth.md) is the appropriate many-packet comparison.

### Full finite information of stationary probes

At \(q=1/4,\ t=1/15\) the stationary parallel optimum, with \(q\) supplied and coherent selectors allowed, satisfies
\[
 0.53291461<F_t^{\rm parallel}<0.53291463.
\]
This corresponds to at most \(0.02021334\) dimensionless information per unit wait. The noisy switch, even while fitting \(q\), gains **32.46%** against these stationary probes at the same finite lag.

To verify the optimum, put \(p=1-q\). The only \(t\)-dependent multiplicity blocks of the Choi process have a single changing eigenvalue. In the spin-zero and odd spin-one blocks write \(J=\operatorname{diag}(a_0,b(t))\), with the respective pairs \((4p^2,4q^2(1-t)/3)\) and \((4qp/3,2q^2t/3)\). For a twirled input let its compressed normalization block be \(T_{\rm eff}=\bigl(\begin{smallmatrix}r&h\\h^*&d\end{smallmatrix}\bigr)\). The output of its purification in this block has the same nonzero state as \(T_{\rm eff}^{1/2}JT_{\rm eff}^{1/2}\), up to a parameter-independent isometry. Solving its symmetric logarithmic derivative gives the contribution \((b'^2/b)[d-a_0|h|^2/(a_0r+bd)]\) per multiplicity. The spin-two sector contributes \(5e(2q^2/15)/(4-t)\). Twirling an optimal input with an accessible choice register preserves its information, and a purification of the averaged input supplies that register. This covers references and coherent occupation selectors. The expression is concave and homogeneous in the input occupations. The [rational verifier](check_rotor_routed_singlet.py) evaluates an attainable input with \(s=0.374251645\), \(3e=1-s\); the largest component of the gradient there bounds the entire simplex from above.

### A forward interferometer wins at longer lags

A conventional two-spin circuit can favor different outcomes. Start with a singlet. Send the first spin through \(A\). At \(B\), use a balanced path control to send either spin through the single opening, then reunite the paths. Measure singlet versus triplet and path \(+\) versus \(−\). In that order the four probabilities, grouped by spin sector, are
\[
 (1-q)^2,\quad q^2(1-t),\quad q(1-q)+q^2t,\quad q(1-q).
\]
The singlet transfers a second-wing unitary to its inverse on the first wing. For calibrated \(q\) this gives \(F_t=q^2/[(1-t)(1-q+qt)]\). At \(q=1/4,\ t=1/2\) it gives \(0.142857\), above the quoted ideal switch readout's \(0.131579\). At the short-lag point \(t=1/15\) it gives \(0.087345\) versus \(0.943792\). The two protocols can therefore reverse rank as a function of lag, even with the same two occupied passages.

**Opposite signed response on the second wing.** Suppose the same \(B\) opening provides coherent selection between the forward rotation \(B\) and its inverse \(B^\dagger\), with the same held field record. On the first branch apply \(B\) to wing 1; on the other branch apply \(B^\dagger\) to wing 2. For every \(A,B\in{\rm SU}(2)\) and singlet \(|S\rangle\), the two output vectors are
\[
 (BA\otimes I)|S\rangle,\qquad (A\otimes B^\dagger)|S\rangle=(AB\otimes I)|S\rangle.
\]
This reproduces the **complete switched Bell-input state**, including the path coherence, using one chronological \(A\) opening and one \(B\) opening with exactly one occupied encounter each. It covers the proposal's whole linewidth readout, including pulse calibration. A balanced free propagation delay alone cannot reverse an unknown three-dimensional spin Hamiltonian. The relevant hardware test is whether two available modes have calibrated opposite responses to that same field and can be selected coherently, with no retained record of the choice. Identical one-wing marginal channels under fair signs cannot diagnose this capability. The [direct two-spin check](check_rotor_routed_singlet.py) interpolates between forward and inverse responses by varying the correlation of the two possible \(B\)-pulse signs.

The inverse response also reproduces the **entire ensemble-averaged switch on arbitrary target and control inputs** for the isotropic rotor. Store the incoming target locally and use its external control to route the singlet probes. Bell-measure the stored target against the probe reference and apply the usual Pauli correction to the output probe. For \(V_0=BA,V_1=AB\), the result on any input control block \(\rho_{kl}\), including unrelated reference wires, is
\[
 \tfrac14\sum_{P\in\{I,X,Y,Z\}}\mathbb E
     [(P V_k P)\rho_{kl}(P V_l^\dagger P)]
       =\mathbb E[V_k\rho_{kl}V_l^\dagger].
\]
The right side is the switched channel. The equality uses joint invariance of the two rotations under simultaneous conjugation by each Pauli. Thus every adaptive use on independent isotropic packets admits the same replacement. The additional Bell measurement, feedforward and local memory consume receiver hardware and time while preserving both sample encounters. For a single anisotropic fixed realization the singlet-input identity still holds, while the teleportation step generally produces a Pauli-twirled channel. [Teleportation-covariant channel simulation](https://doi.org/10.1038/ncomms15043) · [All target and control matrix units checked](check_rotor_local_probes.py)

## Repeated openings at equal active dose

**Exact time-bin control.** Open the preserved \(A\) record early and late, with \(B\) between them. Use balanced coherent time bins. One branch visits early \(A\), then \(B\), then bypasses late \(A\). The other bypasses early \(A\), visits \(B\), then late \(A\). Both branches encounter \(A\) and \(B\) exactly once. If \(A\)'s director and sign persist, and the unused opening leaves the same environment record as in the other path, the two branch matrices are exactly \(U_BU_A\) and \(U_AU_B\) on every realization. The complete switch output, including any retained reference, follows. The three openings are in fixed laboratory time order. Relative to the two *logical* records this implementation still coherently reverses their occupied order. A held field that accepts arbitrarily delayed pulses already supplies this extra availability. General channels with independent environments obey different simulation bounds. [Time-correlated channels and coherent routing](https://doi.org/10.1103/PhysRevResearch.3.043147) · [General quantum-channel simulation](https://doi.org/10.1038/s41467-025-64996-6)

**Same mean dose, strict active order.** With negligible loop delay and persistent signs, set \(q=1/4\). Three encounters with the same rotation give a half-turn, since \(\sin^2(3\arcsin\sqrt q)=1\). In triple-read packets a single Bell probe passes through \(AAA\) then \(BBB\). Its changed-Bell probability is exactly \(t\). Use a deterministic four-packet schedule with one triple-read packet, one ordinary two-contact Bell-flag calibration packet and two idle packets. This costs eight total encounters and four full waiting intervals. The effective pulse strength is stationary in \(q\) at \(1/4\), so the triple-read linewidth score is orthogonal to the pulse-strength nuisance there. At the same finite lag the rate is \(0.15239646\), **4.64 times the ideal switched rate**. If \(q\) is supplied, a third of packets can be triple reads and two thirds idle, giving \(0.20319528\). The calculation holds the captured director fixed during each group of three reads and charges the full lag on idle packets. Loops, storage time and attenuation need separate measurement in an apparatus. [Rates and partially persistent sign checks](check_rotor_reentry.py)

## Live windows and the meaning of a fringe

In two live sampling windows the field is always encountered in time order. If the entire pulse realization, sign included, belongs to its encounter time, swapping otherwise identical devices gives \(U_{\rm late}U_{\rm early}\) on both branches. The order port stays dark. Alternatively, let an **oriented** live field supply \(\mathbf n\) early and \(\mathbf m\) late, and attach one persistent random sign to each physical modulator. Swapping which modulator is used early changes the two paths to
\[
 U_{\epsilon_B,m}U_{\epsilon_A,n},\qquad U_{\epsilon_A,m}U_{\epsilon_B,n}.
\]
Direct multiplication gives a dark probability \(q(1-q)[1-\mathbb E(\mathbf n\cdot\mathbf m)]\). It measures the first-rank correlation; a purely apolar director does not define that correlation. The ordinary chronological two-contact channel with independent fair signs has the same marginal action in both sign-attachment models. Its live path interference depends on which physical records persist across alternatives.

All these probabilities can arise with a classical random field. A practical control would interleave the single-opening receiver with the chronological early-\(A\), \(B\), late-\(A\) circuit, and measure the coherence of the two \(A\) openings on calibration packets. Recording individual arrival times in the signal run can itself erase the path interference. A claim about causal nonseparability requires trusted assumptions on the available operations or a suitable causal witness. [Causal witnesses](https://doi.org/10.1088/1367-2630/17/10/102001) · [Local projectors and live path checks](check_rotor_local_probes.py) · [Two-spin routing and vacuum-sector checks](check_rotor_routed_singlet.py)

