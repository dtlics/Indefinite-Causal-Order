# A scalar phase array with a quadratic search advantage

A single carrier and two time-dependent scalar phase arrays suffice to locate a reversed response among \(M\) addresses. Coherently following two trajectories takes \(O(\sqrt M)\) fresh packets. If the receiver must choose a first site classically and finish each packet before starting the next, the optimal scaling is \(\Theta(M)\). The ordinary bound allows coherent illumination of every address, forward or adjoint visits, intermediate measurements, and arbitrary quantum memory. The internal optical mode can be one-dimensional. [General four-link model and finite bounds](push-pull-search-converse.md)

## Phase settings and physical access

Let \(s_j=1\) except at the unknown location \(m\), where \(s_m=-1\), and let \(S_m|j\rangle=s_j|j\rangle\). For each packet draw independent hidden ternary phases \(x_j,y_j,z\) uniformly from \(\{1,\omega,\omega^2\}\), with \(\omega=e^{2\pi i/3}\). The piston \(z\) is common across the aperture. An independent scalar drive \(u\) is common across the packet, with \(\mathbb E(\sin u\cos u)=0\) and \(q=\mathbb E\sin^2 u\in(0,1)\). Apply these scalar multipliers to address \(j\).

| Site | Early window | Late window |
|---|---|---|
| \(A\) | \(x_j\) | \(z\bar y_j e^{-iu s_j}\) |
| \(B\) | \(y_j\) | \(z\bar x_j e^{iu s_j}\) |

The templates, piston and drive have to be shared by the two trajectories and refreshed privately between packets. One occupied site visit acts once on one carrier, possibly in superposition over addresses. Both ordinary visits can fit in the same window. If the apparatus supplies adjoints, they conjugate the scalar at the **current external time**. A private clock-bit flip after each forward contact can represent the two desired early-to-late switch histories. Inverting such a clock-advancing device at the early input would instead use the late adjoint. That extra port has a different access model. A bypass consumes its position in a classically chosen site order.

The scalar profiles commute within a fixed time. The signal comes from comparing \(A_E\to B_L\) with \(B_E\to A_L\). An ordinary two-arm interferometer wired to follow both trajectories coherently has the same access as the switched receiver. The resource separation concerns the allowed trajectories and fresh single-carrier exposures. A calibrated camera, copies of the same packet, or simultaneous bright reference beams are stronger resources.

## Why the trajectory flag restores the phase oracle

At a fixed address the two route amplitudes are \(z e^{iu s_j}\) and \(z e^{-iu s_j}\). A balanced recombination gives \(z\cos u\, I\) or \(iz\sin u\, S_m\) on the address, including when it is entangled with other registers. The output port flags which operation occurred. Retry idle packets, then apply a Grover diffusion after each marked packet. For \(u=0.7\cos\phi\) with independent uniform \(\phi\), \(q=0.21657244\). At \(M=1024\), 25 successful marks within 157 attempts give at least **97.029%** success. At \(M=4096\), 50 marks within 289 attempts give at least **97.171%**. A different physical drive taking the two values \(\pm\arcsin\sqrt{2/3}\) with unobserved independent fair signs gives \(q=2/3\). At this strength 45 attempts give **95.606%** success at 1,024 sites, and 86 attempts give **96.149%** at 4,096.

## What can survive a fixed order

Take \(A\) first. Expand the receiver in its choices of time, address and polarity, leaving all its memory operations coherent. Each occupied contact contributes \(+1\) or \(-1\) to the exponent of exactly one indexed phase \(x_j\) or \(y_j\). Averaging independent ternary masks separates sectors by the indexed exponents modulo three. With at most two contacts, each nonzero integer exponent is \(\pm1\) or \(\pm2\), so its support survives this reduction. Any sector with nonzero indexed charge exposes at most two locations. It agrees exactly with the null channel for every mark outside that fixed set, even between distinct histories within the sector.

Zero indexed charge requires the same indexed mask twice with opposite exponents, or a complete bypass. In \(A\)-first order the only occupied histories are \(A_{E,j}\to B_{L,j}\) at the same location with both polarities forward or both adjoint. The piston charges \(+1,-1,0\) separate these from each other and from the bypass. For either occupied sector the indexed phases cancel around any intermediate memory map. If \(L\) denotes the resulting receiver amplitude with the scalar drive omitted, its marked amplitude is

\[
z^{\pm1}(\cos u\,I\ \pm i\sin u\,S_m^{\rm out})L.
\]

The last physical address rails are orthogonal at this cut. Subsequent known controls can recombine them. Averaging the drive kills the cross term, giving \((1-q)\Phi_0+q\,\mathrm{Ad}(S_m^{\rm out})\Phi_0\), with \(\Phi_0(\rho)=L\rho L^\dagger\). Swapping the site names reverses the drive sign and gives the same conclusion for \(B\)-first.

For completeness, use the null isometry \(V\) with all hidden sector labels retained. Let \(E_m\) project onto the exposed sectors containing \(m\), and \(F_m\) onto output address \(m\) in the two zero-index-charge sectors. The marked channel completely positively dominates the subchannel with amplitude \((I-E_m-2qF_m)V\). On unaffected exposed sectors it agrees exactly. On each coherent sector the omitted Kraus contribution is \(q(1-q)(I-S_m^{\rm out})\Phi_0(\rho)(I-S_m^{\rm out})\). Complete positivity preserves this comparison when tensoring external memory and composing independent completed packets. The null-versus-subchannel squared-distance increase, summed over all marks, is at most \(\max\{2,q/(1-q)\}\) per packet because \(\sum_m E_m\le2I\) and \(\sum_m F_m\le I\) on disjoint sectors. The endpoint bound at uniform error \(\delta\) is therefore

\[
N\ge\frac{M[\sqrt{1-1/M}-\sqrt\delta]_+^2}{\max\{2,q/(1-q)\}}.
\]

At 95% success both drives require **309** completed packets for 1,024 locations and **1,235** for 4,096. There is a matching elementary linear-time strategy. Compare each disjoint pair of addresses on the single forward route by sending their balanced superposition and measuring its orthogonal difference. Only the pair with one reversed address can flag, with probability \(q\) in a trial. Test that pair's first endpoint against any third address to identify the mark. Repeating each test \(r\) times gives worst-case success at least \([1-(1-q)^r]^2\). If \(M\) is odd, report the unpaired location when the sweep gives no flag. For the sinusoidal drive \(r=16\) suffices for 95%. The bounds count single-carrier packets. Absorbed energy depends on occupancy and losses.

One can also interleave unfinished packets if each port has one named invocation per time window. The private projection in the [interleaved proof](push-pull-search-converse.md) becomes particularly simple: in the zero-charge sector project the hidden drive function onto \(e^{\pm iu}\). This keeps the null amplitude and maps \(e^{\mp iu}\) at the marked address to \((1-2q)e^{\pm iu}\), since \(\mathbb E e^{2iu}=1-2q\). At the first late port an active visit to \(m\) can be deleted early since its indexed mask cannot cancel at the remaining port. This costs at most one more unit of summed progress per packet; the private projections on all completed histories give a positive remainder after tracing out the flags. The resulting denominator is \(1+\max\{2,q/(1-q)\}\), giving **206** and **823** interleaved packets at the respective sizes. Unlimited revisits to a stored phase mask would change this timing model.

## Binary pixels and a common ternary piston

The indexed pixel settings can even be independent binary signs. In a zero indexed-charge sector modulo two, two occupied contacts use the same mask and address. For \(A\)-first this again requires \(A_E\to B_L\). Opposite choices of the first polarity now give identical binary early phases. The second polarity sets the piston charge and the sign of the drive. Thus every history within that coherent sector still has the displayed common factor. The argument for all other sectors and for \(B\)-first is unchanged.

Four-wise independent unbiased signs over the \(2M\) indexed pixels already reproduce the fully independent model. Every ket–bra term from a single packet contains at most four indexed mask factors. For example, evaluate a random cubic polynomial over \(\mathrm{GF}(2^r)\) at \(2M\) distinct points, \(r=\lceil\log_2(2M)\rceil\), and use a fixed nonzero binary linear functional of each value as the sign bit. Vandermonde interpolation gives independent uniform values at any four distinct points. At 1,024 addresses this implementation takes 44 fresh seed bits and one independently sampled piston trit per packet, alongside the physical drive. It still needs 2,048 addressed pixel settings and the two late conjugate patterns.

The common piston protects the comparison when coherent adjoints are available. If \(z\) is fixed and known, a fixed-order receiver superposes the all-forward and all-adjoint versions of \(A_E\to B_L\). Their opposite drive phases give the same heralded mark after compensating the known piston. A hidden binary piston also satisfies \(z=\bar z\) on every shot and lets the same construction through. The ternary piston erases this coherence. [Scalar charge, search and counterexample checks](check_scalar_push_pull.py)

The sign of a binary drive \(u=\pm u_0\) must also be private. If a pickup reveals it before the contacts, select forward polarity on positive shots and adjoint polarity on negative ones on the same fixed route. Up to a common piston the resulting oracle multiplies the exceptional site by the same known phase \(e^{-2iu_0}\) every time. Ordinary phase-adjusted amplitude amplification can then recover square-root search scaling. [Høyer, arbitrary phases in quantum amplitude amplification](https://doi.org/10.1103/PhysRevA.62.052304)
