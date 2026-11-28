# Sensing an alternating current among three Zeeman levels

A two-route probe distinguishes the sign of an alternating probability current in a spin-one triplet whose magnetic axis points in an unknown direction. With 95% pair survival, 95% fringe visibility and a drive-phase error of up to 10°, the switch succeeds with **58.6219%** probability. Every ideal chronological two-contact receiver succeeds with **at most 57.4400%**, even with an external phase reference, arbitrary initial spin polarization, entangled memory and adaptive exposure timing. This is a one-pair theoretical result. [Alternating-current model](ac-jump-current.md) · [Reproducible certificate](../supporting/response/check_spin_current_axis.py)

## Physical sample and comparisons

The ring's levels are the magnetic eigenstates \(m=-1,0,+1\) on the same isotropically distributed axis \(\mathbf n\) during both contacts. Each window ends with a native \(120^\circ\) spin rotation about \(\mathbf n\). The sample jumps from \(m\) to its next or previous level in cyclic order at rates \([s\pm hb\cos(\Omega t+\phi)]/2\), with equal prior weights on \(h=\pm1\). Each transition leaves a bond-specific reservoir record that the receiver cannot read. Successive windows sample independent jumps. The switch uses both stored contacts in superposed orders, with matching reservoir records across the two routes. The ordinary receiver can send any quantum system in the spin-one port through each contact and apply arbitrary controls between them. One uncalibrated contact gives exactly zero information about \(h\).

Set \(b/s=0.80\) and cap total exposure per attempt at \(sT=0.60\). The switch spends half the exposure at each of two opposed drive extrema. For window half-width \(\alpha=\Omega T/4\), the worst phase error \(\phi_{\max}\) gives decision contrast

\[
D_{\rm sw}=2e^{-5sT/4}\sin\!\left[\frac{\sqrt3 bT}{4}\operatorname{sinc}(\alpha)\cos\phi_{\max}\right].
\]

With total survival \(\eta\) and independent visibility \(V\), success is \((1+\eta V D_{\rm sw})/2\), counting an erased attempt as a fair guess. The ordinary upper bound even allows choices of the waveform sign and area achievable with an ideal square wave. The examples with different window widths therefore use the same conservative bound.

| Receiver | Window half-width | Phase error | Survival × visibility | Success |
|---|---:|---:|---:|---:|
| Any chronological receiver | adaptive | known | ideal | ≤57.4400% |
| Switch | 30° | ±20° | 1 | 58.7590% |
| Switch | 30° | ±20° | 0.95 × 0.95 | 57.9051% |
| Switch | 10° | ±10° | 0.95 × 0.95 | 58.6220% |
| Switch | 10° | ±10° | 0.90 × 0.90 | 57.7383% |

The comparison charges exposure and two opaque contacts. A tighter timing test also charges one complete modulation period of elapsed time. Set \(sT_{\rm period}=0.60\) and place windows of length \(s\tau=0.20\) on opposite extrema, with known phase. At 95% pair survival and 95% visibility the switch gives **56.2589%**. The common dual below bounds every ideal ordinary choice of two windows within that period by **56.1776%**. [Timing calculation](../supporting/response/check_spin_current_axis.py)

## Why the chronological bound survives an adaptive clock

Write \(x_i=s|W_i|\), \(a_i=e^{-x_i}\), and \(d_i=p_i(1)-p_i(2)\) for the difference of net-jump probabilities modulo three under \(h=+1\). Define \(Q\) as the native clock channel and \(E_k\) as the channel that measures the magnetic level and shifts it by \(k\). The window channel consists of a no-jump term \(a_iQ\) and a population term \(\sum_k[p_i(k)-a_i\delta_{k0}]E_k\). Flipping the physical axis interchanges \(E_1,E_{-1}\). Thus a uniform-axis average cancels every signed term composed of population channels alone, including the one-contact signal. The two-contact Choi difference has exactly two terms,

\[
\Delta=a_1d_2\,G_R+d_1a_2\,G_L,\quad
G_R=\mathbb E_{\mathbf n}[J_Q\otimes(J_{E_1}-J_{E_{-1}})],\qquad G_L=\operatorname{SWAP}(G_R).
\]

Here SWAP exchanges the first and second channels. The two coefficients have individual magnitudes below \(0.190\) and their absolute sum is below \(0.226\). For the first bound use \(|d_i|\le(2/\sqrt3)e^{-3x_i/2}\sin(cx_i)\), \(c=\sqrt3 b/(2s)\), which increases up to \(x_i=0.60\). For the second use concavity of \(e^{-x/2}\sin(cx)\) on \([0,0.60]\). At fixed \(x=x_1+x_2\) the resulting sum bound is \((4/\sqrt3)e^{-5x/4}\sin(cx/2)\), increasing in the allowed range.

These inequalities enclose all schedules in an octagon. For each vertex \(v\) the fixture supplies a matrix \(Y_v\) satisfying \(Y_v\succeq\pm\Delta_v\). All vertices share one preceding-stage matrix \(Z\) satisfying \(Z\otimes I\succeq\operatorname{Tr}_{B_{\rm out}}Y_v\) and \(2(0.1488)I\succeq\operatorname{Tr}_{A_{\rm out}} Z\). For each classical timing record use the convex combination of its vertex bounds. The first-stage instrument sums to a trace-preserving process across those records, so the same \(Z\) bounds their total decision contrast by 0.1488. This includes arbitrary quantum memory and does not charge the ordinary circuit for detection loss. The verifier integrates degree-six polynomials on the sphere exactly and proves all matrix inequalities with integer residuals. [Verifier](../supporting/response/check_spin_current_axis.py) · [Integer dual fixture](../supporting/response/spin-current-axis-dual.npz)

For the single-period comparison the same fixture also bounds decision contrast by \(0.7568(|a_1d_2|+|d_1a_2|)_{\max}\). Put \(\nu=\pi/0.60,\ k=\sqrt3(0.80)/(2\nu)\) and \(u=(x_1+x_2)/2,\ v=|x_1-x_2|/2\). The integrated sinusoid over a window of length \(x_i\) bounds the argument of the jump sine by \(k\sin(\nu x_i)\). Using \(\sin z\le z\) and adding the two terms bounds their absolute sum by \((4k/\sqrt3)e^{-5u/2}\sin(\nu u)\). Indeed the even term contains \(\cosh(v/2)\cos(\nu v)\le1\) and the remaining term is nonpositive. Replacing \(\sin(\nu u)\) by its tangent at \(\pi/3\) and maximizing in \(u\) gives an ordinary contrast cap of \(0.7568(8/25)\exp[-3/2+3\sqrt3/(2\pi)]\). The two switched windows achieve ideal contrast \(2e^{-1/2}\sin[9/(25\pi)]\).

## Experimental scope

The model calls for an incoherent ring containing the double-quantum \(+1\leftrightarrow-1\) transition. Magnetic and mechanical driving of the three spin-one NV levels provides a physical precedent for accessing this transition. A quantitative realization still needs equal forward rates around that ring, controlled reverse rates, the native clock, and coherent routing through the two captured interactions. A laboratory that can resolve the magnetic levels or watch the emitted transitions gains a stronger ordinary measurement. Persistent orientation across many packets also permits calibration. The certificate concerns resolved transitions among magnetic levels and classically programmed timing. A coherent collective shift, a probe that controls the jump times in superposition, and direct event readout each define a different experiment. [Mechanical spin control](https://doi.org/10.1103/PhysRevLett.111.227602) · [Direct transition counting](ac-jump-current.md)
