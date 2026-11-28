# How much light may escape between the squeezers?

At intensity gain \(G=2\) and a mean of 1,000 incident thermal idler photons, **0.1% interstage loss still permits a 95% chirality decision in 109 independent packets** if light escaping in the two orders occupies the same modes. This example distinguishes pump phase differences \(\pi\pm 0.001\) rad with equal priors. If escaped light perfectly records the route, the same receiver and majority rule take **267 packets**. The ideal link’s common-phase and thermal-input restrictions are essential to the conventional comparison. [Basic pump-phase test](../../03-models/pump-phase-chirality.md) · [Chronological signal and idler access](squeezer-seed-bound.md)

## Which light carries a record of the order?

Let \(S_\phi=\exp[r(e^{i\phi}a^\dagger b^\dagger-e^{-i\phi}ab)]\), \(G=\cosh^2r\), and \(v=G-1\). Mode \(a\) is initially vacuum and mode \(b\) has thermal occupation \(N\). Both routes traverse one squeezer at phase \(\Phi\) and one at \(\Phi+\delta\). An independent uniform \(\Phi\) can be drawn each packet. Between squeezers the two modes experience vacuum beam-splitter loss with equal **power** transmission \(\eta\). Let \(\kappa_a,\kappa_b\in[0,1]\) be the real, phase-calibrated one-photon wavepacket overlaps for light escaping from each mode on the two routes. The signal and idler dumps are independent of each other. Equal measured transmission on the two routes does not specify either overlap. A dump in a different spatial or temporal mode can record the route even if unobserved.

At exactly opposite pump phases \(\delta=\pi\), the ideal cascades undo each other. With common escape modes \((\kappa_a=\kappa_b=1)\), the exact reduced order coherence is

\[
 V_\pi=\frac{1}{[1+2v(1-\eta)][1+2(1+N)v(1-\eta)]}.
\]

Thus fixed interstage loss drives the visibility to zero as \(N\) grows, even in a shared dump. With **only idler loss** into a common dump, evaluation of the same overlap gives \(V_\pi^{-1}=1+2v(1-\eta_b)+2vG(N+1)(1-\sqrt{\eta_b})^2\). An idler loss of order \(N^{-1/2}\) can then retain finite inverse-point visibility. The two cases call for separate measurements of signal and idler transmission.

When the excitations in both dumps perfectly distinguish the routes, only histories with **no escaped photons** can interfere. If the signal and idler transmissions are \(\eta_a,\eta_b\), this event has probability \(1/[C+N(C-\eta_b)]\), with \(C=1+v(1-\eta_a\eta_b)\). Given incident idler number \(k\), the first squeezer adds a negative-binomial number of pairs with generating function \([1+v(1-z)]^{-k-1}\). Evaluate at \(z=\eta_a\eta_b\), multiply by \(\eta_b^k\), and average over \(k\). The no-loss amplitude also reweights the signal state. Its interference can be smaller than its probability. With \(G=2,N=1000,\eta=0.999\), an average of 3.002 photons escape after the first squeezer. The exact opposite-pump visibilities are **0.332446** for common and **0.249688** for distinguishable escape modes.

## Number-resolved interference and the large-occupation limit

Write \(X_m\) for the signed off-diagonal weight in the order control when the outgoing idler count is \(m\), normalized so its sum is the control coherence. In an ideal link its phase is \(2(m+1)\arg[G+v e^{i\delta}]\). For a lossy link an exact small-matrix computation also gives all \(X_m\). Purify the thermal input using a vacuum two-mode squeezer of mean pair number \(N\). In each route \(h\) build its Bogoliubov matrix, acting on the column of positive-charge annihilation and negative-charge creation operators, and denote its right blocks by \(B_h,D_h\). Set \(Z_h=B_hD_h^{-1}\) and \(c_h=1/\det D_h\). The resulting state has pair-creation matrix \(Z_h\) and vacuum amplitude \(c_h\). Tracing two such pair states with an idler number weight yields

\[
 X(z)=\sum_{m\ge0}X_m z^m=\frac{c_1^*c_0}{\det[I-Z_1^\dagger Z_0\operatorname{diag}(z,1,1)]}.
\]

The two extra negative-charge modes are the vacuum dumps that span the idler’s route-dependent escaped wavepackets. Only one column depends on \(z\), so \(X(z)=1/(C_0-C_1z)\) and \(X_m=(C_1/C_0)^m/C_0\). Setting \(z=1,\delta=\pi\) and inserting common equal-transmission beam splitters gives the visibility above. Conjugate pump offsets give equal number populations and conjugate \(X_m\). Number counting and a control \(Y\) readout therefore distinguish the hypotheses with trace distance \(\sum_m|\Im X_m|\) on the **idler and control**. The control alone gives \(|\Im X(1)|\). The greater information available from retaining the signal or measuring the escaped light is outside this calculation.

For fixed \(G\), put \(1-\eta=\lambda/N\), \(\delta=\pi+\theta/N\), and \(x=m/N\). The limiting density of signed weights is

\[
 N X_{\lfloor Nx\rfloor}\longrightarrow e^{-(A+iB)x},\quad
 A=1+\lambda[\,v(1+\kappa_a)+G(1-\kappa_b)\,],\qquad B=2v\theta.
\]

The two terms in the attenuation coefficient have opposite overlap dependences. After the first squeezer, the signal stimulated by the thermal seed has opposite signs on the two routes at \(\delta=\pi\), while the transmitted seed in the idler has the same sign. A common signal dump can distinguish those displacements. A common idler dump preserves interference between the coincident fields.

To obtain the limit, the inverse generating function is affine in both \(z\) and \(N\) separately. For the latter fact, fix an incident idler number \(k\) and insert the same counting variable. The vacuum matrix element is \(f(z)\) and the \(k\)-idler diagonal element is \(f(z)h(z)^k\). The coherent-state kernel on this one input mode is a Gaussian proportional to \(\exp[h(z)\bar w w']\), since charge conservation excludes linear and same-charge quadratic terms. Averaging the geometric thermal weights gives \(X(z)^{-1}=[1+N(1-h(z))]/f(z)\). At an ideal inverse the coefficient of \(N\) is \(1-z\). Its first pump-phase derivative at \(z=1\) is \(2iv\) by the ideal count phase. Its first derivative in loss is \(v(1+\kappa_a)+G(1-\kappa_b)\). In an inverse cascade the one-loss operators referred back to the input are \(\sqrt G\,a\pm\sqrt v\,b^\dagger\) and \(\sqrt G\,b\pm\sqrt v\,a^\dagger\). Adding their overlap-weighted ket–bra contributions to the no-loss attenuation gives that coefficient. Higher terms vanish after scaling by \(N\). Inserting \(z=e^{-s/N}\) gives the Laplace transform \(1/(A+s+iB)\). The geometric coefficients then give the displayed density, including at fixed \(x\).

For \(B\ne0\), the limiting idler-plus-control trace distance is

\[
 \int_0^\infty e^{-Ax}|\sin Bx|\,dx
 =\frac{|B|}{A^2+B^2}\coth\!\left(\frac{\pi A}{2|B|}\right).
\]

## Finite counts and detection loss

All rows use \(G=2\), \(N=1000\), \(\eta=0.999\). Here \(\epsilon=\theta/N\) is the magnitude of the physical pump offset. Percentages are equal-prior one-packet success probabilities.

| \(\theta\) | Escape modes | Control alone | Control + ideal idler count | Control + 30%-efficient idler count |
|---:|---|---:|---:|---:|
| 1.0 | Common | 57.6755% | 57.8129% | 57.8096% |
| 1.0 | Distinguishable | 55.0030% | 55.0217% | 55.0210% |
| 1.5 | Common | 58.3236% | 59.0689% | 59.0521% |
| 1.5 | Distinguishable | 56.0040% | 56.1887% | 56.1831% |

After the two squeezers, tracing out either optical mode following any trace-preserving detector loss leaves the control alone unchanged. For a registered idler count with efficiency \(d\), replace \(z\) in \(X(z)\) by \(1-d+dz\). For fixed \(d>0\) and large \(N\), the detected count divided by \(dN\) still resolves \(x\), which explains the small effect of 30% efficiency in this example. Imperfect order-control readout is a separate loss of contrast. At \(\theta=1\), reporting the sign of \(\Im X_m\) times the control outcome yields one symmetric binary decision per packet. Majority gives 95.004% at 109 packets with a common dump, and 95.020% at 267 with distinct dumps. These are achieved packet counts for this decision rule. The companion vacuum-signal lower bound of 208 chronological packets assumes a fresh unreferenced pump phase and forbids coherent storage of the incident thermal idler before the first squeezer. Ordinary SU(1,1) interferometers have independent analyses of internal and external loss and experimental demonstrations of downstream detection-loss tolerance. [Chronological access comparison](squeezer-seed-bound.md) · [Marino, Corzo Trejo and Lett](https://www.nist.gov/publications/effect-losses-performance-su11-interferometer) · [Manceau et al.](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.119.223604)

[Gaussian, direct Fock and finite-decision checks](check_squeezer_path_loss.py)
