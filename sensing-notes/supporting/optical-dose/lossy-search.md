# How much light must a sparse optical search absorb?

Consider \(K\) calibrated optical pixels. An ordinary pixel has complex forward transmission amplitude \(t_0\). One unknown pixel has amplitude \(t_1\ne t_0\). Write \(p_i=1-|t_i|^2>0\) for its single-pass absorption probability. **At fixed positive absorption and fixed contrast, finding the pixel costs order \(K\) absorbed photons**, even with a coherent address, a lossless bypass and a quantum memory. An ordinary feedback interferometer achieves that scaling. If the material parameters vary with \(K\), the crossover depends on

\[
x=\frac{Kp_0p_1}{|t_1-t_0|^2}.
\]

At fixed confidence and sufficiently large \(K\), the optimal worst-case expected dose over the uniform image and all one-defect images is \(\Theta(x+\sqrt{x})\). The same scaling holds under the one-defect promise alone for one-photon passes. An ordinary receiver attains it even when it chooses one classical pixel address at a time. These are dose bounds. A long, narrowband interrogation can make its acquisition time substantial. [Numerical checks](check_lossy_search.py) · [Multipass binary sensing](multipass.md)

## Forward access and the lower bound

Each pass through the sample is a passive pure-loss channel with fresh vacuum environment modes. A photon entering pixel \(i\) emerges in mode \(i\) with amplitude \(t\), or enters an inaccessible, pixel-specific loss mode with amplitude \(\sqrt{1-|t|^2}\). The receiver can monitor total absorption, retain arbitrary ancillas and coherently send a fraction of a photon around the sample on any pass. Every photon absorbed by every pixel contributes to the dose. A sample switch with a known gate fits this model by routing the gate before or after a single sample encounter. For a switch of two independent copies of the same image, keep the order flag through the block and permute the two purification environments conditionally at its end. This pairs the loss records by physical copy; the product of the two filters below commutes with the permutation. These statements require independent forward encounters and exclude access to a coherent return from the loss ports.

Let \(D_0\) be the expected absorbed dose on the uniform reference image, and let \(\bar D_1\) average it over the \(K\) possible defect positions. Suppose the average probability of identifying a defect correctly is at least \(1-\delta\). Define \(d=1-1/K\) and \([u]_+=\max(u,0)\). Then

\[
D_0\ \ge\ x[\sqrt d-\sqrt\delta]_+^2.
\tag{1}
\]

To see the dependence on \(K\), purify the uniform experiment to a unit vector \(X\). For defect \(j\), track an unnormalized vector \(Y_j\) obtained by multiplying the amplitude of each photon lost at pixel \(j\) by \(c\). With \(|c|<1\), this is a valid instrument branch. Its accessible state is a positive substate of the actual defect output. Known controls act isometrically on both vectors. For a one-photon encounter, set

\[
a=1-\bar t_0t_1,\quad b=\sqrt{p_0p_1},\quad
c=b/\bar a,\quad z=\bar t_0t_1+bc,\quad v=1-p_1(1-|c|^2).
\]

The optimized \(c\) exists because \(|a|^2-b^2=|t_1-t_0|^2>0\). If \(P_j\) projects onto the incident sample mode at pixel \(j\), the change in \(\|X-Y_j\|^2\) is

\[
2\operatorname{Re}[(1-z)\langle P_jX,P_jY_j\rangle]-(1-v)\|P_jY_j\|^2
\le \frac{|1-z|^2}{1-v}\|P_jX\|^2
=\frac{|t_1-t_0|^2}{p_1}\|P_jX\|^2 .
\]

Summing over pixels and passes counts the reference incident photons, \(D_0/p_0\), including repeated visits. At the end let \(M_j\) denote the measurement effect for guessing \(j\). The stacked vectors \((\sqrt{I-M_j}\,X)_j\) and \((\sqrt{I-M_j}\,Y_j)_j\) have norms at least \(\sqrt{K-1}\) and at most \(\sqrt{K\delta}\), respectively. Their squared distance is bounded above by \(\sum_j\|X-Y_j\|^2\). The triangle inequality gives (1).

For arbitrary bosonic probes in a pass, the overlap operator on \(n\) incident photons in pixel \(j\) is \(z^n\), and the squared norm of the retained branch is \(v^n\). Cauchy–Schwarz gives \(|z|^2\le v\) and

\[
\frac{|1-z^n|^2}{1-v^n}\le
n\,\frac{|1-z|^2}{1-v}\quad(n\ge1).
\]

This follows by expanding \(1-z^n\) as a geometric sum. The same proof therefore counts mean photon number for number-indefinite inputs.

The small-\(x\) bound follows from a different choice of the phase of the loss purification. Choose \(|c|=1\) so that \(\kappa=|1-z|=|a|-b\le |t_1-t_0|\). These alternate purifications now have unit norm. Telescoping their overlaps and using \(|1-z^n|\le n\kappa\) bounds the overlap change in one pass by \(\kappa\sqrt{\langle n_j\rangle_0\langle n_j\rangle_j}\). The final average overlap modulus is at most \(1/\sqrt K+\sqrt\delta\), by applying each binary test \(M_j,I-M_j\). Cauchy–Schwarz over the pixels and passes gives

\[
\sqrt{D_0\bar D_1}
\ \ge\ \frac{\sqrt{Kp_0p_1}}{\kappa}[1-K^{-1/2}-\sqrt\delta]_+
\ \ge\ \sqrt{x}\,[1-K^{-1/2}-\sqrt\delta]_+ .
\tag{2}
\]

**If the uniform image is outside the promise**, (1) by itself bounds a reference cost. With at most one photon exposed per encounter, truncate after \(L\) actual absorptions. Under the marked ensemble the error increases by at most \(\bar D_1/L\), while the reference dose is at most \(L\). Applying (1) to the truncated strategy gives, for every positive integer \(L\),

\[
\bar D_1\ge L\left[\big[\sqrt d-\sqrt{L/x}\big]_+^2-\delta\right]_+.
\tag{3}
\]

Taking \(L\) proportional to \(x\) proves the promised-only linear bound for fixed material parameters. For a two-copy switched block, truncating at block boundaries permits one extra absorption in the cap, so replace \(L/x\) by \((L+1)/x\) in (3). This uses only the completed block's total loss. Equations (1) and (2) also apply to unrestricted multiphoton passes. Equation (3) uses a bounded number of photons per completed interrogation so the cap has a bounded overshoot.

For the corresponding \(\sqrt{x}\) bound under the defect promise, compare every ordered pair of distinct positions \(j,k\), gauging the loss phases independently at the two changed pixels as in (2). Write \(D_{jh}\) for dose at \(h\) when \(j\) is marked, \(H=K^{-1}\sum_jD_{jj}\) and \(M=K^{-1}\sum_j\sum_{k\ne j}D_{jk}\). The mean final overlap modulus is at most \(\sqrt\delta+\sqrt{\delta/(K-1)}\): test whether the receiver guessed \(j\), and sum all off-diagonal confusion probabilities, which total at most \(K\delta\). The two changed pixels contribute at most \(\kappa(\sqrt{D_{jj}D_{kj}}+\sqrt{D_{jk}D_{kk}})/\sqrt{p_0p_1}\) per ordered pair. Summing those square roots and using \(2\sqrt{HM}\le H+M\) yields

\[
\bar D_1\ge\frac{\sqrt{(K-1)p_0p_1}}{\kappa}
\left[1-\sqrt\delta-\sqrt{\delta/(K-1)}\right]_+
\ge\sqrt{d x}\left[1-\sqrt\delta-\sqrt{\delta/(K-1)}\right]_+ .
\]

This lower bound holds for arbitrary bosonic inputs. Together with (3) for large \(x\), it gives the full \(\Theta(x+\sqrt x)\) under the marked-only promise for bounded-size interrogations.

## An ordinary interferometer meets both regimes

Give all pixels the same lossless feedback coupler with complex return amplitude \(w\), \(|w|<1\). A narrowband input sees through amplitude \(R(t)=(t-\bar w)/(1-wt)\) and sample absorption \(P(t)=(1-|w|^2)(1-|t|^2)/|1-wt|^2\). These follow by summing the directly reflected field and successive returns \((1-|w|^2)t\sum_{h\ge0}(wt)^h\). The construction needs matched propagation, externally controlled coupling and a stable sample over the pulse and ring-down. [Yariv, optical ring transfer equations](https://authors.library.caltech.edu/records/paeff-sst41)

Illuminate the uniform spatial mode with one photon. Project the emerging light off that mode, then detect the pixel coordinate. This is the sparse-defect receiver of Kent and Wallace applied to the feedback-modified transmissions. Writing \(R_i=R(t_i)\), the probability of a dark-port click is \(q=d|R_1-R_0|^2/K\). Given a click, the normalized field is proportional to \(|j\rangle-K^{-1}\sum_i|i\rangle\), so the returned coordinate is correct with probability \(d\). The mean absorbed dose until the first click equals the per-shot mean absorption divided by \(q\). [Kent and Wallace, §II](https://arxiv.org/pdf/quant-ph/0102118)

Explicitly, the dose is

\[
D(w)=\frac{(K-1)p_0|1-wt_1|^2+p_1|1-wt_0|^2}
{d(1-|w|^2)|t_1-t_0|^2}.
\]

Minimizing over the stable return amplitude gives

\[
\boxed{D_{\rm ring}=\frac{x+\sqrt{x^2+4d\,x}}{2d}} .
\tag{4}
\]

For the minimization, write the numerator as \(A-2\operatorname{Re}(wB)+C|w|^2\), where \(A=(K-1)p_0+p_1,\ B=(K-1)p_0t_1+p_1t_0,\ C=(K-1)p_0|t_1|^2+p_1|t_0|^2\). The least quotient by \(1-|w|^2\) is the positive root \(\lambda\) of \((A-\lambda)(C+\lambda)=|B|^2\), attained at \(w=\bar B/(C+\lambda)\). Substituting \(A-C=Kp_0p_1\) and \(AC-|B|^2=(K-1)p_0p_1|t_1-t_0|^2\) gives (4).

The run-until-click version assumes a defect exists. To recognize the uniform image, stop after \(\lceil\log(1/\epsilon)/q\rceil\) independent photons and report it if the detector has stayed dark. This gives marked success at least \(d(1-\epsilon)\), zero false positives in the ideal uniform image, and expected reference absorption at most \((\log(1/\epsilon)+q)D_{\rm ring}/d\). A finite sufficiently narrow wave packet approaches (4) since \(|wt_i|<1\). The exact formula is a monochromatic limit. Loss in the external couplers, finite coherence time and wavefront mismatch can affect feasibility and dark counts.

**A local receiver achieves the same order.** Choose a pixel uniformly at random on each trial. With probability amplitude \(\sqrt\alpha\) put the photon through that pixel's ring, with amplitude \(\sqrt{1-\alpha}\) in a lossless bypass. Project onto the state orthogonal to the nominal surviving field \((\sqrt\alpha R_0,\sqrt{1-\alpha})\). A nominal address cannot produce the click. At the marked address the unconditional click probability is \(q_1=\alpha(1-\alpha)|R_1-R_0|^2/(1-\alpha+\alpha |R_0|^2)\). On repeating to the first click, the pixel label is exact. Using the feedback from (4) gives expected marked dose

\[
dD_{\rm ring}\left(1+\frac{\alpha |R_0|^2}{1-\alpha}\right)
\]

which tends to \(dD_{\rm ring}\) as \(\alpha\) tends to zero. At \(\alpha=1/2\) it is at most \(2dD_{\rm ring}\). A fixed trial cap as above bounds time and controls the uniform-image cost. Reducing \(\alpha\) costs incident photons and acquisition time.

Weak coherent light also suffices. A coherent input pulse of mean photon number \(\mu\) produces a coherent field at the local dark port. Its click probability is zero at a nominal address and \(1-e^{-\mu q_1}\) at the defect. Its expected sample absorption per trial is \(\mu\) times the single-photon value. Hence the local dose above is multiplied by \(\mu q_1/(1-e^{-\mu q_1})\), tending to one for weak pulses. This ideal comparison requires phase stability and a detector that resolves a true click against the dark background.

For \(K=1{,}024\), nominal intensity transmission 0.90 and defect transmission 0.80, both with zero phase, (1) gives **3,248.14** reference absorptions at 90% marked success. Under the one-defect promise, (3) with \(L=1{,}194\) gives **289.55** expected absorptions at the same confidence. The optimized uniform-address interferometer uses **6,964.97** expected marked absorptions at \(1-1/K\) success. These counts grow linearly in \(K\) at fixed transmissions.

## Relation to noisy search and interaction-free measurements

For a \(\pi\)-phase mark with uniform absorption \(p\), \(x=Kp^2/[4(1-p)]\). At small \(p\), (4) scales as \(p\sqrt K+Kp^2\). The familiar near-transparent Grover example and its \(p\sqrt K\) survival threshold were already analyzed by Massar, Mitchison and Pironio. The noisy-oracle result of Rosmanis bounds query count under flagged dephasing or depolarization. Here the dose calculation permits coherent bypass, unequal transmission amplitudes and explicit accounting of internal passes. The experimental serial ring array of Nakamura and colleagues considered trap and vacancy identification with transparent alternatives. [Massar, Mitchison and Pironio, §VII](https://arxiv.org/pdf/quant-ph/0102116) · [Rosmanis](https://arxiv.org/abs/2309.14944) · [Nakamura et al.](https://doi.org/10.1038/s41598-023-35035-5)
