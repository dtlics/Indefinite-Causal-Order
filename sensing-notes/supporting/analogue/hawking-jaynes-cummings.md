# Measuring the sign of a weak Hawking-pair correlation with two swaps

A qubit passing first through the signal mode and then the partner mode can read the sign of their pair amplitude. For an ideal phase-referenced squeezed vacuum with amplitude \(\lambda=0.20\), the receiver succeeds with probability **0.691969**. The best measurement allowed by quantum mechanics succeeds with probability **0.692308**. The receiver uses two resonant interactions, one qubit pulse and one energy measurement. Every pair is counted. [Main correlation-sign model](../../03-models/hawking-correlation-sign.md)

The two equally likely hypotheses are

\[
|\psi_s\rangle=\sqrt{1-\lambda^2}\sum_{n=0}^{\infty}(s\lambda)^n|n,n\rangle,
\qquad s=\pm1,\quad 0\leq\lambda=\tanh r<1 .
\]

Here \(\langle ab\rangle_s=s\lambda/(1-\lambda^2)\). The overlap between the hypotheses is \((1-\lambda^2)/(1+\lambda^2)\), so their Helstrom success probability is \(P_*=\tfrac12+\lambda/(1+\lambda^2)\). This benchmark applies to a pure pair of specified modes with a known phase axis. A common unknown phase averaged uniformly makes the two hypotheses identical. The controlled qubit pulse supplies a phase reference relative to the mode couplings.

## A pulse sequence for one mobile qubit

Prepare the qubit in \(|g\rangle\). Apply the Jaynes–Cummings unitary \(U_c(\theta)=\exp[-i\theta(c\sigma_++c^\dagger\sigma_-)]\) first with \(c=a,\theta=\pi/2\). Flip the qubit with \(X\) and apply \(U_b(\pi/4)\). Measure the qubit energy. Assign \(g\) to \(s=+1\) and \(e\) to \(s=-1\).

For the normalized single-rail pair \((|00\rangle+s\lambda|11\rangle)/\sqrt{1+\lambda^2}\), the first contact and flip empty \(a\) and leave the qubit and \(b\) proportional to \(|e,0\rangle-is\lambda|g,1\rangle\). The second contact interferes these paths. The excitation probability is \((1-s\lambda)^2/[2(1+\lambda^2)]\), which gives the exact single-rail Helstrom success \(P_*\). At \(\lambda=1\) these **single-rail** alternatives are orthogonal and the readout is perfect. Resonant qubit–resonator swaps and two-mode oscillator control have an experimental precedent in circuit QED. [Wang et al., *Physical Review Letters* (2011)](https://doi.org/10.1103/PhysRevLett.106.060401)

## Full squeezed pair

Only inputs \(|m,m\rangle\) and \(|m+1,m+1\rangle\) contribute to the same final excited state \(|e,m,m\rangle\). Their respective transition amplitudes are

\[
\cos(\pi\sqrt m/2)\cos(\pi\sqrt{m+1}/4),\qquad
-\sin(\pi\sqrt{m+1}/2)\sin(\pi\sqrt{m+1}/4).
\]

The diagonal probabilities cancel on taking the difference between signs. The interference terms give

\[
P_{\rm JC}=\tfrac12+\lambda(1-\lambda^2)\sum_{m\ge0}\lambda^{2m}f_m,\qquad
f_m=\cos(\pi\sqrt m/2)\sin^2(\pi\sqrt{m+1}/2).
\]

Since \(f_0=1,\ f_1=0,\ |f_m|\leq1\), the terms from \(m=2\) onward contribute at most \(\lambda^5\) in magnitude. The leading expression \(\tfrac12+\lambda(1-\lambda^2)\) falls short of \(P_*\) by \(\lambda^5/(1+\lambda^2)\). Thus \(0\leq P_*-P_{\rm JC}\leq 2\lambda^5\). Higher occupancies change the rotation angle by \(\sqrt m\), which matters at stronger squeezing. For example, at \(\lambda=0.70\) the same receiver gives \(0.837572\) against \(P_*=0.969799\).

The verifier evolves the normalized input through both finite-dimensional unitaries. It retains input occupations \(0\) through \(L\) and an extra output level for photon emission. The trace distance between full and truncated pure inputs is \(\lambda^{L+1}\), bounding the success-probability error. Independently, truncating the analytic sum just before \(m=L\) bounds its omitted contribution by \(\lambda^{2L+1}\). All six reported test settings have a state-truncation bound below \(10^{-12}\). Run **python check_hawking_jaynes_cummings.py** from this directory with Python 3. [Numerical verifier](check_hawking_jaynes_cummings.py)
