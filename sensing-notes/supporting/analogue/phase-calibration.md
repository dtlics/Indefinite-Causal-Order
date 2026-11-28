# Which phase errors matter in a broadband partner-loss search?

A physical mask may rotate the signal and partner by \(\theta_a,\theta_b\) rather than exactly \(\pi,\pi\). The **sum** of the two errors controls false signals from pair creation. Opposite phase errors cancel from the no-loss fringe, even when many bright pairs share the mask. At 64 frequency bands, a calibrated sum error of \(0.0075\pi\) per selected pair still allows a 90%-correct switched search in 2,189 specimens, below an ordinary endpoint lower bound of 2,330. At \(0.01\pi\) the same conservative construction takes 2,611. This crossing concerns a particular acquisition bound. [Main location problem](../../03-models/locating-partner-loss.md)

## Exact fringe for one miscalibrated pair

Start two modes in equal independent thermal states of mean \(n\). Apply a known squeezer with \(h=\sinh^2r\), then attenuate \(a\) by power loss \(\ell\). Switch this process with the single contact \(B=\exp[i(\theta_a N_a+\theta_b N_b)]\). Set \(\delta=\theta_a+\theta_b\) modulo \(2\pi\). With final minus initial phase as the sign convention, the order coherence is

\[
\begin{aligned}
D_0&=1+h[(n+1)^2(1-e^{i\delta})+n^2(1-e^{-i\delta})],\\
D_\ell&=D_0+\ell(1-e^{-i\theta_a})
  [n+h((n+1)^2e^{i\delta}-n^2)],\\
\chi_0&=1/D_0,\qquad \chi_\ell=1/D_\ell.
\end{aligned}
\]

One derivation uses Fock input occupations \(i,j\). The squeezer changes both numbers by the same integer \(g\), which may be negative. Given \(i+g\) photons, the number lost from \(a\) is binomial with probability \(\ell\) per photon. The expected phase for this history is \(e^{i\delta g}f^{i+g}\), with \(f=1-\ell+\ell e^{-i\theta_a}\). The thermal sum over \(i\) with weight \(f^i\) replaces its thermal ratio \(q=n/(1+n)\) by \(qf\) and contributes a normalization factor \((1-q)/(1-qf)\). For input means \(n_a,n_b\), the pair-change generator evaluated at \(z\) is

\[
\mathbb E[z^g]=
\{1+h[(1+n_a)(1+n_b)(1-z)+n_an_b(1-z^{-1})]\}^{-1}.
\]

For example, derive this identity by weighting the initial \(a\)-mode by \(z^{-N_a}\). Its complex thermal ratio becomes \(q_a/z\). The squeezed \(a\) marginal has mean \(n_a'+h(1+n_a'+n_b)\), with \(n_a'=(q_a/z)/(1-q_a/z)\); its ordinary thermal number generator at \(z\) gives the displayed result after normalization. Analytic continuation from a neighborhood of one gives the characteristic function on the unit circle. Use \(z=f e^{i\delta}\), with the tilted mean belonging to \(qf\), and simplify to obtain \(D_\ell\). The accompanying verifier also sums independent Fock transition amplitudes directly.

At \(\delta=0\), the healthy fringe is exactly one at every input temperature and gain. Only \(D_\ell=1+\ell m(1-e^{-i\theta_a})\) remains, \(m=n+(2n+1)h\). A mask \(0.97\pi,1.03\pi\), for example, gives the correct healthy null and nearly the ideal loss signal. A two-cavity parity experiment reported these approximate phases for one joint mapping. The reported values have finite precision and refer to a particular pair; they do not establish zero sum error across a broadband device. [Wang et al., Supplement Fig. S8](https://arxiv.org/pdf/1601.05505#page=14)

## Multiple bands and a finite calibration tolerance

For \(w\) independent selected bands with the same phase error, rotate the readout quadrature to the measured phase of \(\chi_0^w\). For calibrated instrumental visibility \(v\), the dark probabilities conditional on survival are

\[
t_0=\tfrac12(1-v|\chi_0|^w),\qquad
t_1=\tfrac12[1-v|\chi_0|^w\operatorname{Re}(\chi_\ell/\chi_0)] .
\]

Known individual phases can likewise be corrected for each mask by adding their arguments. The accumulated magnitude loss persists. In fact
\[
\log|\chi_0|=-\tfrac12\left[h((n+1)^2+n^2)+h^2(2n+1)^2\right]\delta^2+O(\delta^4).
\]
At fixed temperature and squeezing, maintaining constant healthy visibility over \(w\) selected bands requires their common sum error to be \(O(w^{-1/2})\) near zero. Entirely unknown drift requires a separate calibration or noise model.

Use \(K=64,\ w=32,\ n=1,\ \cosh(2r)=2,\ \ell=.04,\ v=.90,\ \eta=.80\). Choose each balanced mask independently and uniformly, then do maximum likelihood with the actual calibrated dark probabilities above. The following are sufficient numbers of masks for at least 90% success at every true location, including all erased attempts. For the common error rows each of \(\theta_a,\theta_b\) differs from \(\pi\) by \(\delta/2\).

| Summed error \(\delta\) | Healthy fringe magnitude before visibility | Conditional dark, healthy mask | Conditional dark, affected mask | Sufficient specimens |
|---|---:|---:|---:|---:|
| Zero, exact phases | 1 | .05000 | .12500 | 1,682 |
| Zero, opposite errors \(\mp .03\pi\) | 1 | .05000 | .12488 | 1,686 |
| \(0.005\pi\) | .98143 | .05836 | .13190 | 1,903 |
| \(0.0075\pi\) | .95874 | .06857 | .14035 | 2,189 |
| \(0.010\pi\) | .92789 | .08245 | .15182 | 2,611 |
| \(0.030\pi\) | .51584 | .26787 | .30548 | 17,911 |

For the certificate, let \(W_x\) be the three-output dark/bright/erased column specified by \(t_x,\eta\). Given inclusion bit \(x\) of the true band, a rival has the same bit with probability \(s=(K/2-1)/(K-1)\). Rows are independent. The random-coding proof in the main note uses concavity after conditioning on the whole true word and output. It therefore remains valid for dependent rival columns by replacing the uniform rival expectation with its conditional expectation. With \(b=1/(1+\rho)\), the worst-location error is at most \((K-1)^\rho Z^M\), where

\[
Z=\tfrac12\sum_{x,y} W_x(y)^b
    [sW_x(y)^b+(1-s)W_{1-x}(y)^b]^\rho .
\]

Use \(\rho=.75\) throughout. The ordinary comparator receives all final modes from an error-free receiver and retains its 2,330-specimen lower bound. The stronger 992-specimen ideal-mask construction uses an explicit deterministic code; the numbers here allow the likelihood to vary with the physical phase error. This analysis isolates phase setting and assumes that other loss, mode conversion and readout visibility are accurately modeled for a full packet. [Reproduce the calibration calculation](check_phase_calibration.py) · [Fixed ideal-mask decoder](frequency-loss-decoder.md)
