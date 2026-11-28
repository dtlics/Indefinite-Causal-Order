# How much can the ordinary receiver recover by changing the dwell?

This appendix to [Parity-changing events in a spin ring](../../02-open-systems/parity-changing-events.md) grants the ordinary instrument a full terminal spin string, arbitrary classical choices of the next dwell, and no minimum dwell. At eight spins, polarization \(1/2\), and per-bond event rate ten times the total single-spin event rate, even the ordinary instrument with both rates available for local design and the bond rate supplied to its estimator has at most \(0.000734010/\gamma\) Fisher information per unit dwell about \(\gamma\). A switched parity readout with 90% visibility and 80% flagged survival attains \(0.386302/\gamma\) at one fixed dwell. Short ordinary dwells do reveal kinetics. Their finite contribution can be bounded and, at weak polarization, recovered to the correct order from two simple statistics.

## Likelihood and resources

Take \(K\ge5\) spins on a ring. Each site undergoes independent Poisson flips at rate \(a=\gamma/K\), and each nearest-neighbor bond flips both endpoints at rate \(\kappa\). A fresh inaccessible initial sign at each site has mean \(\beta\), with \(0<|\beta|<1\). The ordinary one-window data consist of the string \(Y\) after a chosen dwell \(t\). In the mandatory-port interface in the main note, all allowed one-visit definite-order observations can be simulated from that string and parameter-independent randomness or quantum processing. This includes reading the entire terminal string coherently. The initial polarization is taken as calibrated.

The Walsh moment for sites \(A\) is
\[
{\mathbb E}\prod_{i\in A}Y_i=\beta^{|A|}\exp[-2t(a|A|+\kappa|\partial A|)],
\]
where \(\partial A\) comprises ring bonds that cross \(A\). Ordinary terminal parity alone gives \(F_p(t)=4t^2\beta^{2K}/(e^{4\gamma t}-\beta^{2K})\). The switched readout compares the two orderings of the parity phase and the same update. With independent flagged survival \(\eta\) and visibility \(v\), it gives \(F_s(t)=4\eta t^2v^2/(e^{4\gamma t}-v^2)\). All information below is local in \(\gamma\), per fresh specimen or per elapsed dwell as indicated.

## An upper bound uniform in dwell

Write \(b=\beta e^{-2at}\) and \(z=e^{-2\kappa t}\). Each bond multiplier equals \(+1\) with probability \(z\) and otherwise is an independent fair sign. Reveal these choices to a hypothetical observer, after the dwell was selected. The bonds marked fair form a graph. Their products randomize the spin string uniformly inside each connected component conditional on its parity. Because independent site signs have mean \(b\), component parities are independent with means \(b^{|C|}\). If \(\kappa\) is known, revealing the flags can only increase information. There are on average \(Kz^2(1-z)^{m-1}\) components of size \(m<K\). A connected graph has probability \(P_c=(1-z)^K+Kz(1-z)^{K-1}\), because zero or one cuts leave the ring connected. With \(h_m=b^{2m}/(1-b^{2m})\),
\[
F_{\rm known}(t)\le 4t^2\left[P_c h_K+
\frac{z^2}{K}\sum_{m=1}^{K-1}m^2(1-z)^{m-1}h_m\right].
\]
In particular \(F_{\rm known}\le F_p+4t^2z^2 A/K\), where \(s=\beta^2\) and \(A=s(1+s)/(1-s)^4\).

Unknown \(\kappa\) allows a stronger upper bound, valid also for mixtures of dwells. Write \(T_i\) for flipping output bit \(i\) and \(\Delta_i=T_i-I\). In the common parameter direction \(D=\partial_\gamma-(2K)^{-1}\partial_\kappa\), commutation of all generators and \(T_iT_{i+1}-I=\Delta_i+\Delta_{i+1}+\Delta_i\Delta_{i+1}\) give the exact derivative
\[
D P_t=-\frac{t}{2K}\sum_i\Delta_i\Delta_{i+1}P_t .
\]
For a fixed graph, apply this same linear expression to its conditional output law and keep the graph probabilities fixed at their nominal values. Averaging the resulting signed derivatives gives \(DP_t\). Positivity of every nominal output makes them admissible local tangents. Cauchy–Schwarz therefore bounds the directional Fisher information by its conditional graph average. Freezing these probabilities in the tangent is consequential because disclosing changing flag probabilities would leak information about \(\kappa\).

For component \(C\), write \(w_C\) for the likelihood ratio for toggling its parity minus one. It has zero mean and variance \(u_{|C|}=4h_{|C|}\). On an interior bond the second difference gives \(-2w_C\) times the nominal probability, and on a crossing bond it gives \(w_Cw_{C'}\) times that probability. Independence makes distinct centered products orthogonal. If \(l_C\) counts interior bonds and \(n_{CC'}\) counts bonds joining components, the conditional information is exactly
\[
\frac{t^2}{K^2}\left[\sum_C l_C^2 u_{|C|}+
\frac14\sum_{C<C'} n_{CC'}^2 u_{|C|}u_{|C'|}\right].
\]
The connected case gives \(F_p\). For a disconnected ring \(l_C=|C|-1\) and \(n_{CC'}\le2\). At a specified bond the probability of adjacent components of given ordered lengths \(m,n\) is at most \(z^2\). For \(m+n<K\) it requires three cuts and \(m+n-2\) fair interior bonds. For \(m+n=K\) only two cuts are distinct. The remaining graph average is thus at most \(t^2 z^2/K\) times
\(\sum_{m\ge2}(m-1)^2u_m+\tfrac12(\sum_{m\ge1}u_m)^2\). Substituting \(u_m\le4s^m/(1-s)\) gives
\[
F_D(t)\le F_p(t)+\frac{4t^2 e^{-4\kappa t}}K B,\qquad
B=\frac{s^2(3+s)}{(1-s)^4}.
\]

For a multi-specimen experiment, efficient information about \(\gamma\) with unknown \(\kappa\) is the minimum directional information over slopes multiplying \(\partial_\kappa\). The same choice \(D\) bounds the entire adaptive schedule, even when the best slope of an individual dwell changes. The conditional Fisher chain rule sums expected contributions. At fixed expected dwell budget or fixed specimen budget,
\[
\frac{F_{\rm eff}}{\mathbb E[\sum_j t_j]}
 \le \sup_{t>0} \frac{F_p(t)}t+\frac{B}{eK\kappa},\qquad
\frac{F_{\rm eff}}{\mathbb E[N]}
 \le \sup_{t>0} F_p(t)+\frac{B}{e^2K\kappa^2}.
\]
The corresponding known-\(\kappa\) bounds use \(A\). Both follow by maximizing \(t^d e^{-4\kappa t}\), for \(d=1,2\). With a per-attempt dead time \(h>0\), the correction to the parity-only rate is bounded by the smaller of \(B/(eK\kappa)\) and \(B/(he^2K\kappa^2)\). Fresh independent specimens and finite expected resource use are assumed throughout.

As \(\kappa\to\infty\), ordinary parity attains the limiting optima of both bounds. It follows that if \(\kappa\) can be arbitrarily large, the worst-case local optimum over optimized schedules is exactly the corresponding parity-only optimum. The same value is attainable without adapting to \(\kappa\). For amplitude squared \(u=\beta^{2K}\) and \(x=4\gamma t\), the rate optimum solves \((1-x)e^x=u\), \(0<x<1\), and the per-specimen optimum solves \((2-x)e^x=2u\), \(1<x<2\). This limiting statement fixes \(K,\beta,\gamma\); the finite-\(\kappa\) correction can exceed the parity signal.

## A simple attainable ordinary measurement

For each output string compute the mean spin and the mean of the \(K\) neighboring spin products. Their expectations are \(m=bz^2,\ q=b^2z^2\). These determine both rates at a single dwell through \(a=\log(\beta m/q)/(2t)\) and \(\kappa=\log(q/m^2)/(4t)\). If \(\beta\) is uncalibrated, a second dwell determines \(a\) from the slope of \(\log|q/m|\).

Let \(m_j=b^jz^2\) and \(\Sigma\) be \(K\) times the per-specimen covariance matrix of the two recorded means. Counting overlaps on the ring gives
\[
\Sigma_{11}=1+2q-3m^2,\quad \Sigma_{12}=2m+2m_3-4mq,\quad
\Sigma_{22}=1+2m^2+2m_4-5q^2.
\]
Inverting the sample means on many independent specimens and applying the delta method gives attainable asymptotic information \(4t^2/[K(\Sigma_{11}/m^2+\Sigma_{22}/q^2-2\Sigma_{12}/(mq))]\) about \(\gamma\). At fixed \(K,t,\gamma,\kappa\), this is \(4t^2\beta^4e^{-8(a+\kappa)t}/K+O(\beta^6)\) as \(\beta\to0\). A dwell \(1/[8(a+\kappa)]\) therefore recovers a leading rate \(\beta^4/[2eK(a+\kappa)]\). At fast pair kinetics the extra ordinary contribution to the upper bound has the same polarization, ring-size and rate dependence. An advantage estimated solely from fixed-time global parity can therefore overstate the actual separation.

## Finite all-dwell certificate

For \(K=8,\ \beta=1/2,\ \kappa=10\gamma\), the compact analytic bounds above give ordinary unknown-\(\kappa\) optima at most \(0.00295774/\gamma\) per unit dwell and \(0.000110668/\gamma^2\) per specimen. At \(\eta=.80,\ v=.90\) the switched optima are \(0.386413/\gamma\) and \(0.1003835/\gamma^2\), respectively. These optima use separately chosen dwells.

For a sharper per-time result, the [rational all-dwell certificate](check_optimized_lag.py) inverts all 256 Walsh coefficients with interval arithmetic. Along any fixed parameter direction \(D'\), the probability law and the signed derivative \(D'P_t/t\) both evolve by the same positive convolution. Hence \(F_{D'}(t)/t^2\) decreases, bounding an entire interval from its left endpoint. A geometric grid and analytic endpoint tails enclose the optimized known-\(\kappa\) rate in \([0.00072674,0.00073401]/\gamma\) and the unknown-\(\kappa\) rate in \([0.00021748,0.000219665]/\gamma\). The latter uses a single common tangent for the upper bound and an attainable one-dwell profiled likelihood for the lower bound. Already at \(\gamma t=1/8\) the switched readout gives \(0.386302/\gamma\), over 526 times the upper bound with \(\kappa\) supplied and over 1,758 times the bound with \(\kappa\) inferred.

The [component and moment checker](check_variable_dwell.py) independently enumerates graph components and all output strings at six finite points. It verifies the generator tangent, component-count formulas, moment covariance and ordinary Fisher bounds. Both scripts use the Python standard library.

The numerical ceilings use the single mandatory update port. An implementation permitting a coherent bypass with a known unmarked no-jump amplitude \(e^{-(\gamma+K\kappa)t/2}\) also gives an ordinary Hadamard test of that amplitude. With calibrated \(\kappa\) its short-dwell rate tends to \(1/[4(\gamma+K\kappa)]\), above the eight-site terminal-string ceiling. Supplying the initial bit string, or granting ordinary phase readings before and after the update of the same sample, directly recovers flip parity. These hardware choices belong in any experimental comparison.
