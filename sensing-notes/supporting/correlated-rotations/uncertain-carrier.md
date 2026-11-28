# A finite linewidth decision with uncertain carrier, field power and coupling axes

Consider the [two-contact spin measurement](../../02-open-systems/correlated-pulse-areas.md). A narrow line with decay rate \(\Gamma_n\tau=\ln(4/3)\) and a broad line with \(\Gamma_b\tau=\ln4\) are equally likely. Let the carrier phase between samples lie anywhere in \([\pi-D,\pi+D]\). The signal variance and relative coupling angle may also be imperfectly calibrated. The same receiver and decision rule work throughout this range. This is a one-pair, finite-hypothesis calculation.

Send one spin of a Bell pair through both contacts in superposition of orders. Declare a broad line when the Bell state changes and the order returns \(+\). Declare a narrow line on either other outcome. For positive \(y=-c/v\), the probability of declaring broad is

\[
 p(v,x,y)=\tfrac12[1-H(v,x,y)],\qquad
 H(v,x,y)=\tfrac{1+x}{2}e^{-v(1-y)}+\tfrac{1-x}{2}e^{-v(1+y)}.
\]

Here \(v\) is the variance of either pulse area and \(x\) is the cosine of the relative angle of the coupling axes. Write the carrier error as \(d=\omega\tau-\pi\). The narrow line has \(y=(3/4)\cos d\), the broad line \(y=(1/4)\cos d\). For \(0\le x,y\le1\), \(H\) decreases with \(v\) and increases with \(x\) and \(y\). Thus the worst equal-prior success over \(v\in[v_-,v_+]\), \(x\in[x_-,x_+]\) and \(|d|\le D<\pi/2\) has the lower bound

\[
 P_{\rm sw}\ge\tfrac12+\tfrac14\{H(v_+,x_-,\tfrac34\cos D)-H(v_-,x_+,\tfrac14)\}.
\]

This is exact if the two hypotheses may have different calibration errors. It remains a lower bound when they share errors. The minimax success of every chronological two-contact receiver is at most **55.728493%**, because the allowed uncertainty region includes the exactly calibrated experiment at \(v=2\ln2, x=1/2, d=0\), where the [ordinary upper certificate](certificate.md) applies even to an informed receiver. The following bounds compare the same fixed lag and access for both receivers.

| Carrier phase uncertainty | Variance uncertainty | Relative-angle uncertainty | Independent flagged loss | Guaranteed switch success |
|---|---:|---:|---:|---:|
| ±10° | 0 | 0 | 0 | 55.8777% |
| ±5° | ±1% | ±0.5° about 60° | 0 | 55.8034% |
| ±5° | ±1% | ±0.5° about 60° | 1% | 55.7454% |

Loss means guessing on a parameter-independent missing packet. Carrier uncertainty alone permits a strict gap for every \(D<13.2846^\circ\), equivalent to a frequency half-width of about 7.38% of the nominal carrier. This is a finite advantage over one chronological pair. Repeated access to a common axis reference and free choice of the lag call for different comparisons. [Numerical verifier](check_uncertain_carrier.py)

## Estimating an unknown carrier and linewidth locally

With \(v\) calibrated, an additional lag makes the two unknowns identifiable. Parameterize by \(g=\Gamma\tau\), \(k=\omega\tau\) at \((g,k)=(\ln2,\pi)\). At the original lag, \(\partial_k c=0\) and \(\partial_g c=\ln2\). At lag \(\tau/2\), \(c=0\), \(\partial_g c=0\) and \(\partial_k c=-v/(2\sqrt2)\). Independent pairs measured with the three physical outcomes therefore have a diagonal information matrix in these coordinates. One full-lag pair gives \(F_{gg}=0.0718764\), and one half-lag pair gives \(F_{kk}=0.00412551\). Multiple pairs add their diagonal entries. This calculation assumes one stored field sample per contact with equal marginal variance at the two lags.

For fixed counts of independent shots at the two prescribed lags, the half-lag shots have zero first derivative of the entire process in \(g\). They can assist the ordinary receiver as parameter-frozen resources in the multi-pair purification bound for that derivative. Every ordinary strategy thus has \(F_{gg}\le n_{\rm full}(\ln 2)^2\,0.13833\). The switch retains its fixed-delay ratio for local linewidth precision while the half-lag shots supply carrier information. If tuning is far enough from the design point for the carrier phase to drift appreciably, both derivatives must be retained in the information matrix.
