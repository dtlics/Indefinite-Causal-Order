# What the routed spin detector gains by retaining its quantum outputs

Keeping the route, spin and Bell reference changes the high-confidence answer. For a fixed but unknown precession axis, two independent times per pair, and a continuous 32:1 frequency band, the measurement here detects a precessing director with **at least 95.007% power in 34 pairs, at zero false alarms**. The pairwise alarm bit alone needs at least 41. Under the same uniform time acquisition an ordinary collective Bell measurement also suffices in 34 pairs. All contacts fit in one period of the lowest candidate frequency in this ideal point-sampling model. [Earlier ordinary 36-pair result and alarm-bit converse](persistent-director.md) · [Physical interaction](../../01-waveforms/precessing-noise-director.md)

## The exact quiet subspace

Use balanced orders and a maximally entangled target and reference in every pair. In the normalized Bell basis write \(I\) for the unrotated component, and \(|\mathbf n_i\rangle\) for its three-dimensional Pauli component. The two random local polarities are independent and unbiased. Averaging them splits the output into three unnormalized contributions:

- With weight \((1-q)^2\), the state is \(|+,I\rangle\).
- The plus-route triplet block is \(q(1-q)(|\mathbf n_1\rangle\langle\mathbf n_1|+|\mathbf n_2\rangle\langle\mathbf n_2|)\).
- With weight \(q^2\), the state is \(c|+,I\rangle\) plus an orthogonal amplitude proportional to \(|-,\mathbf n_1\times\mathbf n_2\rangle\), with \(c=\mathbf n_1\cdot\mathbf n_2\). Its squared minus-route norm is \(1-c^2\).

At the quiet hypothesis the entire support for a fixed unknown direction \(\mathbf n\) is the tensor product of \(\mathrm{span}\{|+,I\rangle,\ |+,\mathbf n\rangle\}\) over all pairs. An alarm effect with zero false alarms must vanish on the span of these spaces over every real unit \(\mathbf n\). In a pattern containing \(m\) plus-route triplets, the vectors \(|\mathbf n\rangle^{\otimes m}\) span the whole symmetric subspace: a homogeneous polynomial vanishing on every point of the real unit sphere vanishes on all real vectors and all its coefficients are zero. Consequently the **optimal zero-false-alarm final measurement for these Bell inputs** is to alarm on any minus-route component, or if the plus-route triplets are not totally symmetric. The remaining scalar-to-minus coherence cannot increase the probability of a zero-false-alarm decision. This identifies the whole allowed effect even for known timestamps. Intermediate active control, other input states or errors allowed under the null change the optimization.

## Independent times throughout one slow period

Draw both contact times independently and uniformly in one period \(2\pi/\omega_0\), independently for each pair. Let \(\rho=\mathbb E|\mathbf n(t)\rangle\langle\mathbf n(t)|\), with eigenvalues \(\lambda_i\). Pair assignments can be made in advance, with the two interactions held for the routed measurement. The probability of a minus component is \(p=q^2(1-\operatorname{Tr}\rho^2)\), since the two times are independent given the fixed orientation and drive phase. The plus-triplet weight is \(f=2q(1-q)\); its normalized state is \(\rho\). The scalar weight is \(g=1-p-f\). Denote the complete homogeneous polynomial of degree \(m\) in the \(\lambda_i\) by \(h_m=\sum_{i+j+k=m}\lambda_1^i\lambda_2^j\lambda_3^k\). The exact miss probability across \(N\) pairs is
\[
       \sum_{m=0}^N {N\choose m}g^{N-m} f^m h_m .
\]
Ordinary Bell probes with the same independent times use the same formula with \(2N\) contacts, \(f=q\) and \(g=1-q\).

To bound both experiments uniformly, put \(s=\sin^2\beta=1/16,\ z=1-s,\ m_\ell=\mathbb E e^{i\ell\omega t}\). In coordinates aligned with the cone,
\[
 \operatorname{Tr}\rho^2=z^2+\tfrac{s^2}{2}(1+|m_2|^2)+2sz|m_1|^2,\qquad
 \lambda_{\max}\le L=z+\frac{sz|m_1|^2}{z-s(1+|m_2|)/2}.
\]
For every \(\omega/\omega_0\ge1\), use \(|m_1|\le0.218,\ |m_2|\le0.16\). For the first estimate the largest sidelobe of \(|\sin x/x|\) above \(\pi\) occurs at the first root of \(\tan x=x\) above \(\pi\), beyond \(4.48\). For the second, \(1/(2\pi)<0.16\) suffices. These bounds give \(L<0.94060\) and, as in the preceding note, \(h_m\le h_m(L,1-L,0)\). At \(q=3/4\), the checker obtains **4.99265%** or less for the 34-pair routed miss probability and **4.81105%** or less for the ordinary receiver. These are sufficient budgets and are not an all-receiver optimum. [Rational bounds and exact finite sums](check_retained_director.py)

## When both calls are to the same averaged channel

For candidate frequencies \(j\omega_0,\ j=1,\ldots,32\), each uniformly sampled time has a uniformly distributed azimuth. The phase-averaged channel is identical at every use, while its principal axis persists throughout the run. Its covariance spectrum is \((z,s/2,s/2)\). With independent samples the two strategies above have exact 32-pair miss probabilities **5.1503%** (routed) and **4.9549%** (ordinary). At one pair the switch has twice this particular ordinary receiver's alarm probability; by the sixth pair the comparison has reversed.

This change has a simple large-\(N\) explanation. Since \(\lambda_1^m\le h_m\le {m+2\choose2}\lambda_1^m\), the limiting \(N\)-th root of the miss is \(g+f\lambda_1\) for the switch, and \((1-q+q\lambda_1)^2\) for the ordinary receiver. Their difference is exactly \(q^2(\lambda_2^2+\lambda_3^2)\). Thus for *independently sampled identical channels*, the ordinary protocol has the larger asymptotic error exponent whenever a second covariance eigenvalue is nonzero. The statement covers the specified Bell probe and optimal final zero-false measurement in each scheme.

There is an experimental timing choice that changes the result again. On the same 32 harmonics, keep the first time uniform in one slow period. Offset the second by \(2\pi k/(33\omega_0)\), with \(k\) uniform on \(1,\ldots,32\), wrapping within one slow period if necessary. Each contact retains the same marginal channel. The pair geometry now averages to \((2s-3s^2/2)(33/32)\) at every candidate frequency. The routed miss probability drops to **4.7841% at 32 pairs**, giving 95% power. The two independent-time ordinary samples above already pass 95% at this budget. No claim here compares the correlated schedule to the best possible ordinary processing. Holding each captured interaction, preserving its sign across the two alternative routes, and retaining a common sample orientation across the acquisition all enter these calculations.
