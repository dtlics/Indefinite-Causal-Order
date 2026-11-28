# Deciding whether one specimen is hot

A single control-bit measurement can detect a hot bosonic bath more often at the same false-alarm rate than any ordinary two-contact circuit. In the strongest finite example checked here, the switched receiver detects **23.25%** of hot specimens at an **8.21%** false-alarm rate. Even with arbitrary quantum memory between the two contacts, an ordinary receiver detects at most **18.33%** at that false-alarm rate. A separate example with temperatures differing by exactly a factor of two also gives a strict gain. These are one-specimen decisions, with no near-temperature approximation.

## The decision rule and the comparator

Each bath is promised to be at one of two temperatures. At fixed gap and dwell, $u=\tanh[\Delta/(2k_BT)]$, the exchange coherence survival is $q=\exp[-\kappa t/(2u)]$, $g=1-q^2$, and total transverse survival is $B=b_0q$. Both contacts use independent reservoirs conditional on their shared, randomly oriented energy axis. The microscopic coupling and gap are known here. Set $b_0=.05$ for the decision examples. With a balanced switch control, call the specimen hot precisely when the control is found in the minus state. This rule needs neither a target reference nor a target measurement. Its conditional hot-call probability is
$$
P(T)=g(1-B)/2-g^2(1+u^2)/8.
$$

For the broad temperature pair, $u_H=.24,\ u_C=.96$, $q_H=.9^4,\ q_C=.9$. These values come from one $\kappa t$ and give $T_H/T_C=7.95$ to two decimals. For the twofold pair, $u_H=1/2,\ u_C=4/5$, $q_H=.96^8,\ q_C=.96^5$. The identity $\tanh(2\operatorname{atanh}(1/2))=4/5$ gives $T_H=2T_C$ exactly.

| Temperature pair | Prior hot probability | Ideal switch success | All ordinary success, upper | Switch success with 5% symmetric control readout error |
|---|---:|---:|---:|---:|
| Broad | .50 | .5752447 | .5663030 | .5677203 |
| Broad | .43 | .6232229 | .6020250 | .6109006 |
| Twofold | .50 | .5287436 | .5246950 | .5258692 |

The 43% prior yields the detection bound in the opening. Its switch success is 2.12 percentage points above the ordinary ceiling. A separate ROC comparison at the twofold pair gives 19.52% detection for the switch versus at most 18.72% ordinary detection at 13.77% false alarms. The small absolute success differences remain important when judging what these guarantees cover.

For hot prior $\pi$, form $D=\pi J_H-(1-\pi)J_C$ from the two-contact Choi matrices. The ordinary success over the always-cold rule is $\max_E \mathrm{Tr}(ED)$, where $E$ is a physically normalized ordered decision effect. The rational witnesses satisfy $X\succeq0,\ X\succeq D,\ \mathrm{Tr}_{B_o}X\preceq Y\otimes I$ and $\mathrm{Tr}_{A_o}Y\preceq U I$. These inequalities imply $\pi\,\mathrm{TPR}-(1-\pi)\,\mathrm{FPR}\le U$ for every ordinary tester and give both the Bayesian and ROC statements. The one-pair bounds permit arbitrary ancillary systems, initial states, operations between contacts and final measurements. [Exact decision checker](hidden-thermal-certificate/check_finite_bayes.py) and [rational witnesses](hidden-thermal-certificate/finite_bayes.json).

## Estimating the temperature value

For squared error, a receiver may report any temperature estimate. At two equally probable temperatures with polarizations $u=3/4$ and $3/32$, the switch removes **40.0% more of the prior variance** than the best ordinary receiver. This amounts to a **2.06% decrease in total mean-square temperature error**. Here $b_0=1/8$ and $\kappa t=-1.5\log(.96)$. A wider comparison with $u=3/4$ and $1/32$ and $\kappa t=-1.5\log(.98)$ reduces total mean-square error by 3.31%. Both ideal cases assume the microscopic coupling and dephasing are calibrated.

For three equally probable temperatures $T=T_*,T_*/2,T_*/4$, with $T_*=\Delta/(k_B\log2)$, the dephasing survival can itself be unknown with a uniform prior on $[1/16,3/16]$. With calibrated $\kappa t=-30\log(199/200)$ the ideal switch removes 44.68% more prior variance. This yields a 0.440% decrease in total squared error. A single estimator covering unknown control visibility throughout $[.90,1]$ retains a 0.148% decrease.

For any finite prior, let $\bar J=\sum_i\pi_i J_i$ and $D_T=\sum_i\pi_i(T_i-\bar T)J_i$. With a chosen sensing tester $T_{\rm test}$, the maximum variance removed by any final measurement is the state Fisher quadratic form for $\sqrt{T_{\rm test}}\bar J\sqrt{T_{\rm test}}$ and the centered direction $\sqrt{T_{\rm test}}D_T\sqrt{T_{\rm test}}$. This follows by writing the posterior-mean variance as $\sum_y[\sum_i\pi_i(T_i-\bar T)p(y|i)]^2/\bar p(y)$. It uses a finite prior directly. The verifier encloses the optimal one-specimen ordinary risk from both sides. [Exact squared-error checker](hidden-thermal-certificate/verify_squared_loss.py), [witnesses](hidden-thermal-certificate/squared_loss_bounds.json), and [prior work on optimal Bayesian protocols](https://doi.org/10.1103/PhysRevResearch.6.023305).

All examples charge one complete fixed-duration pair. Direct bath monitoring, longer dwell times and learning a persistent energy axis change this resource comparison. The finite tests above make no claim about an optimal repeated-decision error exponent. [Temperature-dependent contact law](davies-thermometry.md) and [matched dwell comparison](../04-comparators/thermal-dwell.md).
