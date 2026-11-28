# Detecting rare parity-changing events in a spin ensemble

Can one detect a weak source of isolated spin flips while a much stronger process flips neighboring spins in pairs? With one phase contact on a privately prepared ensemble, a switch reads the change of parity during a single exposure. The ordinary receiver can shorten its exposure, read the entire final spin string, and use the result to choose its next exposure. At fixed total isolated-flip rate, its optimal local information per unit time falls as \(1/K\) for \(K\) spins. The switch retains a constant rate. In a 16-spin decision problem, five exposures take \(2.7/\Gamma\) and exceed 80% success under each hypothesis. An ideal ordinary receiver needs at least \(108.02/\Gamma\) at the same success target.

## What the two devices do

Use a ring of \(K\ge3\) spins. At the start of every exposure the private spin signs are independent with mean \(0<\beta<1\). This is a preparation model. The unital dynamics generally changes the polarization. In device \(A_t\), each neighboring pair flips together at Poisson rate \(\kappa\), and each spin also flips independently at rate \(\gamma/K\). Thus \(\gamma\) is the total rate of isolated flips. All clocks are independent. A history applies \(X^s\), where \(s\) is the net binary translation. The other device supplies one use of a phase contact \(B=\Pi=\prod_i Z_i\). The two orders act on the same specimen. The dynamics is an opaque compulsory operation, with no public record of event times, the environment, or the time order. A private record distinguishing a bypass from a use suffices if a bypass exists.

In a fixed order, a diagonal phase contact before \(A_t\) samples only the preparation \(z\). Placing it after \(A_t\) lets it depend on \(y=z\oplus s\). Even granting every bit of \(y\) for free dominates any single such contact, including coherent control of arbitrary functions of that string on external registers. This follows by preparing the contact's output conditional on the granted string. A precontact outcome is separately simulable from a fresh random preparation. Arbitrary joint measurements, adaptive classical choices, or stored quantum outputs across independent specimens cannot improve on the resulting classical experiment. This comparison assumes classical, precommitted exposure lengths and serial time. A programmable input to the memory, a non-diagonal preparation contact, or a second measurement of the same specimen changes the experiment.

For each history, \(X^s\Pi=(-1)^{|s|}\Pi X^s\). Order interference gives exactly the parity of the number of isolated flips, so the mean of its binary readout is

\[
L(t)=\exp(-2\gamma t).
\]

The pair rates can vary by bond without changing this readout. An independent flagged survival probability \(\eta\) and calibrated interference visibility \(v\) give an unconditional dark-click probability \(\eta(1-vL)/2\). The surviving Bernoulli outcomes carry Fisher information per attempted unit of dwell

\[
R_{\rm sw}(t)=\frac{4t\eta v^2e^{-4\gamma t}}{1-v^2e^{-4\gamma t}}.
\]

At \(t=1/(4\gamma)\) this equals \(\eta v^2/[\gamma(e-v^2)]\). A full time record of isolated flips would give \(1/\gamma\). For local estimation the indicated time can be set at a nominal rate. The finite test below uses a known alternative and also covers the null \(\gamma=0\).

## Upper bound for all ordinary exposure lengths

Let \(u=e^{-2\kappa t}\), \(b=\beta e^{-2\gamma t/K}\), and let \(F_{\rm ord}(t)\) denote the final-string Fisher information about \(\gamma\) at known \(\kappa\). Generate each bond's net flip with an independent flag. With probability \(u\), leave the bond fixed. Otherwise draw a fair net flip bit. Grant all flags to the ordinary receiver after each exposure. Their law is independent of \(\gamma\).

The fair bond flips generate every even translation on each connected component of the fair bonds, uniformly. On a component of \(m\) sites, the terminal string is uniform conditional on its parity, and that parity has mean \(b^m\). Components are independent given the flags. Consequently the exact rate after granting the flags is the flag expectation of

\[
4t\sum_C\frac{|C|^2}{K^2}\,\frac{b^{2|C|}}{1-b^{2|C|}} .
\]

When at least one bond is fixed, the number of components is the number of fixed bonds, with unconditional contribution to the expected count \(Ku\). Each summand before the \(4t/K^2\) factor is bounded by \(A_\beta=\sup_{m\ge1}m^2\beta^{2m}/(1-\beta^{2m})\). If every bond is fair, the sole component contributes at most \(4t\beta^{2K}e^{-4\gamma t}/(1-\beta^{2K})\) to the rate. Maximizing the two terms separately gives, for every \(t>0\) and \(\gamma>0\),

\[
\frac{F_{\rm ord}(t)}{t}\le a+\frac{c}{\gamma},\qquad
a=\frac{2A_\beta}{eK\kappa},\qquad
c=\frac{\beta^{2K}}{e(1-\beta^{2K})}.
\]

For \(\beta=1/2\), \(A_\beta=1/3\), since \(4^m\ge 1+3m^2\). The bound still grants \(\kappa\) to the ordinary receiver. Scores from successive conditionally chosen observations have zero conditional means. The information for a full adaptive transcript is bounded by \(T(a+c/\gamma)\) under a total time limit \(T\), or a uniform expected-time limit \(T\) throughout the parameter interval. Flag information or results from a specimen may guide later specimens. They arrive after the current dwell has been selected.

## How much ordinary information is achievable?

For the full-string comparator, the simple statistic \(S=\sum_i(-1)^{y_i}\) already attains the \(1/K\) scaling. The single-site mean is \(bu^2\). Neighbors have sign product mean \(b^2u^2\), and nonadjacent sites are independent. The variance of \(S\) is \(K[1-b^2u^4+2b^2(u^2-u^4)]\), also valid on the triangle. The derivative of its mean with respect to \(\gamma\) is \(-2tbu^2\). Cauchy–Schwarz for the score therefore gives

\[
\frac{F_y(t)}t\ \ge\
\frac{4t b^2u^4}{K[1-b^2u^4+2b^2(u^2-u^4)]}.
\]

At fixed positive \(\kappa,\gamma\) and fixed polarization in \((0,1)\), take \(t\) of order \(1/\kappa\). Together the two bounds show \(\sup_t F_y(t)/t=\Theta(1/K)\), while the switched rate is \(\Theta(1)\). Achievability here is for the receiver with the full endpoint string, or for a phase contact programmable to extract that string using a coherent address register. A port supplying only \(\Pi\) can be weaker. This scaling holds the total isolated-flip rate fixed as the array grows. Concentrating all isolated flips at a known site, holding their rate per site fixed, or charging for a growing collective parity pulse leads to other resource comparisons.

## Finite decision with imperfect interference

Distinguish \(\gamma=0\) from \(\gamma=\Gamma\) for \(K=16,\ \beta=1/2,\ \kappa=\Gamma\). For a classical transcript with root probability vectors \(\sqrt{p_0},\sqrt{p_\Gamma}\), total variation is at most the sine of the angle between the vectors. The speed of the root-probability vector in Fisher length is \(\sqrt F/2\). Thus reaching equal-prior success \(p\) requires

\[
\arcsin(2p-1)\le\frac{\sqrt{T}}2\int_0^\Gamma\sqrt{a+c/\gamma}\,d\gamma
\le\frac{\sqrt{T}}2(\Gamma\sqrt a+2\sqrt{c\Gamma}).
\]

The last integrable bound extends to the null by continuity. For \(p=0.8\) this requires \(T\ge108.0275/\Gamma\). A minimum-success requirement of 80% implies the same lower bound.

Set \(v=0.90,\eta=0.80\). Make five switched attempts of \(t=0.54/\Gamma\) each and report isolated flips if at least one registered dark result occurs. The null is classified correctly with probability \(0.81537\), the alternative with probability \(0.80346\). All attempted exposures, including erasures, count. Thus the guaranteed sensing-time ratio exceeds 40.0. Even if only the switch pays additional serial overhead \(H\) per attempt, this particular comparison persists while \(5H+2.7/\Gamma<108.0275/\Gamma\). Simultaneous exposure of many specimens, reset times, and the duration and spatial extent of the collective phase pulse require a separate wall-clock accounting.

Suppose an independent fraction \(\ell\) of exposures also provides a complete record with the true times and types of all jumps. Grant that record to the ordinary receiver, and let the switch ignore it. If eligibility is learned only after committing each dwell, the preceding proof works with \(a\mapsto(1-\ell)a\) and \(c\mapsto\ell+(1-\ell)c\). At \(\ell=0.05\) and \(0.10\) the ordinary time lower bounds are \(5.1361/\Gamma\) and \(2.9453/\Gamma\), respectively. This calculation assumes that flagging is independent of the event count. Preferentially flagging actual isolated flips would supply different information.

## The decisive laboratory control

If a conventional meter can make nondemolition parity measurements at both ends of an exposure, their product reads precisely the same event parity, regardless of initial polarization or pair flips. On a persistent trajectory \(N+1\) such readouts cover \(N\) intervals. An ordinary coherent parity interferometer with controlled parity kicks before and after \(A_t\) also reproduces the two parity outcomes. Knowing the initial parity suffices with one final readout. These controls are essential in deciding whether a proposed physical device supplies a once-only phase contact.

Two-cavity microwave experiments already implement paired photon dissipation and measure joint observables. A jump \(ab\) preserves total photon parity, while \(a\) or \(b\) alone changes it. The jump intensities depend on photon occupation. Substituting cavity linewidths for the constant spin rates above would need a new derivation. Repeated nondemolition parity measurements have also tracked individual cavity photon jumps. An independent superconducting-island experiment recorded single-charge tunneling and identified quasiparticle bursts, illustrating how much a time-resolved charge monitor can reveal. These are settings for testing the access assumption, not demonstrations of the 16-spin advantage. [Gertler et al., pair-coherent microwave cavities](https://arxiv.org/abs/2209.11643) · [Sun et al., repeated cavity parity measurements](https://arxiv.org/abs/1311.2534) · [Mannila et al., superconducting-island records](https://www.nature.com/articles/s41567-021-01433-7)

The first implementation question is whether a given sensor head can place a *single* collective contact coherently on either side of the same noise interval, while two ordinary boundary interrogations incur a real physical cost. Resolving this question would connect the proven detection-time advantage to a device. [Spin memory and phase contacts](../05-oracles/spin-memory-oracle.md) · [Reproduce the decision and graph checks](check_parity_kinetics.py)

An eight-spin calculation also bounds local estimation when the pair-flip rate is a nuisance. At \(\kappa=10\gamma\), the switched parity readout gives at least 526 times as much information per unit dwell as the optimal full-string receiver with known \(\kappa\), and at least 1,758 times as much when \(\kappa\) must also be inferred. A separately specified Poisson trajectory model gives the ordinary receiver a coherent bypass and even grants the full jump history on net-identity returns. The local information ratio still exceeds 22.27 with known \(\kappa\), or 50.07 when \(\kappa\) must also be inferred. These Fisher-information ratios and the 16-spin decision-time ratio concern distinct experiments. [All-dwell certificate](../supporting/parity-kinetics/variable-dwell.md) · [Coherent bypass and its dilation](../supporting/parity-kinetics/coherent-bypass.md) · [Full-likelihood bounds at fixed exposure](../supporting/parity-kinetics/fixed-exposure.md)
