# Allowing a coherent bypass of the spin-flip process

Does the [spin-ring advantage](../../02-open-systems/parity-changing-events.md) survive when an ordinary interferometer can send one arm around the noisy interval? For two explicit realizations of the Poisson process, the answer is yes. With eight spins and 50% initial polarization, grant the ordinary instrument a lossless coherent bypass, arbitrary external quantum memory, a single diagonal phase contact, and its choice of dwell on every specimen. The switched instrument at 90% visibility and 80% flagged survival still has **over 22 times the ordinary information per unit dwell** about the total single-flip rate \(\gamma\). When the common bond-flip rate \(\kappa\) must also be estimated, the certified factor exceeds 50. These are local Fisher-information comparisons at \(\kappa=10\gamma>0\).

## What a bypass can reveal

Each site flips independently at rate \(\gamma/K\), and each bond flips both endpoints at rate \(\kappa\). A fresh, private initial string \(Z\) has independent spin signs of mean \(\beta\). A history \(w\) has net flip word \(S(w)\), and its action on the spins is \(e^{i\phi(w)}X^{S(w)}\). The receiver may apply or skip this action coherently, in definite order with its single phase contact. That contact can implement any external unitary conditioned on the current string. Only the contact and external systems are readable. Every attempted dwell consumes its full time. The control commits to a common dwell for both arms before learning anything about that specimen.

When \(S\ne0\), the applied and skipped arms leave orthogonal hidden strings \(Z\oplus S\) and \(Z\). A diagonal phase contact preserves that orthogonality. When \(S=0\), the strings coincide and interference can reveal the return amplitude or its phase. A coherent extension of a noisy channel requires such implementation details. [Abbott et al., *Communication through coherent control of quantum channels*](https://quantum-journal.org/papers/q-2020-09-24-333/)

We cover two implementations.

- **Random classical field.** The source samples a Poisson history on every trial, including when the pulse is bypassed. It applies the controlled unitary with that history on the applied arm. An ordinary instrument can be simulated if given the entire history on a net return, and the full terminal string \(Y=Z\oplus S\) on a nonreturn. On a return, the simulator computes the relative phase and samples the independent \(Z\) for the one contact. On a nonreturn the arms have decohered, so the applied branch can use \(Y\) for a contact after the pulse, and the skip branch can sample \(Z\). A contact before the pulse uses a fresh \(Z\), independent of the history. The conditional phase functional may depend on the marks and event times.
- **Coherent Poisson trajectory dilation.** On application the amplitudes of orthogonal environment histories are \(\sqrt{p_w}\,e^{i\phi(w)}\), where the outcome density \(p_w\) is Poisson. The bypass leaves the environment in a fixed unit vector \(\xi\). The vector and the phase functional may depend on the selected dwell, and are fixed as \((\gamma,\kappa)\) varies. This permits a bypass overlapping the no-event trajectory, other return trajectories, or both. Each specimen has a fresh independent environment.

The second implementation requires a quantum bound because a coherent environment may retain interference between different histories. A return-only flag by itself would discard relevant information.

## Upper bound with quantum memory

Let \(p_s=\Pr[S=s]\), \(z_y=\Pr[Z=y]\), and \(q_y=(p*z)_y-p_0z_y\), the unnormalized law of \(Y\) on a nonreturn. For the coherent implementation take orthogonal external control projectors \(P_s,P_a\) for skip and apply. A stronger instrument has a return sector and one orthogonal sector per nonreturn \(y\), with maps
\[
 W_0=P_s\otimes|\xi'\rangle+P_a\otimes|\psi_0\rangle,\qquad
 |\psi_0\rangle=\int_{S(w)=0}\sqrt{p_w}\,e^{i\phi(w)}|w\rangle\,dw,
 \qquad W_y=\sqrt{q_y}\,P_a .
\]
Here \(\xi'\) is normalized, parameter-independent, and has the same inner products with the return subspace as \(\xi\). Its remaining norm can occupy one extra dimension. The remaining ordinary experiment is parameter-independent processing. For a contact after the pulse, sample \(Z\) in the return sector and use \(y\) in the nonreturn sectors. For a contact before the pulse, sample \(Z\) at the start, feed its contact output into these maps, and ignore the nonreturn label. Discarding the extra outputs reproduces all accessible apply/skip coherences.

For a tangent \(D=\partial_\gamma-c\partial_\kappa\), stack the maps into \(W\). The phases are fixed conditional on the history. Thus \(W^\dagger DW=0\), since the return and nonreturn probability derivatives sum to zero, and
\[
4(DW)^\dagger DW =
 \left[\int_{S(w)=0}\frac{(Dp_w)^2}{p_w}\,dw+
              \sum_y\frac{(Dq_y)^2}{q_y}\right]P_a .
\]
The bracket \(J_D(t)\) also equals the ordinary classical Fisher information of the enhanced observation in the random-field realization. For the coherent realization, the derivative of a purified circuit is a sum of derivatives from the different specimens. Its cross terms vanish by \(W^\dagger DW=0\), and the squared derivative norm times four bounds the quantum Fisher information. Each specimen therefore contributes at most \(J_D(t)\), including with retained quantum memory and parameter-independent processing between uses. For classical adaptive selections of the next dwell or order, conditional contributions sum in expectation. A uniform bound on \(J_D(t)/t\) consequently applies per expected total elapsed dwell. For unknown \(\kappa\), a common \(c\) bounds efficient information for any mixture of dwell times.

## Finite numerical certificate

For the \(2K\) Poisson clocks, let \(m_i\) be their binary flip words, \(r_i\) their rates, \(d_i=Dr_i\), and \(\chi_{Ai}=(-1)^{A\cdot m_i}\). Let \(f_A=\exp[t\sum_i r_i(\chi_{Ai}-1)]\). On dividing the first term of \(J_D(t)\) by \(t\), Fourier projection onto \(S=0\) gives the finite expression
\[
\frac1{2^K}\sum_A f_A
\left\{\sum_i\frac{d_i^2}{r_i}\chi_{Ai}
 + t\left[\sum_i d_i(\chi_{Ai}-1)\right]^2\right\}.
\]
This follows by projecting the squared trajectory score \([\sum_i d_i(N_i/r_i-t)]^2\), where \(N_i\) is the number of events of clock \(i\). The nonreturn probabilities and their derivatives follow by Walsh inversion of \(f_A\) and \(\beta^{|A|} f_A\).

For \(K=8,\beta=1/2,\kappa=10\gamma\), an outward-rounded rational interval calculation bounds \(J_D(t)/t\) over every \(t>0\). It uses the known-rate direction \(c=0\) or the common nuisance direction \(c=1/8\). Near zero the bound grants every event mark when there are two or more and the noisy spin record on a single event. The 15,093 middle intervals, from \(\gamma t=10^{-6}\) through \(2\), enclose the Poisson parity probabilities, derivatives and signed return term throughout each cell. The large-dwell tail bounds all Fourier modes explicitly, including the constant-mode contribution of the return trajectories. Run the certificate with Python 3.10 or later, with both scripts in the same folder. [Coherent-bypass verifier](check_coherent_bypass.py) · [Shared interval-arithmetic functions](check_optimized_lag.py)

| Local rate comparison | Information per elapsed dwell |
|---|---:|
| Ordinary upper bound, \(\kappa\) known | \(0.0173390/\gamma\) |
| Ordinary upper bound, \(\kappa\) unknown | \(0.00771489/\gamma\) |
| Switched parity, at \(\gamma t=1/8\) | \(0.38630235/\gamma\) |

For the switch, both arms apply the noisy interval. A common history phase cancels and the order phase is \((-1)^{|S|}\), giving a control mean \(v e^{-2\gamma t}\) conditional on survival. Its rate is \(4\eta t v^2/(e^{4\gamma t}-v^2)\) with \(\eta=0.80,\ v=0.90\). The bounds compare all allowed ordinary dwells against this one attainable switch dwell.

For the narrower random classical field that applies exactly \(X^{S(w)}\) with a fixed scalar phase on every return, only the zero-net flag is needed there. The same certificate gives upper rates \(0.01733877/\gamma\) with known \(\kappa\) and \(0.00474609/\gamma\) with unknown \(\kappa\), giving a factor above 81 in the latter case.

A concrete ordinary receiver illustrates why the bypass matters. If \(\xi\) is the no-event environment record, the unmarked apply/skip fringe is \(e^{-(\gamma+K\kappa)t/2}\) for zero no-event phase and a balanced interferometer. With known \(\kappa\), its short-dwell information rate tends to \(1/[4(\gamma+K\kappa)]\), already above the [mandatory-port full-string ceiling](variable-dwell.md). A calibrated phase offset can be included in the readout. A reference path with its own rate-dependent phase, an accessible bath record, a second contact on the same specimen, or coherent control of unequal exposure durations would require a separate comparison.

