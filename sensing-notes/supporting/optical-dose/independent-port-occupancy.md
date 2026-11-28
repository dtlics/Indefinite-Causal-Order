# Occasional high-flux openings in an eight-pair polarizer test

Suppose each of sixteen film openings independently permits an arbitrary number of photons with probability \(r\). The ordinary receiver learns the entire permission pattern in advance. When an opening stays restricted, it can carry vacuum or a single polarization qubit, including coherent bypass. At \(r=1\%\), the ordinary receiver's probability of detecting a \(30^\circ\) Poincaré-sphere tilt is **at most 12.3861%**, compared with **12.6179%** for the switch at the same 0.99564% false-alarm limit. The upper bound includes arbitrary entanglement, quantum memory, interleaved film visits and the complete signed polarization axis of each unrestricted film.

Even at \(r=1.25\%\), when 18.23% of batches have at least one unrestricted opening, the certified ordinary power is at most 12.61250%. The strict margin there is small. At 1% the guaranteed difference is 0.2319 percentage points. Calibration uncertainties in probabilities, source statistics and the false-alarm limit have to be compared with that margin.

## What the opening flag means

Each fresh specimen contains two ideal rank-one polarizers. Their common frame is Haar random over the Poincaré sphere and independent across pairs. Each film's bright eigenpolarization independently selects one end of its axis. The null has coincident axes and the alternative has squared sine of the relative angle \(t=1/4\). The sign-swapped loss channels and their optical vacuum extensions are those of the [elliptical-filter model](../../03-models/elliptical-filter-axes.md). Every film is available once. An unrestricted film has the same polarization-dependent, passive optical action on every incident photon. The permission flags are independent of all specimen variables and of the receiver's observations. The illuminated photon number can depend on the flags and data. An actual photon count after a film cannot establish these independence assumptions.

For the switch, one launched signal encounters both films in superposed order. Surviving dark and bright labels are flipped with probability \(f=0.005\). The per-pair registered dark probabilities are \(d=f/4=1/800\) under alignment and \(b=d+(1-2f)t/16\) under tilt. The switch reports an alarm at any dark output. With eight attempts it gives
\[
 A=1-(1-d)^8=0.009956359204\ldots,\qquad
 B=1-(1-b)^8=0.126179836047\ldots .
\]
The displayed comparison applies whenever the switch has these calibrated probabilities, including a single-photon switch that can always respect the lower occupancy. If the switch itself must discard every pair with a flagged opening, its false-alarm cap and power are \(A_r=1-[1-(1-r)^2d]^8,\ B_r=1-[1-(1-r)^2b]^8\). At \(r=1\%\) these are 0.97591% and 12.38117%, against ordinary power at most 12.34562% at the reduced cap.

An arbitrary fault can implement a separate side channel or reveal another specimen's axes. The numbers here apply to high-flux permissions on the stated physical optical channels. If an instrument instead reports an adaptive high-number tail, its flag can be correlated with its earlier encounters. A persistent frame shared across specimens can likewise let two disclosed axes from different pairs reveal the tilt. These settings need different bounds. [Multiphoton probe for two unrestricted films](multiphoton-filter-axes.md) · [Original eight-pair receiver comparison](filter-false-alarms.md)

## Revealing one film leaves a one-use estimation problem

For an upper bound, disclose the signed axis of every unrestricted film before either party receives a photon. An unrestricted object with a known axis can be simulated under either hypothesis, even with arbitrary illumination and an ancillary reference. If both films of some pair are disclosed, grant perfect detection and zero false alarms on that whole batch.

If only one film of a pair is disclosed, call its axis \(n\). Conditional on this axis, the restricted partner's unknown orientation is uniformly azimuthal at relative angle \(\theta\), with an independent sign. Its qutrit Choi operator under the alternative has the form \(M_t=M_{\rm bright}+b_J^2t\,M_\perp\), where the eigen-amplitude contrast \(b_J=1/2\). To see this, write \(U_x=0\oplus x\cdot\sigma\) on the active qubit and \( |U_x\rangle\!\rangle\) for its unnormalized Choi vector. The only angle-dependent term after sign averaging is
\[
 b_J^2\left[(1-t)|U_n\rangle\!\rangle\langle\!\langle U_n|
  +\frac{t}{2}\sum_{x\in\{x_1,x_2\}}|U_x\rangle\!\rangle\langle\!\langle U_x|\right],
\]
where \(x_1,x_2\) span the plane perpendicular to \(n\). Thus \(0\preceq M_{\rm bright}\preceq M_0\). The perpendicular term \(M_\perp\) is the Choi matrix of an equal mixture of the two traceless Pauli actions on the active subspace. It is trace-nonincreasing with an input-vacuum completion to a channel. Its total contribution to any test is at most \(e=b_J^2t=1/16\). This grant also covers querying the restricted film first, with quantum memory, because the signed axis was revealed before all visits.

Let \(m\) be the number of pairs with two restricted openings. With no double disclosure, the other \(8-m\) pairs each have one disclosed film. In the product of the single-revelation processes, expand each \(M_t=M_{\rm bright}+e M_\perp\). All terms are positive. Bound the sum with one or more perpendicular terms by a union over designated positions, leaving the actual physical channels at the other positions. This costs at most \((8-m)e\), for any joint tester. For the all-bright term replace every \(M_{\rm bright}\) by \(M_0\); these known, parameter-independent channels can be incorporated into the receiver. Exactly \(m\) ordinary two-film pairs remain. This proof uses independent specimen frames.

## Allocating a shared false-alarm budget

For \(m\) fully restricted pairs and false-alarm cap \(x\), the [eight-pair process bound](filter-false-alarms.md) specializes to
\[
 U_m(x)=x+mL(\sqrt H+\sqrt{Cx})^2+\binom m2 K,\qquad
 L=1/96,\quad H=27/32,\quad C=3/2,\quad K=(9L/4)^2 .
\]
In particular \(U_0(x)=x\). Under the independent permissions the probabilities of \(m\) fully restricted pairs and no double disclosure are
\[
 p_m=\binom8m[(1-r)^2]^m[2r(1-r)]^{8-m}.
\]
The probability of at least one double disclosure is \(q=1-(1-r^2)^8\). The receiver can allocate more of the allowed false alarms to selected flag patterns or disclosed axis values. The axes' marginal laws under the hypotheses agree. Concavity of \(U_m\) permits averaging the conditional null probabilities within each \(m\) to \(x_m\), with \(\sum p_m x_m\leq A\). Therefore the ordinary power is bounded by
\[
 q+\max_{\{x_m\}}\sum_{m=0}^8 p_m[(8-m)e+U_m(x_m)] .
\]
For a rational \(\lambda>1+8LC\), completing the square in \(\sqrt{x_m}\) gives the algebraic upper bound
\[
 q+\lambda A+\sum_m p_m\left[(8-m)e+mLH+\binom m2K
        +\frac{(mL)^2HC}{\lambda-1-mLC}\right].
\]
This expression uses only rational arithmetic. For the calibrated switch the bound continues to certify a gap at \(r=0.0125595\). Near \(r=0.01255951\) the scalar optimization crosses the switched power. With per-pair censorship in the switch the crossing is near \(r=0.01032681\). These crossings quantify the reach of this bound; an ordinary receiver's true optimum may be lower. Lower permission rates can always be simulated by hiding a randomly chosen fraction of a higher rate's permissions from the receiver. At a fixed switch calibration the certified positive endpoint therefore covers lower rates too.

## Correlated permissions and film coincidences

An apparatus can monitor whether both films in one specimen ever admit high flux. Let \(q\) be the probability that at least one pair in the batch permits high flux at **both** ports. Let \(s\) be the expected number of single-permission pairs times the indicator of no double-permission pair. Permissions may now be arbitrarily correlated across ports and pairs, while staying independent of the specimens. Each term in square brackets in the rational upper bound is a convex function of \(m\): the quadratic term is convex and \(m^2/(\lambda-1-mLC)\) is convex while its denominator is positive. Its chord between \(m=0\) and \(m=8\) therefore bounds every pattern. Setting \(w=1-q-s/8>0\) and optimizing the resulting one-parameter bound gives
\[
                 \beta_{\rm ord}\ \leq\ q+e s+w\,U_8(A/w).
\]
If the apparatus prevents double permissions altogether and permits high flux for an average of at most 1% of its sixteen openings, then \(s\leq0.16\). Even with unrestricted correlation among the single permissions, the ordinary power is at most **12.37015%**. With a 1.3% mean it is still at most **12.61305%**. As a further example, \(q\leq0.002,\ s\leq0.16\) gives at most **12.55112%**. These examples use the calibrated switched power of 12.61798%. They identify a measurable feature of the illumination policy that matters more than independence: the chance of accessing both optical axes at high flux in the same specimen.

The [exact checker](check_independent_port_occupancy.py) verifies the finite examples and brackets each crossing using a rational upper bound and a feasible false-alarm allocation for the scalar maximization. It requires Python's standard library.
