import Indefinite.TDEstimationLowerBoundA
import Indefinite.OTCrossOp

/-!
# Estimating `MED` or `MED²` to a fixed accuracy below `1/2` takes `Ω(√d/p)` calls

Gap **TD-34** of coverage review (module `TDEstimationLowerBound`, priority 2).  Paper:
Appendix I ("Two measurement devices and an ordinary test", `app:collisions`), the remark at
collisions.tex:33-35 that closes the two-device lower bound of collisions.tex:15-33:

  "As `d` grows, the argument also applies to estimating either `MED` or `MED²` to any fixed
  accuracy below `1/2`."

"The argument" (collisions.tex:15-31, formalized as `Indefinite.two_device_lower_bound`) compares
identical Haar bases `(U,U)` with independent Haar bases `(U,V)` drawn once and held fixed: both
averaged outputs are `O(pq/√d)`-close in trace distance to the output with two copies of `M_p`,
while "for identical bases the disturbance is zero", "`MED² ≥ 1 - 1/√d` except with probability
`O(1/√d)`" for independent bases, and a test with success `2/3` "would separate the mean outputs
by at least `1/3 - o(1)`.  This takes `Ω(√d/p)` calls."

## Setting (standing assumptions of the paper, collisions.tex:6-9 and 15-24)

* Two devices measure (unread) in fixed bases `U` and `V` with probability `p ∈ (0,1]` and
  otherwise do nothing: `E_{p,U} = (1-p) id + p Δ_U` and `E_{p,V}` (eq. (promise),
  noise.tex:52-55), given by the Kraus families `promiseDephasingKraus p U` and
  `promiseDephasingKraus p V` (the output state only depends on the channels,
  `OLB.circuitState_congr`).
* An ordinary circuit is an October budget tree `ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit`:
  trivial input, finite workspace `M`, finite classical output `O`, adaptive instruments, at most
  `q` calls on every path (`q` is the budget); the first box is `E_{p,U}`, the second `E_{p,V}`.
* An estimator is an arbitrary map `est : O → ℝ` read off the output (randomized
  post-processing can be absorbed into the circuit).  It estimates `MED²` to accuracy `a` with
  success probability `2/3` when `Pr[|est(o) - MED²(U,V)| ≤ a] ≥ 2/3`
  (`estimateWithinProbability`) for EVERY pair of bases `(U,V)`; likewise for `MED = √MED²`
  (`med`).

## Reading of the informal claim

* "the argument also applies": the conclusion is the bound of `two_device_lower_bound`,
  `c √d/p ≤ q`, with one constant `c > 0` that depends on nothing (not on `a`, `d`, `p`, the
  circuit or the estimator);
* "any fixed accuracy below `1/2`": every real `a < 1/2`.  For `a < 0` the event
  `|est(o) - x| ≤ a` is empty, and for `a = 0` an estimator with a finite output would have to
  hit exactly every value of `MED²` (resp. `MED`), which fill an interval for `d ≥ 2`; so the
  hypothesis fails for `a ≤ 0` and the statements say nothing for such `a`.  For `0 < a < 1/2`
  the hypothesis is met by circuits with enough calls (e.g. process tomography of the two
  devices, with a finite grid of estimates);
* "as `d` grows": for all `d ≥ d₀(a)`.  The explicit forms take `d₀(a) = farDim (1/2 + a)`
  `= max 144 ⌈(1/2 - a)⁻²⌉` for `MED²` and `d₀(a) = farDim ((max (1/2 + a) 0)²)` for `MED`.
  A threshold depending on `a` is necessary: since `0 ≤ MED² ≤ 1 - 1/d`, the constant estimate
  `(1 - 1/d)/2` has accuracy `(1 - 1/d)/2 < 1/2` with no call at all.

## Route

Threshold the estimate at `1/2`: the event `S = {o | est o < 1/2}`.  Identical bases have
`MED² = MED = 0` (`OLB.med2_self`, `med_self`), so `S` has probability at least `2/3`
(`threshold_accept`).  Pairs with `MED² ≥ 1 - 1/√d ≥ 1/2 + a` (resp. `MED ≥ 1/2 + a`) give `S`
probability at most `1/3` (`threshold_reject`).  `two_device_core_event` (the two-device estimate
for an event and the far threshold `1 - 1/√d`, with `Indefinite.med2_large_whp`) and
`lower_from_large_gap` (`d ≥ 144`) conclude.

## Main declarations

* `med` : `MED(U,V) = √MED²(U,V)`; `med_nonneg`, `med_sq`, `med_self`;
* `estimateWithinProbability tree KA KB hKA hKB est x a` : `Pr[|est(o) - x| ≤ a]`;
  `estimateWithinProbability_eq`;
* `threshold_accept`, `threshold_reject` : the estimate thresholded at `1/2`;
* `estimate_med2_lower_bound_explicit`, `estimate_med_lower_bound_explicit` : TD-34 with an
  explicit dimension threshold;
* `estimate_med2_lower_bound`, `estimate_med_lower_bound` : TD-34 in the paper's form.

The auxiliary statements (events, the generalized pair gap, numerics) are in
`Indefinite.TDEstimationLowerBoundA`.

## Deviations from the audit sketch (coverage review, TD-34)

* The constant comes first: `∃ c > 0, ∀ a < 1/2, ∃ d₀, ...` (the sketch has `∀ a, ∃ c, ∃ d₀`);
  this is stronger, and the argument gives it (the gap `1/3 - 2√d/(d+1) ≥ 1/6` does not depend on
  `a`).
* No hypothesis `0 ≤ a` and no `[NeZero d]` (stronger; `d ≥ d₀ ≥ 144`).
* The success probability is the definition `estimateWithinProbability` (equal by `rfl` to the
  sketch's filtered sum, `estimateWithinProbability_eq`), and `MED` is the definition `med`.
* The threshold test is an event of the finite output (`TD.eventProbability`), not a new tree
  with output `Bool`; `OLB.pair_gap` and `OLB.two_device_core` are generalized to events and to
  the far threshold `1 - 1/√d` itself (`pair_gap_event`, `two_device_core_event`); the far
  threshold `θ` of the sketch enters through `farDim_spec` (`θ ≤ 1 - 1/√d` for `d ≥ farDim θ`).
  The `MED` threshold is `θ = (max (1/2 + a) 0)²` (the sketch's `(1/2 + a)²` assumes
  `a ≥ -1/2`; here `a` is any real below `1/2`).  The dimension threshold uses `144` (enough for
  `2√d/(d+1) ≤ 1/6`) instead of `150`.
* Only the large-`d` half of the argument is used (`d ≥ d₀ ≥ 144`), so the all-identity event
  (`OLB.two_device_small`) is not needed.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace TD
noncomputable section

/-! ### The mutual eigenspace disturbance `MED` -/

/-- The mutual eigenspace disturbance `MED(U,V)`, the nonnegative square root of the squared
mutual eigenspace disturbance `MED²(U,V) = 1 - (1/d) Σ_ij |⟨u_i|v_j⟩|⁴` of eq. (med)
(noise.tex:17-21, `Indefinite.med2`) for the bases formed by the columns of `U` and `V`.
collisions.tex:34-35 speaks of "estimating either `MED` or `MED²`". -/
def med {n : Type} [Fintype n] [DecidableEq n] (U V : Matrix n n ℂ) : ℝ := Real.sqrt (med2 U V)

/-- `MED ≥ 0` (collisions.tex:34-35: `MED` is the square root of the squared disturbance
`MED²`). -/
theorem med_nonneg {n : Type} [Fintype n] [DecidableEq n] (U V : Matrix n n ℂ) : 0 ≤ med U V :=
  Real.sqrt_nonneg _

/-- `MED(U,V)² = MED²(U,V)` for bases: eq. (med) (noise.tex:14-21) is the probability "that the
last outcome differs from the first", hence nonnegative (`OrdTest.otMed2_nonneg`), so `med` is
its square root (collisions.tex:34-35, "either `MED` or `MED²`"). -/
theorem med_sq {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (U V : Matrix.unitaryGroup n ℂ) : med (U : Matrix n n ℂ) V ^ 2 = med2 (U : Matrix n n ℂ) V :=
  Real.sq_sqrt (OrdTest.otMed2_nonneg U V)

/-- "For identical bases the disturbance is zero" (collisions.tex:26), for `MED`. -/
theorem med_self {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix.unitaryGroup n ℂ) : med (U : Matrix n n ℂ) U = 0 := by
  rw [med, OLB.med2_self, Real.sqrt_zero]

/-! ### Estimators and the threshold test -/

/-- The probability that the estimate `est o`, read off the classical output `o` of the circuit
(final state `circuitState tree KA KB hKA hKB`), lies within `a` of the value `x`:
`Pr[|est(o) - x| ≤ a]` (`estimateWithinProbability_eq`).  collisions.tex:34-35: "estimating
either `MED` or `MED²` to any fixed accuracy below `1/2`"; the estimator succeeds on the pair
`(U,V)` when this probability, for `x = MED²(U,V)` (or `MED(U,V)`), is at least `2/3`, the success
probability of collisions.tex:29-30. -/
def estimateWithinProbability {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : QTree (Fin d × M) O q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (est : O → ℝ) (x a : ℝ) :
    ℝ :=
  eventProbability tree KA KB hKA hKB (Finset.univ.filter fun o => |est o - x| ≤ a)

section Estimators

variable {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The success probability of an estimator written out (collisions.tex:34-35, "estimating ...
to any fixed accuracy"): the sum of the diagonal entries of the final state over the outputs
whose estimate is within `a` of `x`. -/
theorem estimateWithinProbability_eq (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (est : O → ℝ) (x a : ℝ) :
    estimateWithinProbability tree KA KB hKA hKB est x a =
      ∑ o ∈ Finset.univ.filter (fun o => |est o - x| ≤ a),
        (circuitState tree KA KB hKA hKB o o).re :=
  rfl

/-- **The estimate thresholded at `1/2`, identical bases.**  collisions.tex:26: "For identical
bases the disturbance is zero."  If the estimate is within `a < 1/2` of `0` with probability at
least `2/3`, then the thresholded test (answer "identical" iff `est o < 1/2`) answers "identical"
with probability at least `2/3`. -/
theorem threshold_accept (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (est : O → ℝ) {a : ℝ}
    (ha : a < 1 / 2) (h : 2 / 3 ≤ estimateWithinProbability tree KA KB hKA hKB est 0 a) :
    2 / 3 ≤ eventProbability tree KA KB hKA hKB (Finset.univ.filter fun o => est o < 1 / 2) := by
  unfold estimateWithinProbability at h
  refine h.trans (eventProbability_mono tree KA KB hKA hKB ?_)
  intro o ho
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at ho ⊢
  exact lt_of_le_of_lt ((le_abs_self _).trans ho) ha

/-- **The estimate thresholded at `1/2`, far pairs.**  collisions.tex:28-29: "Thus
`MED² ≥ 1 - 1/√d` except with probability `O(1/√d)`."  If the estimate is within `a` of a value
`x ≥ 1/2 + a` with probability at least `2/3`, then the thresholded test answers "identical"
(`est o < 1/2`) with probability at most `1/3`. -/
theorem threshold_reject (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (est : O → ℝ) {a x : ℝ}
    (hx : 1 / 2 + a ≤ x) (h : 2 / 3 ≤ estimateWithinProbability tree KA KB hKA hKB est x a) :
    eventProbability tree KA KB hKA hKB (Finset.univ.filter fun o => est o < 1 / 2) ≤ 1 / 3 := by
  unfold estimateWithinProbability at h
  have hsub : (Finset.univ.filter fun o => est o < 1 / 2) ⊆
      (Finset.univ.filter fun o => |est o - x| ≤ a)ᶜ := by
    intro o ho
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    intro hw
    have hlo := (abs_le.mp hw).1
    linarith
  have hc := eventProbability_add_compl tree KA KB hKA hKB
    (Finset.univ.filter fun o => |est o - x| ≤ a)
  have hm := eventProbability_mono tree KA KB hKA hKB hsub
  linarith

end Estimators

/-! ### The lower bounds (TD-34) -/

/-- **Estimating `MED²` to a fixed accuracy below `1/2` takes `Ω(√d/p)` calls, with an explicit
dimension threshold (TD-34).**  collisions.tex:33-35: "As `d` grows, the argument also applies
to estimating either `MED` or `MED²` to any fixed accuracy below `1/2`."

There is `c > 0` such that for every accuracy `a < 1/2`, every `d ≥ farDim (1/2 + a)`
(`= max 144 ⌈(1/2 - a)⁻²⌉`), every `p ∈ (0,1]`, every ordinary circuit with budget `q` (at most
`q` calls on every path; trivial input, finite workspace, finite output, adaptive instruments)
calling the devices `E_{p,U}` (first box) and `E_{p,V}` (second box),
and every estimator `est` of its finite output: if for every pair of bases `(U,V)` the estimate is
within `a` of `MED²(U,V)` with probability at least `2/3`, then `c √d/p ≤ q`.  Reading of "as `d`
grows" and of "the argument also applies": module docstring.

Proof: threshold at `1/2` (`threshold_accept` with `OLB.med2_self`; `threshold_reject` with
`farDim_spec`, `1/2 + a ≤ 1 - 1/√d ≤ MED²`), `two_device_core_event`, `lower_from_large_gap`;
`c = 1/(6(C+1))`. -/
theorem estimate_med2_lower_bound_explicit :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 1 / 2 → ∀ d : ℕ, farDim (1 / 2 + a) ≤ d →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ estimateWithinProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
            est (med2 (U : CMatrix (Fin d)) V) a) →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨C, hC, hcore⟩ := two_device_core_event
  refine ⟨1 / (6 * (C + 1)), OLB.lower_const_pos hC (by norm_num), ?_⟩
  intro a ha d hd p hp hp0 q M O _ _ _ _ tree est hest
  obtain ⟨h144, hθ⟩ := farDim_spec (by linarith : 1 / 2 + a < 1) hd
  haveI : NeZero d := ⟨by omega⟩
  refine lower_from_large_gap h144 hp0 hC ?_
  refine hcore d (by omega) p hp tree (Finset.univ.filter fun o => est o < 1 / 2) ?_ ?_
  · intro U
    have h := hest U U
    rw [OLB.med2_self] at h
    exact threshold_accept tree _ _ _ _ est ha h
  · intro U V hUV
    exact threshold_reject tree _ _ _ _ est (by linarith) (hest U V)

/-- **Estimating `MED` to a fixed accuracy below `1/2` takes `Ω(√d/p)` calls, with an explicit
dimension threshold (TD-34).**  collisions.tex:33-35: "As `d` grows, the argument also applies
to estimating either `MED` or `MED²` to any fixed accuracy below `1/2`."

As `estimate_med2_lower_bound_explicit`, for estimators of `MED(U,V) = √MED²(U,V)` (`med`) and
the dimension threshold `farDim ((max (1/2 + a) 0)²)`
(`= max 144 ⌈(1 - (max (1/2 + a) 0)²)⁻²⌉`): there is `c > 0` such that for every `a < 1/2`,
every `d` above the threshold, every `p ∈ (0,1]`, every ordinary circuit with budget `q` calling
`E_{p,U}` and `E_{p,V}`, and every estimator `est` of its finite output, if for every pair of
bases `(U,V)` the estimate is within `a` of `MED(U,V)` with probability at least `2/3`, then
`c √d/p ≤ q`.  Reading: module docstring.

Proof: as for `MED²`; far pairs have `MED² ≥ 1 - 1/√d ≥ (max (1/2 + a) 0)²`, hence
`MED ≥ max (1/2 + a) 0 ≥ 1/2 + a` (`Real.abs_le_sqrt`); identical pairs have `MED = 0`
(`med_self`). -/
theorem estimate_med_lower_bound_explicit :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 1 / 2 → ∀ d : ℕ, farDim ((max (1 / 2 + a) 0) ^ 2) ≤ d →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ estimateWithinProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
            est (med (U : CMatrix (Fin d)) V) a) →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨C, hC, hcore⟩ := two_device_core_event
  refine ⟨1 / (6 * (C + 1)), OLB.lower_const_pos hC (by norm_num), ?_⟩
  intro a ha d hd p hp hp0 q M O _ _ _ _ tree est hest
  have hm0 : 0 ≤ max (1 / 2 + a) 0 := le_max_right _ _
  have hm1 : max (1 / 2 + a) 0 < 1 := max_lt (by linarith) (by norm_num)
  have hθ1 : (max (1 / 2 + a) 0) ^ 2 < 1 := by
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1.le)]
  obtain ⟨h144, hθ⟩ := farDim_spec hθ1 hd
  haveI : NeZero d := ⟨by omega⟩
  refine lower_from_large_gap h144 hp0 hC ?_
  refine hcore d (by omega) p hp tree (Finset.univ.filter fun o => est o < 1 / 2) ?_ ?_
  · intro U
    have h := hest U U
    rw [med_self] at h
    exact threshold_accept tree _ _ _ _ est ha h
  · intro U V hUV
    have hsq : (max (1 / 2 + a) 0) ^ 2 ≤ med2 (U : CMatrix (Fin d)) V := by linarith
    have hx : 1 / 2 + a ≤ med (U : CMatrix (Fin d)) V :=
      (le_max_left (1 / 2 + a) 0).trans ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
    exact threshold_reject tree _ _ _ _ est hx (hest U V)

/-- **Estimating `MED²` to any fixed accuracy below `1/2` takes `Ω(√d/p)` calls (TD-34, the
paper's form).**  collisions.tex:33-35: "As `d` grows, the argument also applies to estimating
either `MED` or `MED²` to any fixed accuracy below `1/2`."

Reading: "the argument also applies" = the `Ω(√d/p)` bound of `two_device_lower_bound`
(collisions.tex:29-31), with one constant `c > 0`; "any fixed accuracy below `1/2`" = every
`a < 1/2`; "as `d` grows" = for all `d ≥ d₀(a)`.  An estimator is any map `est` from the finite
output of an ordinary circuit (budget `q`, devices `E_{p,U}` and `E_{p,V}`, `0 < p ≤ 1`) to `ℝ`
whose estimate is within `a` of `MED²(U,V)` with probability at least `2/3` for every pair of
bases `(U,V)`.  Standing assumptions of the setting (module docstring): the ordinary circuit is
an October budget tree with trivial input, a finite workspace `M`, a finite output `O` and
adaptive instruments, making at most `q` calls on every path.  Follows from
`estimate_med2_lower_bound_explicit` with `d₀(a) = farDim (1/2 + a)`.
-/
theorem estimate_med2_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 1 / 2 → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ estimateWithinProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
            est (med2 (U : CMatrix (Fin d)) V) a) →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨c, hc, h⟩ := estimate_med2_lower_bound_explicit
  exact ⟨c, hc, fun a ha => ⟨farDim (1 / 2 + a), h a ha⟩⟩

/-- **Estimating `MED` to any fixed accuracy below `1/2` takes `Ω(√d/p)` calls (TD-34, the
paper's form).**  collisions.tex:33-35: "As `d` grows, the argument also applies to estimating
either `MED` or `MED²` to any fixed accuracy below `1/2`."

Same reading as `estimate_med2_lower_bound`, for estimators of `MED(U,V) = √MED²(U,V)` (`med`).
Follows from `estimate_med_lower_bound_explicit` with `d₀(a) = farDim ((max (1/2 + a) 0)²)`. -/
theorem estimate_med_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 1 / 2 → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ estimateWithinProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
            est (med (U : CMatrix (Fin d)) V) a) →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨c, hc, h⟩ := estimate_med_lower_bound_explicit
  exact ⟨c, hc, fun a ha => ⟨farDim ((max (1 / 2 + a) 0) ^ 2), h a ha⟩⟩

end
end TD
end Indefinite
