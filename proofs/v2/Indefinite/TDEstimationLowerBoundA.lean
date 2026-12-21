import Indefinite.OrdinaryLowerBound

/-!
# Estimating `MED` or `MED²` (Appendix I, gap TD-34): auxiliary part

Auxiliary file of `Indefinite.TDEstimationLowerBound` (gap **TD-34** of coverage review;
paper collisions.tex:25-35).  The proof of `Indefinite.two_device_lower_bound` compares identical
Haar bases `(U,U)` with independent Haar bases `(U,V)`.  Its blueprint (`OLB.pair_gap`,
`OLB.two_device_core`) uses a test with output `Bool` that rejects every pair with `MED² ≥ 1/4`.
An estimator of accuracy `a < 1/2`, thresholded at `1/2`, is only guaranteed to reject (with
probability at least `2/3`) the pairs whose true value is at least `1/2 + a`.  Independent Haar
bases still have `MED² ≥ 1 - 1/√d` except with probability at most `2√d/(d+1)`
(`Indefinite.med2_large_whp`), so the blueprint is generalized here in two directions: from the
answer `true` to an arbitrary event of a finite output, and from the far threshold `1/4` to the
far threshold `1 - 1/√d`.

* `eventProbability tree KA KB hKA hKB S` : the probability that the classical output of the
  circuit lies in the finite set `S`; `eventProbability_singleton_true` recovers
  `acceptProbability`; `eventProbability_nonneg`, `eventProbability_univ`,
  `eventProbability_add_compl`, `eventProbability_mono`, `eventProbability_mem_Icc`;
* `abs_sum_re_le_traceNorm` : `|Σ_{a ∈ S} Re X_aa| ≤ ‖X‖₁` (`OLB.abs_re_apply_le_traceNorm` for a
  set of outcomes);
* `pair_gap_event` : `OLB.pair_gap` for an event and the far threshold `1 - 1/√d`;
* `two_device_core_event` : the large-`d` half of `OLB.two_device_core` for an event and the far
  threshold `1 - 1/√d`;
* `farDim θ`, `farDim_spec` : for `θ < 1` and `d ≥ farDim θ = max 144 ⌈(1-θ)⁻²⌉`, `d ≥ 144` and
  `θ ≤ 1 - 1/√d`;
* `lower_from_large_gap` : for `d ≥ 144`, `1/3 - 2√d/(d+1) ≤ C p q/√d` gives
  `q ≥ √d/(6(C+1)p)` (`OLB.two_sqrt_div_le`, as in `OLB.lower_from_two`).

All proofs are complete: `abs_sum_re_le_traceNorm` follows `OLB.abs_re_apply_le_traceNorm` with
the diagonal projection onto `S`, `pair_gap_event` follows `OLB.pair_gap` with the event sums; the
other proofs are short assemblies of proved Tier B lemmas.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace TD
noncomputable section

/-! ### Events of the classical output -/

/-- The probability that the classical output of the circuit lies in the finite set `S`:
`Σ_{o ∈ S} Re ρ_oo` for the final state `ρ = circuitState tree KA KB hKA hKB` on `O` (first box
with Kraus family `KA`, second box with Kraus family `KB`).  It is the success probability of a
test whose answer is the event `o ∈ S` (collisions.tex:29-30: "A test distinguishing zero from
squared disturbance at least `1/4` with success `2/3` would separate the mean outputs by at least
`1/3 - o(1)`"); for `O = Bool` and `S = {true}` it is `acceptProbability`
(`eventProbability_singleton_true`). -/
def eventProbability {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : QTree (Fin d × M) O q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (S : Finset O) : ℝ :=
  ∑ o ∈ S, (circuitState tree KA KB hKA hKB o o).re

section Events

variable {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Consistency with the tests of `Indefinite.OrdinaryLowerBound` (collisions.tex:29-30, "a test
distinguishing zero from squared disturbance at least `1/4` with success `2/3`"): for a circuit
with output `Bool`, the event `{true}` has probability `acceptProbability`. -/
theorem eventProbability_singleton_true (tree : QTree (Fin d × M) Bool q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    eventProbability tree KA KB hKA hKB {true} = acceptProbability tree KA KB hKA hKB := by
  simp only [eventProbability, acceptProbability, Finset.sum_singleton]

/-- Event probabilities are nonnegative (the final state is positive semidefinite,
`OLB.circuitState_apply_re_mem_Icc`); used for the success probabilities of collisions.tex:29-30
("with success `2/3`"). -/
theorem eventProbability_nonneg (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (S : Finset O) :
    0 ≤ eventProbability tree KA KB hKA hKB S :=
  Finset.sum_nonneg fun o _ => (OLB.circuitState_apply_re_mem_Icc tree KA KB hKA hKB o).1

/-- The whole output space has probability one (the final state has trace one,
`OLB.circuitState_trace`); used for the success probabilities of collisions.tex:29-30 ("with
success `2/3`"). -/
theorem eventProbability_univ (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    eventProbability tree KA KB hKA hKB Finset.univ = 1 := by
  have h1 := congrArg Complex.re (OLB.circuitState_trace tree KA KB hKA hKB)
  rw [Matrix.trace, Complex.re_sum] at h1
  simpa [eventProbability] using h1

/-- An event and its complement have total probability one (collisions.tex:29-30, "with success
`2/3`": a test that succeeds with probability at least `2/3` errs with probability at most
`1/3`). -/
theorem eventProbability_add_compl (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (S : Finset O) :
    eventProbability tree KA KB hKA hKB S + eventProbability tree KA KB hKA hKB Sᶜ = 1 :=
  (Finset.sum_add_sum_compl S _).trans (eventProbability_univ tree KA KB hKA hKB)

/-- Event probabilities are monotone in the event.  Used to compare the event "the estimate is
accurate" with the thresholded answer, for collisions.tex:34-35: "estimating either `MED` or
`MED²` to any fixed accuracy below `1/2`". -/
theorem eventProbability_mono (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) {S T : Finset O}
    (hST : S ⊆ T) :
    eventProbability tree KA KB hKA hKB S ≤ eventProbability tree KA KB hKA hKB T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun o _ _ =>
    (OLB.circuitState_apply_re_mem_Icc tree KA KB hKA hKB o).1

/-- Event probabilities lie in `[0,1]` (collisions.tex:29-30, "with success `2/3`"). -/
theorem eventProbability_mem_Icc (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (S : Finset O) :
    eventProbability tree KA KB hKA hKB S ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨eventProbability_nonneg tree KA KB hKA hKB S,
    (eventProbability_mono tree KA KB hKA hKB (Finset.subset_univ S)).trans_eq
      (eventProbability_univ tree KA KB hKA hKB)⟩

end Events

/-! ### The gap of an event is at most the trace distance -/

/-- **The acceptance gap of an event is at most the trace distance** (noise.tex:108-109: "Success
at least `2/3` on every instance requires distance at least `1/3`"; used for collisions.tex:29-31).
For every finite set `S` of outcomes, `|Σ_{a ∈ S} Re X_aa| ≤ ‖X‖₁`.

Proof route (as `OLB.abs_re_apply_le_traceNorm`, with the indicator of `S` in place of the
indicator of one outcome): `Σ_{a ∈ S} X_aa = Tr (X P)` for the diagonal projection
`P = diagonal (fun i => if i ∈ S then 1 else 0)` (`Matrix.trace`, `Matrix.mul_diagonal`,
`Finset.sum_ite_mem`); `Pᴴ P ≤ 1` (`Matrix.diagonal_conjTranspose`,
`Matrix.diagonal_mul_diagonal`, `Matrix.posSemidef_diagonal_iff`); then
`QIT.traceNorm_variational_contraction_abs_trace_le`, `Complex.re_sum` and
`Complex.abs_re_le_norm`. -/
theorem abs_sum_re_le_traceNorm {n : Type} [Fintype n] [DecidableEq n] (X : CMatrix n)
    (S : Finset n) : |∑ a ∈ S, (X a a).re| ≤ traceNorm X := by
  have htr : (X * Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)).trace =
      ∑ a ∈ S, X a a := by
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hK : (Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0))ᴴ *
      Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) ≤ 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases h : i ∈ S <;> simp [h]
  have h := traceNorm_variational_contraction_abs_trace_le X _ hK
  rw [htr] at h
  have hre : (∑ a ∈ S, X a a).re = ∑ a ∈ S, (X a a).re := Complex.re_sum _ _
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans h

/-! ### Identical against independent bases, far threshold `1 - 1/√d` -/

/-- **Two devices: the mean outputs are separated by `1/3 - o(1)`, for an event and the far
threshold `1 - 1/√d`.**  collisions.tex:26-31: "For identical bases the disturbance is zero.  For
independent bases `E[1 - MED²(U,V)] = 2/(d+1)` by (validation-pair).  Thus `MED² ≥ 1 - 1/√d`
except with probability `O(1/√d)`.  A test distinguishing zero from squared disturbance at least
`1/4` with success `2/3` would separate the mean outputs by at least `1/3 - o(1)`."

Here the test is any event `S` of a finite output; it accepts identical bases with probability at
least `2/3` and accepts with probability at most `1/3` every pair with `MED² ≥ 1 - 1/√d` (this
generalizes `OLB.pair_gap`, whose far threshold is `1/4 ≤ 1 - 1/√d`).  Then for every matrix `σ`
(in the application, the output state for two copies of `M_p`) the two averaged states are at
total trace-norm distance at least `1/3 - 2√d/(d+1)` from `σ`.

Proof route (`OLB.pair_gap` with `Σ_{o ∈ S} Re (·)_oo` in place of `Re (·)_{true,true}`):
the function `x ↦ Σ_{o ∈ S} Re (f x)_oo` is continuous, hence Haar integrable
(`OLB.integrable_haar_of_continuous`, `OLB.integrable_haar_prod_of_continuous`); its average is
`Σ_{o ∈ S} Re (avg f)_oo` (`OLB.re_avg_apply`, `MeasureTheory.integral_finsetSum`).  Identical
bases: mean at least `2/3` (`integral_mono`).  Independent bases: mean at most
`1/3 + P[MED² < 1 - 1/√d] ≤ 1/3 + 2√d/(d+1)` (`OLB.integral_le_add_measureReal` with `hfar`,
then `Indefinite.med2_large_whp`).  Finally both gaps to `σ` are bounded by trace norms
(`abs_sum_re_le_traceNorm`). -/
theorem pair_gap_event {d : ℕ} [NeZero d] (hd : 2 ≤ d) {O : Type} [Fintype O] [DecidableEq O]
    (f : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ → CMatrix O)
    (hf : Continuous f) (S : Finset O)
    (h01 : ∀ x, ∑ o ∈ S, (f x o o).re ∈ Set.Icc (0 : ℝ) 1)
    (hsame : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, 2 / 3 ≤ ∑ o ∈ S, (f (U, U) o o).re)
    (hfar : ∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
      1 - 1 / Real.sqrt d ≤ med2 (U : CMatrix (Fin d)) V → ∑ o ∈ S, (f (U, V) o o).re ≤ 1 / 3)
    (σ : CMatrix O) :
    1 / 3 - 2 * Real.sqrt d / (d + 1) ≤
      traceNorm (OLB.avg (unitaryHaarMeasure (a := Fin d)) (fun U => f (U, U)) - σ) +
        traceNorm (OLB.avg ((unitaryHaarMeasure (a := Fin d)).prod
          (unitaryHaarMeasure (a := Fin d))) f - σ) := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hc : ∀ o : O, Continuous (fun x => f x o o) := fun o => hf.matrix_elem o o
  have hcd : ∀ o : O,
      Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => f (U, U) o o) :=
    fun o => (hc o).comp (continuous_id.prodMk continuous_id)
  -- the event functions are continuous
  have hgc : Continuous (fun x => ∑ o ∈ S, (f x o o).re) :=
    continuous_finsetSum _ (fun o _ => Complex.continuous_re.comp (hc o))
  have hgdc : Continuous
      (fun U : Matrix.unitaryGroup (Fin d) ℂ => ∑ o ∈ S, (f (U, U) o o).re) :=
    continuous_finsetSum _ (fun o _ => Complex.continuous_re.comp (hcd o))
  -- identical bases: mean acceptance at least `2/3`
  have hred : ∑ o ∈ S, (OLB.avg (unitaryHaarMeasure (a := Fin d)) (fun U => f (U, U)) o o).re =
      ∫ U, ∑ o ∈ S, (f (U, U) o o).re ∂(unitaryHaarMeasure (a := Fin d)) := by
    rw [integral_finsetSum S (f := fun o U => (f (U, U) o o).re) (fun o _ =>
      OLB.integrable_haar_of_continuous (Complex.continuous_re.comp (hcd o)))]
    exact Finset.sum_congr rfl (fun o _ =>
      OLB.re_avg_apply _ (OLB.integrable_haar_of_continuous (hcd o)))
  have hge : (2 / 3 : ℝ) ≤
      ∫ U, ∑ o ∈ S, (f (U, U) o o).re ∂(unitaryHaarMeasure (a := Fin d)) := by
    have h := integral_mono (μ := unitaryHaarMeasure (a := Fin d))
      (integrable_const (2 / 3 : ℝ)) (OLB.integrable_haar_of_continuous hgdc) hsame
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  -- independent bases: mean acceptance at most `1/3 + 2√d/(d+1)`
  have hrep : ∑ o ∈ S, (OLB.avg ((unitaryHaarMeasure (a := Fin d)).prod
      (unitaryHaarMeasure (a := Fin d))) f o o).re =
      ∫ x, ∑ o ∈ S, (f x o o).re
        ∂((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) := by
    rw [integral_finsetSum S (f := fun o x => (f x o o).re) (fun o _ =>
      OLB.integrable_haar_prod_of_continuous (Complex.continuous_re.comp (hc o)))]
    exact Finset.sum_congr rfl (fun o _ =>
      OLB.re_avg_apply _ (OLB.integrable_haar_prod_of_continuous (hc o)))
  have hwhp := med2_large_whp (n := Fin d)
  simp only [Fintype.card_fin] at hwhp
  have hle : ∫ x, ∑ o ∈ S, (f x o o).re
      ∂((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) ≤
      1 / 3 + ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))).real
        {UV | med2 (UV.1 : Matrix (Fin d) (Fin d) ℂ) UV.2 < 1 - 1 / Real.sqrt d} := by
    refine OLB.integral_le_add_measureReal _ (OLB.integrable_haar_prod_of_continuous hgc)
      (fun x => (h01 x).1) (fun x => (h01 x).2) (by norm_num) _ ?_
    intro x hx
    simp only [Set.mem_setOf_eq, not_lt] at hx
    exact hfar x.1 x.2 hx
  -- the two gaps are bounded by trace norms
  have hgap1 := abs_sum_re_le_traceNorm
    (OLB.avg (unitaryHaarMeasure (a := Fin d)) (fun U => f (U, U)) - σ) S
  have hgap2 := abs_sum_re_le_traceNorm
    (OLB.avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) f - σ) S
  simp only [Matrix.sub_apply, Complex.sub_re, Finset.sum_sub_distrib] at hgap1 hgap2
  have h1 := (abs_le.mp hgap1).2
  have h2 := (abs_le.mp hgap2).1
  linarith

/-- **Two measurement devices: the estimate behind the lower bound, for an event and the far
threshold `1 - 1/√d`.**  collisions.tex:26-31: "A test distinguishing zero from squared
disturbance at least `1/4` with success `2/3` would separate the mean outputs by at least
`1/3 - o(1)`.  This takes `Ω(√d/p)` calls."  The devices are `E_{p,U}` (first box) and `E_{p,V}`
(second box); `q` is the budget of the circuit (at most `q` calls on every path).

If the event `S` has probability at least `2/3` for identical bases and at most `1/3` for every
pair with `MED² ≥ 1 - 1/√d`, then `1/3 - 2√d/(d+1) ≤ C p q/√d`, with one constant `C` for all
`d`, `p`, circuits and events.  This is the large-`d` half of `OLB.two_device_core` with the far
threshold `1/4` replaced by `1 - 1/√d` and the answer `true` replaced by the event `S`.

Proof: `pair_gap_event` with `σ` the output for two copies of `M_p`, then `OLB.noisy_same_bound`
(identical bases) and `OLB.two_device_close` (independent bases). -/
theorem two_device_core_event :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (tree : QTree (Fin d × M) O q PUnit) (S : Finset O),
        (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ eventProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U) S) →
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          1 - 1 / Real.sqrt d ≤ med2 (U : CMatrix (Fin d)) V →
          eventProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V) S ≤
            1 / 3) →
        1 / 3 - 2 * Real.sqrt d / (d + 1) ≤ C * p * q / Real.sqrt d := by
  obtain ⟨C₁, hC₁, hsame⟩ := OLB.noisy_same_bound
  obtain ⟨C₂, hC₂, hclose⟩ := OLB.two_device_close
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro d _ hd p hp q M O _ _ _ _ tree S hyes hno
  have hcont : Continuous
      (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState tree (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
          (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2)) :=
    OLB.continuous_circuitState_promise_pair tree hp
  have hgap := pair_gap_event hd _ hcont S
    (fun x => eventProbability_mem_Icc tree (promiseDephasingKraus p (x.1 : CMatrix (Fin d)))
      (promiseDephasingKraus p (x.2 : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp x.1) (promiseDephasingKraus_complete hp x.2) S)
    hyes hno
    (circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp))
  exact hgap.trans ((add_le_add (hsame hp tree) (hclose hp tree)).trans_eq (by ring))

/-! ### Numerics -/

/-- The dimension threshold `max 144 ⌈(1-θ)⁻²⌉` for the far threshold `θ < 1`: from this
dimension on, `θ ≤ 1 - 1/√d` (`farDim_spec`).  This makes the informal "as `d` grows" of
collisions.tex:33-34 explicit. -/
def farDim (θ : ℝ) : ℕ := max 144 ⌈((1 - θ)⁻¹) ^ 2⌉₊

/-- "As `d` grows" (collisions.tex:33-34): for `θ < 1` and `d ≥ farDim θ`, `d ≥ 144` and
`θ ≤ 1 - 1/√d`, so every pair with `MED² ≥ 1 - 1/√d` (all independent Haar pairs except a set of
probability `O(1/√d)`, collisions.tex:28-29) has `MED² ≥ θ`. -/
theorem farDim_spec {θ : ℝ} (hθ : θ < 1) {d : ℕ} (hd : farDim θ ≤ d) :
    144 ≤ d ∧ θ ≤ 1 - 1 / Real.sqrt d := by
  unfold farDim at hd
  have h144 : 144 ≤ d := le_trans (le_max_left _ _) hd
  refine ⟨h144, ?_⟩
  have hc : ⌈((1 - θ)⁻¹) ^ 2⌉₊ ≤ d := le_trans (le_max_right _ _) hd
  have hpos : 0 < 1 - θ := by linarith
  have hinv : 0 < (1 - θ)⁻¹ := inv_pos.mpr hpos
  have hsq : ((1 - θ)⁻¹) ^ 2 ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hs : (1 - θ)⁻¹ ≤ Real.sqrt d := (Real.le_sqrt' hinv).mpr hsq
  have hspos : 0 < Real.sqrt d := hinv.trans_le hs
  have hle : 1 / Real.sqrt d ≤ 1 - θ := by
    rw [div_le_iff₀ hspos]
    calc (1 : ℝ) = (1 - θ) * (1 - θ)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ (1 - θ) * Real.sqrt d := mul_le_mul_of_nonneg_left hs hpos.le
  linarith

/-- **Solving for the number of calls, large `d`** (collisions.tex:30-31: "This takes
`Ω(√d/p)` calls").  For `d ≥ 144`, `2√d/(d+1) ≤ 1/6` (`OLB.two_sqrt_div_le`), so
`1/3 - 2√d/(d+1) ≤ C p q/√d` gives `√d ≤ 6 C p q`, i.e. `q ≥ √d/(6(C+1)p)`. -/
theorem lower_from_large_gap {d q : ℕ} {p C : ℝ} (hd : 144 ≤ d) (hp : 0 < p) (hC : 0 ≤ C)
    (h : 1 / 3 - 2 * Real.sqrt d / (d + 1) ≤ C * p * q / Real.sqrt d) :
    1 / (6 * (C + 1)) * Real.sqrt d / p ≤ q := by
  have hgap := OLB.two_sqrt_div_le hd
  have hd0 : (0 : ℝ) < d := by
    have h' : (144 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have h1 : 1 / 6 ≤ C * p * q / Real.sqrt d := by linarith
  have h2 : 1 / 6 * Real.sqrt d ≤ C * p * q := (le_div_iff₀ hs).mp h1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpq : 0 ≤ p * q := mul_nonneg hp.le hq
  have hden : (0 : ℝ) < 6 * (C + 1) := by linarith
  have hx : 1 / (6 * (C + 1)) * Real.sqrt d = Real.sqrt d / (6 * (C + 1)) := by ring
  rw [div_le_iff₀ hp, hx, div_le_iff₀ hden]
  nlinarith [mul_nonneg hC hpq]

end
end TD
end Indefinite
