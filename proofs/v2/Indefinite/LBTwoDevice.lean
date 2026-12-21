import Indefinite.LBNoisy
import Indefinite.LBGap

/-!
# Ordinary lower bounds (blueprint), part 11: identical versus independent bases

"For an ordinary lower bound compare identical Haar bases `(U,U)` with independent Haar bases
`(U,V)` drawn once and held fixed.  Imagine redrawing the basis on every measurement.  Both boxes
would implement `M_p`.  We claim this changes the average output of either experiment by only
`O(pq/√d)` in trace distance after `q` calls.  For identical bases apply Lemma 7 as in
Section 5.2.  For independent bases fix `V` and replace the `U` calls, then average over `V` and
replace the remaining calls" (Appendix I).

* `two_device_close` : independent bases.  Proof plan: `avg_prod` (integrability from
  `continuous_circuitState_promise_pair`, `Continuous.matrix_elem`,
  `integrable_haar_prod_of_continuous`); for fixed `V`, `noisy_fixed_bound` with `N = E_{p,V}`;
  average over `V` (`traceNorm_avg_sub_avg_le`, `integrable_avg_left`,
  `continuous_circuitState_promise_left` composed with the swap); then `circuitState_swapTree`
  and `noisy_fixed_bound` for `swapTree tree` with `N = M_p`; `traceNorm_sub_triangle`.
  Constant `2 C`.
* `two_device_small` : the all-identity event for bounded `d`: by `exists_med2_ge` and
  `med2_self` there are `U, V` with `ρ(E_{p,V}, E_{p,V})` accepting with probability `≥ 2/3` and
  `ρ(E_{p,U}, E_{p,V})` with probability `≤ 1/3`; these differ only in the first box
  (`first_box_bound`, `ofKraus_promiseDephasingKraus_eq`, `re_sub_le_traceNorm`).
* `ordinary_core`, `two_device_core` : the estimates behind `ordinary_lower_bound` and
  `two_device_lower_bound` (`single_gap` / `pair_gap` with `noisy_same_bound`,
  `two_device_close`, `circuitState_apply_re_mem_Icc`, `med2_self`).

Difficulty: `two_device_close` hard; `two_device_small`, `two_device_core` medium;
`ordinary_core` easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

/-- **Independent bases.**  "Fix `V` and replace the `U` calls, then average over `V` and replace
the remaining calls": the two-device experiment with independent Haar bases is within `O(pq/√d)`
of the experiment with two copies of `M_p`. -/
theorem two_device_close :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : ℕ}
      {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
      (tree : QTree (Fin d × M) O q PUnit),
      traceNorm
          (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
              (fun UV => circuitState tree (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
                (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
                (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2)) -
            circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) ≤
        C * p * q / Real.sqrt d := by
  obtain ⟨C, hC, hfix⟩ := noisy_fixed_bound
  refine ⟨2 * C, by linarith, ?_⟩
  intro d _ p hp q M O _ _ _ _ tree
  -- integrability of the entries on the product
  have hint : ∀ a b, Integrable
      (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState tree (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
          (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2) a b)
      ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) :=
    fun a b => integrable_haar_prod_of_continuous
      ((continuous_circuitState_promise_pair tree hp).matrix_elem a b)
  -- Fubini: average over `U` first, then over `V`
  rw [avg_prod (unitaryHaarMeasure (a := Fin d)) (unitaryHaarMeasure (a := Fin d)) hint]
  -- the intermediate experiment: first box `M_p`, second box `E_{p,V}` (written with swapped boxes)
  have hmidc : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState (swapTree tree) (promiseDephasingKraus p (V : CMatrix (Fin d)))
        (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDephasingKraus_complete hp V) (promiseDepolarizingKraus_complete hp)) :=
    continuous_circuitState_promise_left (swapTree tree) hp _ _
  have hf1 : ∀ a b, Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
      avg (unitaryHaarMeasure (a := Fin d)) (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus p (V : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)) a b)
      (unitaryHaarMeasure (a := Fin d)) :=
    integrable_avg_left _ _ hint
  have hg1 : ∀ a b, Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState (swapTree tree) (promiseDephasingKraus p (V : CMatrix (Fin d)))
        (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDephasingKraus_complete hp V) (promiseDepolarizingKraus_complete hp) a b)
      (unitaryHaarMeasure (a := Fin d)) :=
    fun a b => integrable_haar_of_continuous (hmidc.matrix_elem a b)
  -- step 1: for fixed `V`, replace the `U` calls (`noisy_fixed_bound` with `N = E_{p,V}`)
  have h1 : traceNorm
      (avg (unitaryHaarMeasure (a := Fin d)) (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
          avg (unitaryHaarMeasure (a := Fin d)) (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus p (V : CMatrix (Fin d)))
              (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V))) -
        avg (unitaryHaarMeasure (a := Fin d)) (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
          circuitState (swapTree tree) (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDephasingKraus_complete hp V) (promiseDepolarizingKraus_complete hp))) ≤
      C * p * q / Real.sqrt d := by
    refine traceNorm_avg_sub_avg_le _ hf1 hg1 (fun V => ?_)
    rw [circuitState_swapTree tree (promiseDephasingKraus_complete hp V)
      (promiseDepolarizingKraus_complete hp)]
    exact hfix hp tree (promiseDephasingKraus p (V : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp V)
  -- step 2: swap the boxes and replace the remaining calls (`N = M_p`)
  have h2 : traceNorm
      (avg (unitaryHaarMeasure (a := Fin d)) (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
          circuitState (swapTree tree) (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDephasingKraus_complete hp V) (promiseDepolarizingKraus_complete hp)) -
        circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) ≤
      C * p * q / Real.sqrt d := by
    rw [← circuitState_swapTree tree (promiseDepolarizingKraus_complete hp)
      (promiseDepolarizingKraus_complete hp)]
    exact hfix hp (swapTree tree) (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp)
  refine (traceNorm_sub_triangle _ (avg (unitaryHaarMeasure (a := Fin d))
    (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState (swapTree tree) (promiseDephasingKraus p (V : CMatrix (Fin d)))
        (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDephasingKraus_complete hp V) (promiseDepolarizingKraus_complete hp))) _).trans ?_
  calc _ ≤ C * p * q / Real.sqrt d + C * p * q / Real.sqrt d := add_le_add h1 h2
    _ = 2 * C * p * q / Real.sqrt d := by ring

/-- **Bounded `d`: the all-identity event.**  A test of the two-device promise makes at least
`1/(6p)` calls. -/
theorem two_device_small {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (tree : QTree (Fin d × M) Bool q PUnit)
    (hsame : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U))
    (hfar : ∀ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V →
      acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (V : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V) ≤ 1 / 3) :
    1 / 3 ≤ 2 * p * q := by
  obtain ⟨U, V, hUV⟩ := exists_med2_ge hd
  -- `ρ(E_{p,V}, E_{p,V})` accepts with probability `≥ 2/3`, `ρ(E_{p,U}, E_{p,V})` with `≤ 1/3`
  have h1 := hsame V
  have h2 := hfar U V hUV
  unfold acceptProbability at h1 h2
  -- the two circuits differ only in the first box
  have hb := first_box_bound tree hp (promiseDephasingKraus_complete hp V)
    (promiseDephasingKraus_complete hp U)
    (hidden_basis_kraus_complete (V : CMatrix (Fin d)) V.2.1 V.2.2)
    (hidden_basis_kraus_complete (U : CMatrix (Fin d)) U.2.1 U.2.2)
    (promiseDephasingKraus_complete hp V)
    (ofKraus_promiseDephasingKraus_eq hp (V : CMatrix (Fin d)))
    (ofKraus_promiseDephasingKraus_eq hp (U : CMatrix (Fin d)))
  have hre := re_sub_le_traceNorm
    (circuitState tree (promiseDephasingKraus p (V : CMatrix (Fin d)))
      (promiseDephasingKraus p (V : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp V) (promiseDephasingKraus_complete hp V))
    (circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus p (V : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)) true
  linarith

/-- **Theorem 3, ordinary part: the estimate.**  "Success at least `2/3` on every instance
requires distance at least `1/3`." -/
theorem ordinary_core :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
      {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
      (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U)) →
      acceptProbability tree (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) ≤ 1 / 3 →
      1 / 3 ≤ C * p * q / Real.sqrt d := by
  obtain ⟨C, hC, hsame⟩ := noisy_same_bound
  refine ⟨C, hC, ?_⟩
  intro d _ p hp q M _ _ tree hyes hno
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U)) :=
    circuitState_continuous tree
      (fun U : Matrix.unitaryGroup (Fin d) ℂ => promiseDephasingKraus p (U : CMatrix (Fin d)))
      (fun U : Matrix.unitaryGroup (Fin d) ℂ => promiseDephasingKraus p (U : CMatrix (Fin d)))
      (fun U => promiseDephasingKraus_complete hp U) (fun U => promiseDephasingKraus_complete hp U)
      (fun i => promiseDephasingKraus_continuous p i) (fun i => promiseDephasingKraus_continuous p i)
  have hgap := single_gap _ hcont hyes
    (circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) hno
  exact hgap.trans (hsame hp tree)

/-- **Two measurement devices: the estimates.**  Large `d`: the mean outputs for identical and
independent bases are `1/3 - 2√d/(d+1)` apart, but both are `O(pq/√d)`-close to the outputs with
two copies of `M_p`.  Bounded `d`: `two_device_small`. -/
theorem two_device_core :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ, med2 (U : CMatrix (Fin d)) V = 0 →
          2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)) →
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V →
          acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V) ≤ 1 / 3) →
        (1 / 3 - 2 * Real.sqrt d / (d + 1) ≤ C * p * q / Real.sqrt d) ∧ 1 / 3 ≤ 2 * p * q := by
  obtain ⟨C₁, hC₁, hsame⟩ := noisy_same_bound
  obtain ⟨C₂, hC₂, hclose⟩ := two_device_close
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro d _ hd p hp q M _ _ tree hyes hno
  -- equal bases have `MED² = 0`
  have hyes' : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U) :=
    fun U => hyes U U (med2_self U)
  refine ⟨?_, two_device_small hd hp tree hyes' hno⟩
  have hcont : Continuous
      (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState tree (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
          (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2)) :=
    continuous_circuitState_promise_pair tree hp
  have hgap := pair_gap hd _ hcont
    (fun x => circuitState_apply_re_mem_Icc tree (promiseDephasingKraus p (x.1 : CMatrix (Fin d)))
      (promiseDephasingKraus p (x.2 : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp x.1) (promiseDephasingKraus_complete hp x.2) true)
    hyes' hno
    (circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp))
  exact hgap.trans ((add_le_add (hsame hp tree) (hclose hp tree)).trans_eq (by ring))

end
end OLB
end Indefinite
