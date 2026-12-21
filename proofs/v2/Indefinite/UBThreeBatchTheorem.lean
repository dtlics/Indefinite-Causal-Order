import Indefinite.UBRouteOne
import Indefinite.UBRouteZero
import Indefinite.UBProjection

/-!
# Theorem 5: three-batch simulation of the quantum switch (`UBThreeBatchTheorem`)

Upper-bound track, wave 3.  Assembles the proof of Theorem 5 (`thm:ub-three-batch`): the
three-batch circuit `circuit d m' N' : TC.ThreeBatchData d (m' + 1) (N' + 1)` of
`UBThreeBatchCircuit`, with the Bell-pair `A` programs and the correlated middle `B` program,
simulates `fullSwitchChannel A B` for every pair of channels `(A, B)` on `ℂ^d` with half diamond
error at most `7540 · a_A · a_B² ≤ 10⁴ · a_A · a_B²` whenever `d² ≤ m ≤ N` (`a_A = d²/m`,
`a_B = d²/N`).

**Paper.**
* Section 4 (`sections/ports.tex`, `sec:simulation`), **Theorem 5** (`thm:ub-three-batch`):
  "For `N ≥ m ≥ d²`, an ordinary circuit with the fixed schedule
  `A^{⊗m} → B^{⊗N} → A^{⊗m}` simulates `SW[A,B]` for every `A, B` with error `O(a_A a_B²)`,
  where `a_A = d²/m` and `a_B = d²/N`."
* Section 4.3 (`sections/ports.tex`, end of the proof of Theorem 5, E14–E15): combining
  `δ = ‖M − V‖ = O(a_A a_B²)` with the projection lemma gives half diamond error at most `2δ`.
* Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): the projected map on the two routes
  is `|0⟩⟨0| ⊗ V_B M + |1⟩⟨1| ⊗ V_A V_B`, with selected environments ordered identically on both
  routes.

**Plan.**  Tier C outline, Part 5.5, row `UBThreeBatchTheorem` ("Theorem 5 with
`C₅ = 10⁴`: `three_batch_simulation'`"; imports `UBRouteOne`, `UBRouteZero`, `UBProjection`),
Part 3.1 (mirrors `TC.ThreeBatchData`, `TC.threeBatchChannel` in `TCBase`), Part 3.4 (`C₅ = 10⁴`),
and resolution R2.  Source plan upper-bound outline: §1.2 (T5, S9, E14, E15, C3), §1.4 (table:
`δ ≤ 3770 a_A a_B²`, `C₅ = 10⁴`, route gives `7540`), §2.9 ("T5 assembly"), §2.12 ("T5
(`three_batch_simulation`)") and §5.2, module 27 (`gram_defect`, `three_batch_error`,
`three_batch_simulation'`).

## Consumers (`UBTheorems` and `TCFinal`)

* `UBTheorems` imports `UBThreeBatchTheorem`, `UBOneA` and `UBTree`:
  * `three_batch_exists` provides a `TC.ThreeBatchData d m N` with the explicit constant `C₅ = 10⁴`
    for arbitrary `m, N : ℕ` with `d² ≤ m ≤ N`, ready for `UBTree.exists_tree_error` in
    `simulation_upper_bound'` (`m = N = ⌈d² (10⁴/ε)^{1/3}⌉₊`, `C₂ = 70`) and in case 2 of
    `separate_budgets_upper'` (`m = M_A / 2`, `N = M_B`, `C₆ = 4 · 10⁴`);
  * `three_batch_simulation'` is the exact mirror of the frozen `Indefinite.three_batch_simulation`
    (re-exported as `TC.three_batch_simulation'` in `TCFinal`).

## Deviations from the UB plan (module 27) and edge cases

1. `gram_defect`, `three_batch_error_sharp`, `three_batch_error` and `three_batch_exists` drop the
   unused hypothesis `2 ≤ d`: `[NeZero d]` suffices (matching `UBMoments`, `UBCentered`,
   `UBTwoProgInst`, `UBThreeBatchCircuit`, `UBRouteOne`, `UBRouteZero` and `UBOneA`), covering
   `d = 1` and `m' = N' = 0`.  `three_batch_simulation'` keeps `2 ≤ d` to match the frozen
   statement of `Indefinite/QueryCost.lean` verbatim.
2. Added `Mproj` (an `abbrev` for `projKraus` of `Kfull` along `kbij` and `lam`), `Mproj_eq`
   (combining `UBRouteZero.proj_route_zero` and `UBRouteOne.proj_route_one`), `gram_defect_eq`
   (isolating the pure Kraus/control Gram identity from the operator-norm bound
   `Mop_sub_stine_gram`), `three_batch_error_sharp` (the `7540` constant before rounding to `10⁴`)
   and `three_batch_exists` (the `m, N : ℕ` form with explicit `C₅ = 10⁴` for `UBTheorems`).

## Contents

* `Mproj` and `Mproj_eq`: the projected Kraus operators of `circuit d m' N'` are
  `ctrl (B_j M_i) (A_i B_j)`.
* `UBThreeBatchTheoremAux.krausOf_Mop_sub_stine` and `gram_defect_eq`: the Gram defect equals
  `ctrl ((M − V_A)† (M − V_A)) 0`.
* **`gram_defect`**: `∑ q, (Mproj q − S_q)† (Mproj q − S_q) ≤ (3770 a_A a_B²)² · 1`.
* `three_batch_error_sharp` (`≤ 7540 a_A a_B²`) and **`three_batch_error`** (`≤ 10⁴ a_A a_B²`).
* `three_batch_exists` (explicit `10⁴` for `d² ≤ m ≤ N`) and **`three_batch_simulation'`**
  (Theorem 5, mirror of `Indefinite.three_batch_simulation`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Projected Kraus operators of the three-batch circuit -/

/-- The projected Kraus operators of `circuit d m' N'` along the junk-dependent bijection `kbij`
and the unit projection vector `lam` (UB plan §2.9 "T5 assembly", module 27 `Mproj`):
`Mproj q = ∑ u : Ubig, star (lam u) • Kfull (kbij⁻¹ (u, q))`. -/
abbrev Mproj (d m' N' : ℕ) [NeZero d] {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (q : I × J) :
    CMatrix (Fin 2 × Fin d) :=
  projKraus (Kfull d m' N' A B) (kbij d m' N' I J) (lam d m' N' A B) q

/-- The projected Kraus operators of `circuit d m' N'` are `ctrl (B_j M_i) (A_i B_j)`
(Section 4.2 eq. `upper-M`, Appendix G.3, combining `UBRouteZero.proj_route_zero` and
`UBRouteOne.proj_route_one`). -/
theorem Mproj_eq (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (q : I × J) :
    Mproj d m' N' A B q =
      ctrl (B q.2 * TC.krausOf (Mop d m' N' A) q.1) (A q.1 * B q.2) := by
  rw [Mproj, projKraus_apply]
  simp_rw [Kfull_ctrl, ← ctrl_smul]
  rw [← ctrl_sum]
  exact congrArg₂ ctrl (proj_route_zero d m' N' A B hB q.1 q.2)
    (proj_route_one d m' N' A B hA hB q.1 q.2)

/-! ### Gram defect of the three-batch circuit (UB plan §2.9 "T5 assembly", module 27) -/

namespace UBThreeBatchTheoremAux

/-- The `i`-th slice of `M − V_A` is `M_i − A_i` (`TC.krausOf (stine A) i = A i` by `rfl`). -/
theorem krausOf_Mop_sub_stine (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (i : I) :
    TC.krausOf (Mop d m' N' A - stine A) i = TC.krausOf (Mop d m' N' A) i - A i := by
  ext t' t
  rfl

end UBThreeBatchTheoremAux

/-- **Control-block Gram identity for the three-batch circuit** (UB plan §2.9 "T5 assembly",
step 1): because route `1` is exact (`proj_route_one`) and route `0` projects to `B_j M_i`
(`proj_route_zero`), the Gram defect over `q = (i, j) : I × J` vanishes on branch `c = 1` and
collapses on branch `c = 0` via `∑_j B_j† B_j = 1` (`hB`) and `TC.sum_krausOf_conjTranspose_mul`
to `(M − V_A)† (M − V_A)`.

Proof sketch.  Rewrite each summand using `Mproj_eq`, `switchKrausFull_eq_ctrl`, `ctrl_sub`,
`Matrix.mul_sub`, `sub_self`, `ctrl_conjTranspose` and `ctrl_mul` to
`ctrl ((B q.2 * (TC.krausOf (Mop d m' N' A) q.1 - A q.1))ᴴ * (B q.2 * (TC.krausOf (Mop d m' N' A) q.1 - A q.1))) 0`.
Pull the sum inside `ctrl` (`ctrl_sum`, `Finset.sum_const_zero`), split `I × J` with
`Fintype.sum_prod_type`, factor `∑ jj, (B jj)ᴴ * B jj = 1` (`hB`) out of each `i`-term, rewrite
`TC.krausOf (Mop d m' N' A) i - A i = TC.krausOf (Mop d m' N' A - stine A) i`
(`UBThreeBatchTheoremAux.krausOf_Mop_sub_stine`), and close with
`TC.sum_krausOf_conjTranspose_mul`. -/
theorem gram_defect_eq (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ q : I × J,
        (Mproj d m' N' A B q - switchKrausFull (A q.1) (B q.2))ᴴ *
          (Mproj d m' N' A B q - switchKrausFull (A q.1) (B q.2)) =
      ctrl ((Mop d m' N' A - stine A)ᴴ * (Mop d m' N' A - stine A)) 0 := by
  have hterm : ∀ q : I × J,
      (Mproj d m' N' A B q - switchKrausFull (A q.1) (B q.2))ᴴ *
        (Mproj d m' N' A B q - switchKrausFull (A q.1) (B q.2)) =
      ctrl ((B q.2 * (TC.krausOf (Mop d m' N' A) q.1 - A q.1))ᴴ *
        (B q.2 * (TC.krausOf (Mop d m' N' A) q.1 - A q.1))) 0 := by
    intro q
    rw [Mproj_eq d m' N' A B hA hB q, switchKrausFull_eq_ctrl, ← ctrl_sub,
      ← Matrix.mul_sub, sub_self, ctrl_conjTranspose, ctrl_mul, Matrix.mul_zero]
  simp_rw [hterm]
  rw [← ctrl_sum, Finset.sum_const_zero]
  congr 1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : I,
      ∑ jj : J,
        (B jj * (TC.krausOf (Mop d m' N' A) i - A i))ᴴ *
          (B jj * (TC.krausOf (Mop d m' N' A) i - A i)) =
      (TC.krausOf (Mop d m' N' A - stine A) i)ᴴ *
        TC.krausOf (Mop d m' N' A - stine A) i := by
    intro i
    have h1 : ∀ jj : J,
        (B jj * (TC.krausOf (Mop d m' N' A) i - A i))ᴴ *
          (B jj * (TC.krausOf (Mop d m' N' A) i - A i)) =
        (TC.krausOf (Mop d m' N' A) i - A i)ᴴ * (((B jj)ᴴ * B jj) *
          (TC.krausOf (Mop d m' N' A) i - A i)) := by
      intro jj
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [h1, ← Matrix.mul_sum, ← Matrix.sum_mul, hB, Matrix.one_mul,
      ← UBThreeBatchTheoremAux.krausOf_Mop_sub_stine]
  simp_rw [hinner]
  exact TC.sum_krausOf_conjTranspose_mul _ _

/-- **Gram defect of the three-batch circuit** (UB plan §2.9 "T5 assembly", module 27
`gram_defect`): for `d² ≤ m' + 1 ≤ N' + 1`, the projected Kraus operators differ from the switch
Kraus operators with Gram defect at most `(3770 a_A a_B²)² · 1`. -/
theorem gram_defect (d m' N' : ℕ) [NeZero d] (hm : d ^ 2 ≤ m' + 1) (hmN : m' ≤ N')
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ q : I × J,
        (Mproj d m' N' A B q - switchKrausFull (A q.1) (B q.2))ᴴ *
          (Mproj d m' N' A B q - switchKrausFull (A q.1) (B q.2)) ≤
      (((3770 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) *
          ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2) ^ 2 : ℝ) : ℂ) •
        (1 : CMatrix (Fin 2 × Fin d)) := by
  rw [gram_defect_eq d m' N' A B hA hB, ← ctrl_smul_one]
  refine ctrl_le_ctrl (Mop_sub_stine_gram m' N' A hm hmN hA) ?_
  rw [Matrix.le_iff, sub_zero]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.zero_le_real.2 (sq_nonneg _))

/-! ### Theorem 5: three-batch error bound (UB plan §2.9, §2.12, module 27) -/

/-- **Three-batch error bound with the unrounded constant `7540`** (`2 · 3770`, UB plan §1.4 and
§2.9 "T5 assembly" step 2): direct application of `UBProjection.projection_bound` to
`circuit d m' N'`, `circuit_map`, `lam_norm` and `gram_defect`. -/
theorem three_batch_error_sharp (d m' N' : ℕ) [NeZero d] (hm : d ^ 2 ≤ m' + 1) (hmN : m' ≤ N')
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (TC.threeBatchChannel (circuit d m' N') A B hA hB).diamondTraceDistance
        (fullSwitchChannel A B hA hB) ≤
      7540 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2 := by
  have hδ : 0 ≤ 3770 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) *
      ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2 := by
    positivity
  have h := projection_bound
    (TC.threeBatchChannel (circuit d m' N') A B hA hB) (fullSwitchChannel A B hA hB)
    (Kfull d m' N' A B) (fun q : I × J => switchKrausFull (A q.1) (B q.2))
    (circuit_map d m' N' A B hA hB) rfl
    (kbij d m' N' I J) (lam d m' N' A B) (lam_norm d m' N' A B hA hB)
    hδ (gram_defect d m' N' hm hmN A B hA hB)
  linarith

/-- **Three-batch error bound with `C₅ = 10⁴`** (Section 4 Theorem 5, UB plan §2.12 and
module 27 `three_batch_error`): for `d² ≤ m' + 1 ≤ N' + 1`, `circuit d m' N'` simulates
`SW[A,B]` for every `(A, B)` with half diamond error at most `10⁴ · a_A · a_B²`. -/
theorem three_batch_error (d m' N' : ℕ) [NeZero d] (hm : d ^ 2 ≤ m' + 1) (hmN : m' ≤ N')
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (TC.threeBatchChannel (circuit d m' N') A B hA hB).diamondTraceDistance
        (fullSwitchChannel A B hA hB) ≤
      10 ^ 4 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2 := by
  refine (three_batch_error_sharp d m' N' hm hmN A B hA hB).trans ?_
  have hmul : 7540 * (((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2) ≤
      10 ^ 4 * (((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- **Theorem 5 with the explicit constant `C₅ = 10⁴`** for arbitrary `m, N : ℕ` with
`d² ≤ m ≤ N` (used by `UBTheorems` in `simulation_upper_bound'` and case 2 of
`separate_budgets_upper'`). -/
theorem three_batch_exists (d m N : ℕ) [NeZero d] (hm : d ^ 2 ≤ m) (hmN : m ≤ N) :
    ∃ circ : TC.ThreeBatchData d m N,
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        (TC.threeBatchChannel circ A B hA hB).diamondTraceDistance
            (fullSwitchChannel A B hA hB) ≤
          10 ^ 4 * ((d : ℝ) ^ 2 / m) * ((d : ℝ) ^ 2 / N) ^ 2 := by
  have hd2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (Nat.pos_of_ne_zero (NeZero.ne d))
  cases m with
  | zero => omega
  | succ m' =>
    cases N with
    | zero => omega
    | succ N' =>
      refine ⟨circuit d m' N', fun A B hA hB => ?_⟩
      simpa only [Nat.cast_succ] using
        three_batch_error d m' N' hm (Nat.succ_le_succ_iff.mp hmN) A B hA hB

/-- **Theorem 5 (`three_batch_simulation'`, UB plan module 27)**: mirror of the frozen
`Indefinite.three_batch_simulation` using `TC.ThreeBatchData` and `TC.threeBatchChannel`, with
witness `C = 10⁴`. -/
theorem three_batch_simulation' :
    ∃ C : ℝ, ∀ (d m N : ℕ) [NeZero d], 2 ≤ d → d ^ 2 ≤ m → m ≤ N →
      ∃ circ : TC.ThreeBatchData d m N,
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          (TC.threeBatchChannel circ A B hA hB).diamondTraceDistance
              (fullSwitchChannel A B hA hB) ≤
            C * ((d : ℝ) ^ 2 / m) * ((d : ℝ) ^ 2 / N) ^ 2 :=
  ⟨10 ^ 4, fun d m N _ _ hm hmN => three_batch_exists d m N hm hmN⟩

end

end Indefinite.UB
