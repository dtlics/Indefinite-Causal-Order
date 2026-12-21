import Indefinite.LAppGoodSamples

/-!
# Telescoping bound on weighted sample estimates (`LAppTelescoping`, `[H10]`)

Deterministic telescoping bound for Lemma 10 (`[H10]`): on the good-sample event
`Good des pat T₀ K` of `LAppGoodSamples`, no reset occurs (`C_i = (1 + a S_i)⁻¹ ⪯ (4/3) I`),
consecutive weights satisfy the exact resolvent identity
`C_i - C_{i+1} = a C_i X_i C_i - a² C_i X_i C_{i+1} X_i C_i` (`Ci_sub_succ`), the shadow estimates
satisfy `X_g² = (n - 1) X_g + n I` (`shadow_sq`, `est_sq_eq`, `est_sq_le`), and summing over slots
yields `∑ i, C_i X_i C_i ⪯ (2 / λ) T₀ I` (`sum_CXC_le`, plus prefix, quadratic-form, trace, and
`Cu`/`Cv` forms for `LAppCountsDir`).

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:counts` ("From counts to Bell
tests", lines 122–129):
* "We chose the inverse in `C_i` so that weighted estimates telescope.  On every good sample
  `∑_i C_i X_i C_i ⪯ O(T_0) I`.  Indeed sum
  `C_i - C_{i+1} = a C_i X_i C_i - a² C_i X_i C_{i+1} X_i C_i`.
  Since `X_i² ⪯ (n - 1) X_i + n I`, one absorbs the coefficient `2 a (n - 1)` and pays
  `O(1/a + a n m) = O(T_0)`.  Here `a² n m = λ² n / b ≤ λ²`."
(Line 97 notes "Constants may depend on the fixed `λ`"; using `C_{i+1} ⪯ (4/3) I` on `Good` gives
the explicit constant `2 / λ` for `λ ≤ 1/4`.)

**Plan.**  Tier C outline Part 5.8 (row `LAppTelescoping`: imports `LAppGoodSamples`;
consumer `LAppCountsDir`), Part 6 row X10; lower-bound appendix outline claim `[H10]` (Part 1.D and
Part 2.D steps (1)–(4)) and §5.4 entry `LAppTelescoping` (`Ci_sub_succ`, `shadow_sq`,
`sum_CXC_le`).

## Names (plan → Lean)

| plan | here |
|---|---|
| `Ci_sub_succ` (`[H10]` (1)) | `Ci_sub_succ`, `Ci_sub_succ_on_good` |
| `shadow_sq` (`[H10]` (2)) | `shadow_sq`, `est_sq_eq`, `est_sq_le_inList`, `est_sq_le` |
| `sum_CXC_le` (`[H10]` (3)–(4)) | `sum_CXC_prefix_le`, `sum_CXC_prefix_le_of_card`, `sum_CXC_prefix_le_high`, `sum_CXC_Iic_le_high`, `sum_CXC_le`, `sum_CXC_le_countLE` |
| directional / density-matrix forms (`[H11]` (2)–(6)) | `re_quad_Ci_mulVec`, `sum_quad_CXC_le`, `sum_quad_CXC_Iic_le`, `trace_mul_Ci_est_Ci`, `sum_trace_CXC_le`, `sum_trace_CXC_Iic_le` |
| `Cu` / `Cv` list forms | `sum_Cu_estU_Cu_eq`, `sum_Cu_estU_Cu_le`, `sum_Cv_estV_Cv_le` |

## Conventions

* Everything here is purely deterministic on a record sequence `r : SampleSeq L des` (independent
  of the protocol boxes, input state, and record law).
* Because `Si` and `Ci` are indexed by `t : ℕ` (`LAppRecord`), for `i : Fin L` the next time is
  written `(i : ℕ) + 1` (never `Fin` addition).
* For `TC.HighParams cs k` with `L ≤ 2 HP.m`, `cs.lam ≤ 1/4`, and `K * cs.lam ≤ 1/4`, the
  telescoping bound has the explicit constant `(2 / cs.lam) * HP.T₀` (matching
  `LAppReserve.telescoping_sum_le` on the parallel branch).  Notice that this constant depends
  only on `cs.lam`, not on `K` (the `K` dependence in `LAppCountsDir` comes from adding the
  Freedman deviation `K T₀`, and keeping the telescoping constant independent of a tail level `u`
  also matches `LAppReserve` / FL15).
* Every statement holds at all edge cases: `k = 0` (`2^0 - 1 = 0`), `L = 0`, `t = 0`, `t ≥ L`,
  `a = 0`, unsampled slots `r i = none`, off-list slots `inList pat ℓ i = false`, `z = 0`, `Z = 0`.

## Consumers

* `LAppCountsDir` (`[H11]`):
  * `sum_CXC_le`, `sum_CXC_Iic_le_high`, `sum_CXC_le_countLE` for the Loewner bound on `Good`;
  * `re_quad_Ci_mulVec`, `sum_quad_CXC_le`, `sum_quad_CXC_Iic_le` paired with
    `LAppGoodSamples.freedman_est_vec` at `y i r := Ci des P.pattern HP.a ℓ i r *ᵥ z` (`M = 2`);
  * `trace_mul_Ci_est_Ci`, `sum_trace_CXC_le`, `sum_trace_CXC_Iic_le` for fixed density matrices
    `Z` (`[H11]` (5)) and the joint test at `A` (`[H11]` (6));
  * `sum_Cu_estU_Cu_le`, `sum_Cv_estV_Cv_le` for the `uA`/`uB` and shared `v` lists.

## Proof routes

* `est_sq_eq`: case split on `ℓ : SampleList` (`uA`, `uB`, `v`), `pat i`, and `x : SampleRec des`
  (`none`, `some (ku, kv)`).  On `none` or off-list slots, `est = 0` and both sides are `0`.  On
  sampled in-list slots, `est` is `shadow (des.g ku)`, `shadow (des.g kv)`, or
  `shadow (star (des.g kv))`; apply `shadow_sq` with `des.g_unit` or `des.conj.g_unit` and rewrite
  `Fintype.card (TC.Dat k) = 2 ^ k` via `LC.card_bits`.
* `Ci_sub_succ`: rewrite `Ci` at `i` and `(i : ℕ) + 1` by `Ci_of_le` using `h1`, `h2`.  Put
  `M₁ := 1 + (a : ℂ) • Si des pat ℓ i r` and `M₂ := 1 + (a : ℂ) • Si des pat ℓ ((i : ℕ) + 1) r`.
  By `Si_succ` (with `i.isLt`) and `smul_add`, `M₂ = M₁ + (a : ℂ) • est des pat ℓ i (r i)`.
  Both `M₁` and `M₂` are `PosDef` (`posDef_of_scalar_le` at `c = 2⁻¹`), hence `IsUnit.det`
  (`Matrix.isUnit_iff_isUnit_det`, `Matrix.PosDef.isUnit`), and `M₁⁻¹` has `IsUnit (M₁⁻¹).det`
  with `(M₁⁻¹)⁻¹ = M₁` (`Matrix.nonsing_inv_nonsing_inv`).  Apply `LC.LCResolventAux.diff_aux`
  with `K := M₁⁻¹`, `S := est des pat ℓ i (r i)`, `M := M₂`, `t := (a : ℂ)`.
* `sum_Ci_sub_succ`: induction on `t`.  Base `t = 0`: `Finset.filter` is empty and `Ci_zero` gives
  `1 - 1 = 0`.  Step `t + 1`: split on `ht : t < L`.  When `t < L`, the filter `{i | (i : ℕ) < t + 1}`
  is `insert ⟨t, ht⟩ (filter (· < t))` (with `⟨t, ht⟩ ∉ filter (· < t)`), so `Finset.sum_insert`
  and the induction hypothesis give `(C_t - C_{t+1}) + (1 - C_t) = 1 - C_{t+1}`.  When `L ≤ t`,
  both filters equal `Finset.univ` and `Ci_eq_of_ge` gives `C_{t+1} = C_L = C_t`.
* `step_CXC_le`: note `(2⁻¹ : ℂ) • 1 ≤ ((3/4 : ℝ) : ℂ) • 1` (`LAppGoodSamplesAux.smul_one_le_smul_one`),
  so `Ci_sub_succ` applies and `Ci_of_le` + `LC.inv_le_of_scalar_le (by norm_num : (0:ℝ) < 3/4)`
  give `C_i ≤ (4/3) • 1` and `C_{i+1} ≤ (4/3) • 1`.  Congruence `TC.conjTranspose_mul_mul_le` on
  `C_{i+1} ≤ (4/3) • 1` with `T := X_i * C_i` (`Tᴴ = C_i * X_i` by `Ci_isHermitian` and
  `est_isHermitian`) gives `C_i * X_i * C_{i+1} * X_i * C_i ≤ (4/3) • (C_i * X_i ^ 2 * C_i)`.
  Congruence by `C_i` on `est_sq_le_inList` gives
  `C_i * X_i ^ 2 * C_i ≤ ((2:ℂ)^k - 1) • (C_i * X_i * C_i) + if inList then (2:ℂ)^k • (C_i * C_i) else 0`.
  Since `0 ≤ C_i ≤ (4/3) • 1`, `mul_le_smul_one_of_commute` with `Commute.refl C_i` gives
  `C_i * C_i ≤ (16/9) • 1`.  Combine, scale by `a² ≥ 0` (`QIT.cMatrix_ofReal_smul_le_smul`),
  substitute `Ci_sub_succ`, and move `((4/3) * a² * (2^k - 1)) • (C_i * X_i * C_i)` to the left.
* `sum_CXC_prefix_le`: on `hr : r ∈ Good des pat T₀ K`, `one_add_Si_ge_on_good` gives the `(3/4) • 1`
  lower bound at every time, so `step_CXC_le` applies to every `i : Fin L`.  Sum over
  `Finset.univ.filter (fun i : Fin L => (i : ℕ) < t)` (via `Matrix.le_iff`, `Finset.sum_sub_distrib`,
  `Matrix.posSemidef_sum`, `Finset.smul_sum`), rewrite `∑ (C_i - C_{i+1}) = 1 - C_t ≤ 1`
  (`sum_Ci_sub_succ`, `Ci_posDef`), bound the indicator sum by
  `((Finset.univ.filter fun j => inList pat ℓ j = true).card : ℝ) * ((64/27) * a² * 2^k) • 1`
  (`Finset.sum_ite`, `Finset.card_le_card`), and multiply both sides by the positive real inverse
  `(a * (1 - (4/3) * a * (2^k - 1)))⁻¹` (`QIT.cMatrix_ofReal_smul_le_smul`).
* `sum_CXC_prefix_le_of_card`: apply `sum_CXC_prefix_le` with `a := HP.a` (`HP.a_pos`), checking
  `HP.a * (K * HP.T₀) = K * cs.lam ≤ 1/4` (`div_mul_cancel₀`), `HP.a * (2:ℝ)^k = cs.lam / HP.b ≤ cs.lam ≤ 1/4`
  (`HP.one_le_b`), so `(4/3) * HP.a * (2^k - 1) ≤ 1/3 < 1` and `1 - (4/3) * HP.a * (2^k - 1) ≥ 2/3`.
  For the numerator, `hcard` + `HP.hm` + `HP.n_le_b` give
  `HP.a ^ 2 * 2^k * card ≤ 2 * cs.lam ^ 2 * (2^k / HP.b) ≤ 2 * cs.lam ^ 2 ≤ 1/8`, so
  `1 + (64/27) * HP.a ^ 2 * 2^k * card ≤ 35/27 ≤ 4/3`.  Hence the quotient is
  `≤ (4/3) / ((2/3) * HP.a) = 2 / HP.a = (2 / cs.lam) * HP.T₀`, and `LAppGoodSamplesAux.smul_one_le_smul_one`
  concludes.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Basic boundary identities for `Si` and `Ci` -/

section Boundary

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- At time `0`, `S_0 = 0`, so no reset occurs and `C_0 = 1`. -/
@[simp] theorem Ci_zero (a : ℝ) (ℓ : SampleList) (r : SampleSeq L des) :
    Ci des pat a ℓ 0 r = 1 := by
  have h1 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ 0 r := by
    rw [Si_zero, smul_zero, add_zero]
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using
      LAppGoodSamplesAux.smul_one_le_smul_one (ι := TC.Dat k) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
  rw [Ci_of_le des pat a ℓ 0 r h1, Si_zero, smul_zero, add_zero, inv_one]

/-- For `L ≤ t`, `Si des pat ℓ t r = Si des pat ℓ L r` (every `j : Fin L` has `(j : ℕ) < L`). -/
theorem Si_eq_of_ge (ℓ : SampleList) {t : ℕ} (ht : L ≤ t) (r : SampleSeq L des) :
    Si des pat ℓ t r = Si des pat ℓ L r := by
  unfold Si
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => j.isLt, fun hj => lt_of_lt_of_le hj ht⟩

/-- For `L ≤ t`, `Ci des pat a ℓ t r = Ci des pat a ℓ L r`. -/
theorem Ci_eq_of_ge (a : ℝ) (ℓ : SampleList) {t : ℕ} (ht : L ≤ t) (r : SampleSeq L des) :
    Ci des pat a ℓ t r = Ci des pat a ℓ L r := by
  unfold Ci
  rw [Si_eq_of_ge des pat ℓ ht r]

end Boundary

/-! ### Shadow-square identity and one-step resolvent identity (`[H10]` (1)–(2)) -/

section Identities

/-- **Shadow square identity** (`[H10]` (2); plan §5.4 `shadow_sq`): for every unit vector `g`,
`X_g² = (n - 1) X_g + n I`. -/
theorem shadow_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    shadow g ^ 2 = ((Fintype.card ι : ℂ) - 1) • shadow g + (Fintype.card ι : ℂ) • 1 := by
  rw [sq]
  exact shadow_mul_self hg

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- **Exact square of a list estimate** (`[H10]` (2)): equals `(2^k - 1) X_i + 2^k I` when slot
`i` is in list `ℓ` and sampled, and `0` otherwise. -/
theorem est_sq_eq (ℓ : SampleList) (i : Fin L) (x : SampleRec des) :
    est des pat ℓ i x ^ 2 =
      ((2 : ℂ) ^ k - 1) • est des pat ℓ i x +
        if inList pat ℓ i = true ∧ x.isSome = true then
          ((2 : ℂ) ^ k) • (1 : CMatrix (TC.Dat k))
        else 0 := by
  have hcard : (Fintype.card (TC.Dat k) : ℂ) = (2 : ℂ) ^ k := by
    rw [LC.card_bits, Nat.cast_pow, Nat.cast_ofNat]
  have hU : ∀ g : TC.Dat k → ℂ, star g ⬝ᵥ g = 1 →
      shadow g ^ 2 = ((2 : ℂ) ^ k - 1) • shadow g + ((2 : ℂ) ^ k) • (1 : CMatrix (TC.Dat k)) :=
    fun g hg => by simpa [hcard] using shadow_sq hg
  cases ℓ with
  | uA =>
    cases x with
    | none => simp [est, estU, inList]
    | some p =>
      cases hp : pat i
      · simp only [est, estU, inList, hp, Bool.false_eq_true, Bool.not_false, Option.isSome_some,
          and_self, if_true, if_false]
        exact hU _ (des.g_unit p.1)
      · simp [est, inList, hp]
  | uB =>
    cases x with
    | none => simp [est, estU, inList]
    | some p =>
      cases hp : pat i
      · simp [est, inList, hp]
      · simp only [est, estU, inList, hp, Option.isSome_some, and_self, if_true]
        exact hU _ (des.g_unit p.1)
  | v =>
    cases x with
    | none => simp [est, estV, inList]
    | some p =>
      cases hp : pat i
      · simp only [est, estV, inList, hp, Bool.false_eq_true, Option.isSome_some, and_self,
          if_true, if_false]
        exact hU _ (des.g_unit p.2)
      · simp only [est, estV, inList, hp, Option.isSome_some, and_self, if_true]
        exact hU _ (by simpa [Design.conj_g] using des.conj.g_unit p.2)

/-- Loewner square bound on a list estimate carrying the list indicator `inList pat ℓ i`. -/
theorem est_sq_le_inList (ℓ : SampleList) (i : Fin L) (x : SampleRec des) :
    est des pat ℓ i x ^ 2 ≤
      ((2 : ℂ) ^ k - 1) • est des pat ℓ i x +
        if inList pat ℓ i = true then ((2 : ℂ) ^ k) • (1 : CMatrix (TC.Dat k)) else 0 := by
  rw [est_sq_eq des pat ℓ i x]
  refine add_le_add le_rfl ?_
  have h2 : (0 : CMatrix (TC.Dat k)) ≤ ((2 : ℂ) ^ k) • (1 : CMatrix (TC.Dat k)) := by
    have h0 : (0 : ℂ) ≤ (2 : ℂ) ^ k := by simp
    exact (Matrix.PosSemidef.one.smul h0).nonneg
  split_ifs with h1 h2' h3
  · exact le_rfl
  · exact absurd h1.1 h2'
  · exact h2
  · exact le_rfl

/-- **Unconditioned Loewner square bound** (`sampling.tex` `app:counts`):
`X_i² ⪯ (n - 1) X_i + n I` at every slot `i` and every record `x` (including unsampled and
off-list slots where `X_i = 0`). -/
theorem est_sq_le (ℓ : SampleList) (i : Fin L) (x : SampleRec des) :
    est des pat ℓ i x ^ 2 ≤
      ((2 : ℂ) ^ k - 1) • est des pat ℓ i x + ((2 : ℂ) ^ k) • (1 : CMatrix (TC.Dat k)) := by
  refine (est_sq_le_inList des pat ℓ i x).trans (add_le_add le_rfl ?_)
  split_ifs
  · exact le_rfl
  · have h0 : (0 : ℂ) ≤ (2 : ℂ) ^ k := by simp
    exact (Matrix.PosSemidef.one.smul h0).nonneg

/-- **Exact one-step resolvent identity** (`[H10]` (1); plan §5.4 `Ci_sub_succ`):
whenever no reset occurs at times `i` and `i + 1`,
`C_i - C_{i+1} = a C_i X_i C_i - a² C_i X_i C_{i+1} X_i C_i`. -/
theorem Ci_sub_succ (a : ℝ) (ℓ : SampleList) (i : Fin L) (r : SampleSeq L des)
    (h1 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ i r)
    (h2 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ ((i : ℕ) + 1) r) :
    Ci des pat a ℓ i r - Ci des pat a ℓ ((i : ℕ) + 1) r =
      (a : ℂ) • (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) -
      (a : ℂ) ^ 2 • (Ci des pat a ℓ i r * est des pat ℓ i (r i) *
        Ci des pat a ℓ ((i : ℕ) + 1) r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) := by
  rw [Ci_of_le des pat a ℓ i r h1, Ci_of_le des pat a ℓ ((i : ℕ) + 1) r h2]
  set M₁ : CMatrix (TC.Dat k) := 1 + (a : ℂ) • Si des pat ℓ i r
  set M₂ : CMatrix (TC.Dat k) := 1 + (a : ℂ) • Si des pat ℓ ((i : ℕ) + 1) r
  have hM₁pd : M₁.PosDef :=
    posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹)
      (by simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using h1)
  have hM₂pd : M₂.PosDef :=
    posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹)
      (by simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using h2)
  have hM₁d : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det _).1 hM₁pd.isUnit
  have hM₂d : IsUnit M₂.det := (Matrix.isUnit_iff_isUnit_det _).1 hM₂pd.isUnit
  have hM : M₁ + (a : ℂ) • est des pat ℓ i (r i) = M₂ := by
    change 1 + (a : ℂ) • Si des pat ℓ i r + (a : ℂ) • est des pat ℓ i (r i) =
      1 + (a : ℂ) • Si des pat ℓ ((i : ℕ) + 1) r
    rw [Si_succ des pat ℓ i r, dif_pos i.isLt, smul_add, add_assoc]
  set K : CMatrix (TC.Dat k) := M₁⁻¹
  set S : CMatrix (TC.Dat k) := est des pat ℓ i (r i)
  have hKM : K * M₂ = 1 + (a : ℂ) • (K * S) := by
    rw [← hM, Matrix.mul_add, Matrix.nonsing_inv_mul (A := M₁) hM₁d, Matrix.mul_smul]
  have hMK : M₂ * K = 1 + (a : ℂ) • (S * K) := by
    rw [← hM, Matrix.add_mul, Matrix.mul_nonsing_inv (A := M₁) hM₁d, Matrix.smul_mul]
  have e1 : K - M₂⁻¹ = (a : ℂ) • (K * S * M₂⁻¹) := by
    have h : K * M₂ * M₂⁻¹ = M₂⁻¹ + (a : ℂ) • (K * S * M₂⁻¹) := by
      rw [hKM, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (A := M₂) hM₂d, Matrix.mul_one] at h
    exact sub_eq_iff_eq_add'.2 h
  have e2 : M₂⁻¹ = K - (a : ℂ) • (M₂⁻¹ * S * K) := by
    have h : M₂⁻¹ * (M₂ * K) = M₂⁻¹ + (a : ℂ) • (M₂⁻¹ * S * K) := by
      rw [hMK, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (A := M₂) hM₂d, Matrix.one_mul] at h
    exact eq_sub_of_add_eq h.symm
  calc K - M₂⁻¹ = (a : ℂ) • (K * S * M₂⁻¹) := e1
    _ = (a : ℂ) • (K * S * (K - (a : ℂ) • (M₂⁻¹ * S * K))) := by rw [← e2]
    _ = (a : ℂ) • (K * S * K) - (a : ℂ) ^ 2 • (K * S * M₂⁻¹ * S * K) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, pow_two]
        simp only [Matrix.mul_assoc]

/-- `Ci_sub_succ` specialized to the good-sample event `Good des pat T₀ K`. -/
theorem Ci_sub_succ_on_good {T₀ K a : ℝ} (ha : 0 ≤ a) (hα : a * (K * T₀) ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (i : Fin L) :
    Ci des pat a ℓ i r - Ci des pat a ℓ ((i : ℕ) + 1) r =
      (a : ℂ) • (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) -
      (a : ℂ) ^ 2 • (Ci des pat a ℓ i r * est des pat ℓ i (r i) *
        Ci des pat a ℓ ((i : ℕ) + 1) r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) := by
  have h12 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ ((3 / 4 : ℝ) : ℂ) • 1 := by
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using
      LAppGoodSamplesAux.smul_one_le_smul_one (ι := TC.Dat k) (by norm_num : (2⁻¹ : ℝ) ≤ 3 / 4)
  exact Ci_sub_succ des pat a ℓ i r
    (h12.trans (one_add_Si_ge_on_good des pat ha hα hr ℓ i))
    (h12.trans (one_add_Si_ge_on_good des pat ha hα hr ℓ ((i : ℕ) + 1)))

/-- **Telescoping sum of consecutive weights**: for every `t : ℕ` (including `t = 0` and `t ≥ L`),
`∑_{i < t} (C_i - C_{i+1}) = 1 - C_t`. -/
theorem sum_Ci_sub_succ (a : ℝ) (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < t),
        (Ci des pat a ℓ i r - Ci des pat a ℓ ((i : ℕ) + 1) r) =
      1 - Ci des pat a ℓ t r := by
  induction t with
  | zero =>
    simp [Ci_zero]
  | succ t ih =>
    by_cases ht : t < L
    · have hfilt : Finset.univ.filter (fun i : Fin L => (i : ℕ) < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin L => (i : ℕ) < t)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Nat.lt_succ_iff]
        omega
      have hmem : (⟨t, ht⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => (i : ℕ) < t) := by
        simp
      rw [hfilt, Finset.sum_insert hmem, ih]
      abel
    · have hge : L ≤ t := Nat.le_of_not_lt ht
      have hfilt : Finset.univ.filter (fun i : Fin L => (i : ℕ) < t + 1) =
          Finset.univ.filter (fun i : Fin L => (i : ℕ) < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => lt_of_lt_of_le i.isLt hge, fun h => Nat.lt_succ_of_lt h⟩
      rw [hfilt, ih, Ci_eq_of_ge des pat a ℓ (Nat.le_succ_of_le hge) r,
        Ci_eq_of_ge des pat a ℓ hge r]

end Identities

/-! ### Telescoping Loewner bounds (`[H10]` (3)–(4)) -/

section Telescoping

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- **One-step Loewner telescoping bound** (`[H10]` (3)): whenever `I + a S_i ⪰ (3/4) I` and
`I + a S_{i+1} ⪰ (3/4) I` (with `0 ≤ a`),
`a (1 - (4/3) a (2^k - 1)) C_i X_i C_i ⪯ (C_i - C_{i+1}) + 1_{i ∈ ℓ} · (64/27) a² 2^k I`. -/
theorem step_CXC_le {a : ℝ} (ha : 0 ≤ a) (ℓ : SampleList) (i : Fin L) (r : SampleSeq L des)
    (h1 : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ i r)
    (h2 : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (a : ℂ) • Si des pat ℓ ((i : ℕ) + 1) r) :
    ((a * (1 - (4 / 3 : ℝ) * a * ((2 : ℝ) ^ k - 1)) : ℝ) : ℂ) •
        (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) ≤
      (Ci des pat a ℓ i r - Ci des pat a ℓ ((i : ℕ) + 1) r) +
        if inList pat ℓ i = true then
          (((64 / 27 : ℝ) * a ^ 2 * (2 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))
        else 0 := by
  have h12 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ ((3 / 4 : ℝ) : ℂ) • 1 := by
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using
      LAppGoodSamplesAux.smul_one_le_smul_one (ι := TC.Dat k) (by norm_num : (2⁻¹ : ℝ) ≤ 3 / 4)
  have hdiff := Ci_sub_succ des pat a ℓ i r (h12.trans h1) (h12.trans h2)
  set C₁ : CMatrix (TC.Dat k) := Ci des pat a ℓ i r
  set C₂ : CMatrix (TC.Dat k) := Ci des pat a ℓ ((i : ℕ) + 1) r
  set X : CMatrix (TC.Dat k) := est des pat ℓ i (r i)
  have hC₁le : C₁ ≤ ((4 / 3 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    change Ci des pat a ℓ i r ≤ _
    rw [Ci_of_le des pat a ℓ i r (h12.trans h1)]
    have h := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) h1
    simpa [show ((3 / 4 : ℝ)⁻¹ : ℝ) = 4 / 3 by norm_num] using h
  have hC₂le : C₂ ≤ ((4 / 3 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    change Ci des pat a ℓ ((i : ℕ) + 1) r ≤ _
    rw [Ci_of_le des pat a ℓ ((i : ℕ) + 1) r (h12.trans h2)]
    have h := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) h2
    simpa [show ((3 / 4 : ℝ)⁻¹ : ℝ) = 4 / 3 by norm_num] using h
  have hC₁h : C₁ᴴ = C₁ := (Ci_isHermitian des pat a ℓ i r).eq
  have hXh : Xᴴ = X := (est_isHermitian des pat ℓ i (r i)).eq
  -- Step 1: `C₁ X C₂ X C₁ ⪯ (4/3) C₁ X² C₁`.
  have hstep1 : C₁ * X * C₂ * X * C₁ ≤ ((4 / 3 : ℝ) : ℂ) • (C₁ * X ^ 2 * C₁) := by
    have h := TC.conjTranspose_mul_mul_le hC₂le (X * C₁)
    rw [Matrix.conjTranspose_mul, hC₁h, hXh] at h
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sq, Matrix.mul_assoc] using h
  -- Step 2: `C₁ X² C₁ ⪯ (2^k - 1) C₁ X C₁ + 1_{i ∈ ℓ} · (16/9) · 2^k I`.
  have hC₁sq : C₁ * C₁ ≤ ((16 / 9 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have h := mul_le_smul_one_of_commute (by norm_num : (0 : ℝ) ≤ 4 / 3) hC₁le
      (Ci_posDef des pat a ℓ i r).posSemidef.nonneg hC₁le (Commute.refl C₁)
    simpa [show (4 / 3 : ℝ) * (4 / 3) = 16 / 9 by norm_num] using h
  have hstep2 : C₁ * X ^ 2 * C₁ ≤
      (((2 : ℝ) ^ k - 1 : ℝ) : ℂ) • (C₁ * X * C₁) +
        if inList pat ℓ i = true then
          (((16 / 9 : ℝ) * (2 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))
        else 0 := by
    have h := TC.conjTranspose_mul_mul_le (est_sq_le_inList des pat ℓ i (r i)) C₁
    rw [hC₁h] at h
    refine h.trans ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hc1 : ((2 : ℂ) ^ k - 1) = (((2 : ℝ) ^ k - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc1]
    refine add_le_add le_rfl ?_
    split_ifs
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      have h2 : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [h2]
      have hsmul := QIT.cMatrix_ofReal_smul_le_smul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) hC₁sq
      rw [smul_smul, ← Complex.ofReal_mul] at hsmul
      simpa [mul_comm] using hsmul
    · simp
  -- Step 3: combine steps 1 and 2 and scale by `a² ≥ 0`.
  have hstep3 : (a : ℂ) ^ 2 • (C₁ * X * C₂ * X * C₁) ≤
      (((4 / 3 : ℝ) * a ^ 2 * ((2 : ℝ) ^ k - 1) : ℝ) : ℂ) • (C₁ * X * C₁) +
        if inList pat ℓ i = true then
          (((64 / 27 : ℝ) * a ^ 2 * (2 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))
        else 0 := by
    have hcomb := hstep1.trans (QIT.cMatrix_ofReal_smul_le_smul (by norm_num : (0 : ℝ) ≤ 4 / 3) hstep2)
    have hsc := QIT.cMatrix_ofReal_smul_le_smul (sq_nonneg a) hcomb
    rw [Complex.ofReal_pow] at hsc
    refine hsc.trans_eq ?_
    split_ifs
    · simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    · simp only [add_zero, smul_smul, ← Complex.ofReal_mul]
      congr 1
      push_cast
      ring
  -- Step 4: substitute `Ci_sub_succ` and rearrange.
  have hlhs : ((a * (1 - (4 / 3 : ℝ) * a * ((2 : ℝ) ^ k - 1)) : ℝ) : ℂ) • (C₁ * X * C₁) =
      (a : ℂ) • (C₁ * X * C₁) -
        (((4 / 3 : ℝ) * a ^ 2 * ((2 : ℝ) ^ k - 1) : ℝ) : ℂ) • (C₁ * X * C₁) := by
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  rw [Matrix.le_iff] at hstep3 ⊢
  convert hstep3 using 1
  rw [hlhs, hdiff]
  abel

/-- **General prefix telescoping bound** (`[H10]` (3)–(4)): on `Good des pat T₀ K`, for any
`0 < a` with `a (K T₀) ≤ 1/4` and `(4/3) a (2^k - 1) < 1`, and any time `t : ℕ`,
`∑_{i < t} C_i X_i C_i ⪯ ((1 + (64/27) a² 2^k M_ℓ) / (a (1 - (4/3) a (2^k - 1)))) I`,
where `M_ℓ = #{j : Fin L | inList pat ℓ j = true}`. -/
theorem sum_CXC_prefix_le {T₀ K a : ℝ} (ha : 0 < a) (hα : a * (K * T₀) ≤ 1 / 4)
    (hsmall : (4 / 3 : ℝ) * a * ((2 : ℝ) ^ k - 1) < 1)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < t),
        Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r ≤
      (((1 + (64 / 27 : ℝ) * a ^ 2 * (2 : ℝ) ^ k *
          ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ)) /
        (a * (1 - (4 / 3 : ℝ) * a * ((2 : ℝ) ^ k - 1))) : ℝ) : ℂ) •
        (1 : CMatrix (TC.Dat k)) := by
  set S : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => (i : ℕ) < t)
  set c : ℝ := a * (1 - (4 / 3 : ℝ) * a * ((2 : ℝ) ^ k - 1))
  set d : ℝ := (64 / 27 : ℝ) * a ^ 2 * (2 : ℝ) ^ k
  have hc : 0 < c := mul_pos ha (by linarith)
  have hd : 0 ≤ d := by positivity
  -- Sum `step_CXC_le` over `S`.
  have hsum : (c : ℂ) • ∑ i ∈ S,
        Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r ≤
      ∑ i ∈ S, (Ci des pat a ℓ i r - Ci des pat a ℓ ((i : ℕ) + 1) r) +
        ∑ i ∈ S, if inList pat ℓ i = true then
          (d : ℂ) • (1 : CMatrix (TC.Dat k)) else 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, Matrix.le_iff, ← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum S fun i _ => ?_
    rw [← Matrix.le_iff]
    exact step_CXC_le des pat ha.le ℓ i r
      (one_add_Si_ge_on_good des pat ha.le hα hr ℓ i)
      (one_add_Si_ge_on_good des pat ha.le hα hr ℓ ((i : ℕ) + 1))
  -- Telescope the first sum: `1 - C_t ≤ 1`.
  have htel : ∑ i ∈ S, (Ci des pat a ℓ i r - Ci des pat a ℓ ((i : ℕ) + 1) r) ≤
      (1 : CMatrix (TC.Dat k)) := by
    rw [sum_Ci_sub_succ des pat a ℓ t r]
    exact sub_le_self 1 (Ci_posDef des pat a ℓ t r).posSemidef.nonneg
  -- Bound the indicator sum by `M_ℓ * d • 1`.
  have hite : ∑ i ∈ S, (if inList pat ℓ i = true then
        (d : ℂ) • (1 : CMatrix (TC.Dat k)) else 0) ≤
      ((d * ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) : ℝ) : ℂ) •
        (1 : CMatrix (TC.Dat k)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have hcard : (S.filter fun i : Fin L => inList pat ℓ i = true).card ≤
        (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card :=
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
    have hle : ((S.filter fun i : Fin L => inList pat ℓ i = true).card : ℝ) * d ≤
        d * ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) := by
      have hcardR : ((S.filter fun i : Fin L => inList pat ℓ i = true).card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) := by
        exact_mod_cast hcard
      nlinarith
    have h := LAppGoodSamplesAux.smul_one_le_smul_one (ι := TC.Dat k) hle
    simpa [Complex.ofReal_mul] using h
  -- Combine and divide by `c > 0`.
  have hcomb : (c : ℂ) • ∑ i ∈ S,
        Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r ≤
      ((1 + d * ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) : ℝ) : ℂ) •
        (1 : CMatrix (TC.Dat k)) := by
    refine hsum.trans ((add_le_add htel hite).trans_eq ?_)
    push_cast
    rw [add_smul, one_smul]
  have hdiv := QIT.cMatrix_ofReal_smul_le_smul (inv_nonneg.2 hc.le) hcomb
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne',
    Complex.ofReal_one, one_smul, ← div_eq_inv_mul] at hdiv
  exact hdiv

/-- **Prefix telescoping bound for `TC.HighParams`** assuming only that the list `ℓ` has at most
`2 m` slots: on `Good des pat HP.T₀ K` with `cs.lam ≤ 1/4` and `K * cs.lam ≤ 1/4`,
`∑_{i < t} C_i X_i C_i ⪯ (2 / λ) T₀ I` for every `t : ℕ`. -/
theorem sum_CXC_prefix_le_of_card {cs : TC.HighConsts} (HP : TC.HighParams cs k) (ℓ : SampleList)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < t),
        Ci des pat HP.a ℓ i r * est des pat ℓ i (r i) * Ci des pat HP.a ℓ i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlam_eq : HP.a * HP.T₀ = cs.lam := div_mul_cancel₀ cs.lam HP.T₀_pos.ne'
  have hα : HP.a * (K * HP.T₀) ≤ 1 / 4 := by
    have heq : HP.a * (K * HP.T₀) = K * cs.lam := by
      calc HP.a * (K * HP.T₀) = K * (HP.a * HP.T₀) := by ring
        _ = K * cs.lam := by rw [hlam_eq]
    linarith
  have han : HP.a * (2 : ℝ) ^ k = cs.lam / HP.b := by
    rw [TC.HighParams.a, TC.HighParams.T₀]
    field_simp [HP.b_pos.ne', h2.ne']
  have han_le : HP.a * (2 : ℝ) ^ k ≤ cs.lam := by
    rw [han]
    exact div_le_self cs.lam_pos.le HP.one_le_b
  have hsmall_le : (4 / 3 : ℝ) * HP.a * ((2 : ℝ) ^ k - 1) ≤ 1 / 3 := by
    have ha := HP.a_pos
    nlinarith
  have hsmall : (4 / 3 : ℝ) * HP.a * ((2 : ℝ) ^ k - 1) < 1 := by linarith
  refine (sum_CXC_prefix_le des pat HP.a_pos hα hsmall hr ℓ t).trans ?_
  refine LAppGoodSamplesAux.smul_one_le_smul_one ?_
  -- Numerator bound: `a² * 2^k * card ≤ 2 * λ² ≤ 1/8`.
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hcardR : ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) ≤
      2 * (HP.b * (4 : ℝ) ^ k) := by
    calc ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ)
        ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hcard
      _ = 2 * (HP.b * (4 : ℝ) ^ k) := by rw [HP.hm]
  have hprod : HP.a ^ 2 * (2 : ℝ) ^ k *
      ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) ≤ 1 / 8 := by
    calc HP.a ^ 2 * (2 : ℝ) ^ k *
          ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ)
        ≤ HP.a ^ 2 * (2 : ℝ) ^ k * (2 * (HP.b * (4 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hcardR (by positivity)
      _ = 2 * cs.lam ^ 2 * ((2 : ℝ) ^ k / HP.b) := by
          rw [TC.HighParams.a, TC.HighParams.T₀, h4]
          field_simp [HP.b_pos.ne', h2.ne']
      _ ≤ 2 * cs.lam ^ 2 * 1 := by
          have hdiv : (2 : ℝ) ^ k / HP.b ≤ 1 := (div_le_one HP.b_pos).2 HP.n_le_b
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ 1 / 8 := by
          have hlam0 := cs.lam_pos
          nlinarith
  have hnum : 1 + (64 / 27 : ℝ) * HP.a ^ 2 * (2 : ℝ) ^ k *
      ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) ≤ 4 / 3 := by
    linarith
  have hden : (2 / 3 : ℝ) * HP.a ≤ HP.a * (1 - (4 / 3 : ℝ) * HP.a * ((2 : ℝ) ^ k - 1)) := by
    have ha := HP.a_pos
    nlinarith
  calc (1 + (64 / 27 : ℝ) * HP.a ^ 2 * (2 : ℝ) ^ k *
          ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ)) /
        (HP.a * (1 - (4 / 3 : ℝ) * HP.a * ((2 : ℝ) ^ k - 1)))
      ≤ (4 / 3 : ℝ) / ((2 / 3 : ℝ) * HP.a) :=
        div_le_div₀ (by norm_num) hnum (mul_pos (by norm_num) HP.a_pos) hden
    _ = 2 / HP.a := by
        field_simp [HP.a_pos.ne']
        ring
    _ = (2 / cs.lam) * HP.T₀ := by
        rw [TC.HighParams.a]
        field_simp [cs.lam_pos.ne', HP.T₀_pos.ne']

/-- Prefix telescoping bound for `TC.HighParams` when `L ≤ 2 m`. -/
theorem sum_CXC_prefix_le_high {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < t),
        Ci des pat HP.a ℓ i r * est des pat ℓ i (r i) * Ci des pat HP.a ℓ i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  exact sum_CXC_prefix_le_of_card des pat HP ℓ hcard hlam hKlam hr t

/-- Initial-segment (`Finset.Iic j`) telescoping bound for `TC.HighParams`, matching
`LAppGoodSamples.freedman_est_vec`. -/
theorem sum_CXC_Iic_le_high {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) (j : Fin L) :
    ∑ i ∈ Finset.Iic j,
        Ci des pat HP.a ℓ i r * est des pat ℓ i (r i) * Ci des pat HP.a ℓ i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have hset : Finset.Iic j = Finset.univ.filter (fun i : Fin L => (i : ℕ) < (j : ℕ) + 1) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
      Nat.lt_succ_iff]
  rw [hset]
  exact sum_CXC_prefix_le_high des pat HP hL hlam hKlam hr ℓ ((j : ℕ) + 1)

/-- **`sum_CXC_le`** (plan §5.4, `[H10]`): on `Good des pat HP.T₀ K`, for `L ≤ 2 m`, `λ ≤ 1/4`,
and `K λ ≤ 1/4`, the weighted sample estimates telescope:
`∑ i : Fin L, C_i X_i C_i ⪯ (2 / λ) T₀ I`. -/
theorem sum_CXC_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) :
    ∑ i : Fin L, Ci des pat HP.a ℓ i r * est des pat ℓ i (r i) * Ci des pat HP.a ℓ i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have hset : (Finset.univ : Finset (Fin L)) =
      Finset.univ.filter (fun i : Fin L => (i : ℕ) < L) := by
    ext i
    simp
  rw [hset]
  exact sum_CXC_prefix_le_high des pat HP hL hlam hKlam hr ℓ L

/-- `sum_CXC_le` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem sum_CXC_le_countLE {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq P.L des} (hr : r ∈ Good des P.pattern HP.T₀ K) (ℓ : SampleList) :
    ∑ i : Fin P.L,
        Ci des P.pattern HP.a ℓ i r * est des P.pattern ℓ i (r i) *
          Ci des P.pattern HP.a ℓ i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have hL : P.L ≤ 2 * HP.m := by
    have h1 := P.countA_add_countB
    have h2 := HP.ℓ_le_m
    have h3 := hc.countA_le
    have h4 := hc.countB_le
    omega
  exact sum_CXC_le des P.pattern HP hL hlam hKlam hr ℓ

end Telescoping

/-! ### Consumer corollaries for `LAppCountsDir` (`[H11]` (2)–(6)) -/

section CountsDirAPI

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- Quadratic-form rewrite connecting `LAppGoodSamples.freedman_est_vec` at `y i r = C_i z`
with `C_i X_i C_i`: `Re ((C_i z)† X_i (C_i z)) = Re (z† (C_i X_i C_i) z)`. -/
theorem re_quad_Ci_mulVec (a : ℝ) (ℓ : SampleList) (i : Fin L) (r : SampleSeq L des)
    (z : TC.Dat k → ℂ) :
    (star (Ci des pat a ℓ i r *ᵥ z) ⬝ᵥ
        (est des pat ℓ i (r i) *ᵥ (Ci des pat a ℓ i r *ᵥ z))).re =
      (star z ⬝ᵥ
        ((Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) *ᵥ z)).re := by
  congr 1
  rw [Matrix.star_mulVec, (Ci_isHermitian des pat a ℓ i r).eq, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Directional telescoping bound** (`[H11]` (3)): on `Good des pat HP.T₀ K`,
`∑_i Re ((C_i z)† X_i (C_i z)) ≤ (2 / λ) T₀ ‖z‖²` for every vector `z`. -/
theorem sum_quad_CXC_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList)
    (z : TC.Dat k → ℂ) :
    ∑ i : Fin L,
        (star (Ci des pat HP.a ℓ i r *ᵥ z) ⬝ᵥ
          (est des pat ℓ i (r i) *ᵥ (Ci des pat HP.a ℓ i r *ᵥ z))).re ≤
      ((2 / cs.lam) * HP.T₀) * ∑ a, ‖z a‖ ^ 2 := by
  have h := TC.re_dotProduct_mulVec_le_of_le (sum_CXC_le des pat HP hL hlam hKlam hr ℓ) z
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h
  exact (Finset.sum_congr rfl fun i _ => re_quad_Ci_mulVec des pat HP.a ℓ i r z).trans_le h

/-- Initial-segment directional telescoping bound (`Finset.Iic j`, matching
`LAppGoodSamples.freedman_est_vec`). -/
theorem sum_quad_CXC_Iic_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) (j : Fin L)
    (z : TC.Dat k → ℂ) :
    ∑ i ∈ Finset.Iic j,
        (star (Ci des pat HP.a ℓ i r *ᵥ z) ⬝ᵥ
          (est des pat ℓ i (r i) *ᵥ (Ci des pat HP.a ℓ i r *ᵥ z))).re ≤
      ((2 / cs.lam) * HP.T₀) * ∑ a, ‖z a‖ ^ 2 := by
  have h := TC.re_dotProduct_mulVec_le_of_le (sum_CXC_Iic_le_high des pat HP hL hlam hKlam hr ℓ j) z
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h
  exact (Finset.sum_congr rfl fun i _ => re_quad_Ci_mulVec des pat HP.a ℓ i r z).trans_le h

/-- Cyclic trace rewrite for density-matrix tests (`[H11]` (5)–(6)):
`Tr (Z (C_i X_i C_i)) = Tr ((C_i Z C_i) X_i)`. -/
theorem trace_mul_Ci_est_Ci (a : ℝ) (ℓ : SampleList) (i : Fin L) (r : SampleSeq L des)
    (Z : CMatrix (TC.Dat k)) :
    (Z * (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r)).trace =
      ((Ci des pat a ℓ i r * Z * Ci des pat a ℓ i r) * est des pat ℓ i (r i)).trace := by
  calc (Z * (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r)).trace
      = ((Z * (Ci des pat a ℓ i r * est des pat ℓ i (r i))) * Ci des pat a ℓ i r).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Ci des pat a ℓ i r * (Z * (Ci des pat a ℓ i r * est des pat ℓ i (r i)))).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((Ci des pat a ℓ i r * Z * Ci des pat a ℓ i r) * est des pat ℓ i (r i)).trace := by
        simp only [Matrix.mul_assoc]

/-- **Density-matrix telescoping bound** (`[H11]` (5)–(6)): on `Good des pat HP.T₀ K`, for every
positive semidefinite `Z`, `∑_i Re Tr (Z C_i X_i C_i) ≤ (2 / λ) T₀ Re Tr Z`. -/
theorem sum_trace_CXC_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) :
    ∑ i : Fin L,
        (Z * (Ci des pat HP.a ℓ i r * est des pat ℓ i (r i) *
          Ci des pat HP.a ℓ i r)).trace.re ≤
      ((2 / cs.lam) * HP.T₀) * Z.trace.re := by
  have h := TC.re_trace_mul_le hZ (sum_CXC_le des pat HP hL hlam hKlam hr ℓ)
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  exact h

/-- Initial-segment density-matrix telescoping bound (`Finset.Iic j`). -/
theorem sum_trace_CXC_Iic_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) (j : Fin L)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) :
    ∑ i ∈ Finset.Iic j,
        (Z * (Ci des pat HP.a ℓ i r * est des pat ℓ i (r i) *
          Ci des pat HP.a ℓ i r)).trace.re ≤
      ((2 / cs.lam) * HP.T₀) * Z.trace.re := by
  have h := TC.re_trace_mul_le hZ (sum_CXC_Iic_le_high des pat HP hL hlam hKlam hr ℓ j)
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  exact h

/-- Rewriting the `u`-list telescoping sum for box `b` (`false` = `A`, `true` = `B`) in terms of
`Cu` and `estU`. -/
theorem sum_Cu_estU_Cu_eq (a : ℝ) (b : Bool) (r : SampleSeq L des) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => pat i = b),
        Cu des pat a i r * estU des (r i) * Cu des pat a i r =
      ∑ i : Fin L,
        Ci des pat a (uList b) i r * est des pat (uList b) i (r i) *
          Ci des pat a (uList b) i r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : pat i = b
  · rw [if_pos h, Cu, h, ← h, est_uList, h]
  · rw [if_neg h]
    cases b <;> cases hp : pat i <;> simp [uList, est, hp] at h ⊢

/-- Telescoping bound on the `u` list of box `b` (`false` = `A`, `true` = `B`), written with `Cu`
and `estU`. -/
theorem sum_Cu_estU_Cu_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (b : Bool) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => pat i = b),
        Cu des pat HP.a i r * estU des (r i) * Cu des pat HP.a i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  rw [sum_Cu_estU_Cu_eq des pat HP.a b r]
  exact sum_CXC_le des pat HP hL hlam hKlam hr (uList b)

/-- Telescoping bound on the shared `v` list, written with `Cv` and `estV`. -/
theorem sum_Cv_estV_Cv_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) :
    ∑ i : Fin L,
        Cv des pat HP.a i r * estV des (pat i) (r i) * Cv des pat HP.a i r ≤
      (((2 / cs.lam) * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) :=
  sum_CXC_le des pat HP hL hlam hKlam hr .v

end CountsDirAPI

end

end Indefinite.LApp
