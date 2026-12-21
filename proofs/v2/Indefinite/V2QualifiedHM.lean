import Indefinite.HMOneStep
import Indefinite.NoiseExtras
import Indefinite.OrdinaryLowerBound
import Indefinite.TCKraus
import Indefinite.SimulationEdges
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# v2 Qualified Lemma 19 (Haar L² recording step) and Theorem 4 (slot-model embeddings)

This module resolves the two qualifications in Priority 5b of the v2 paper alignment:

1. **v2 Lemma 19 (`one_recorded_measurement_L2`)**:
   Extends `Indefinite.HM.one_recorded_measurement` from continuous functions `C(U(d), Vis d M)`
   to the full Haar Hilbert space `HaarL2 d M := MeasureTheory.Lp (HM.Vis d M) 2 (HM.haar d)`:
   - Defines bounded linear operators `pjL2 j`, `mulEntryL2 i a b`, `condExpL2 T`, and `linProjL2 S i`
     on genuine `L²(μ_Haar)` equivalence classes via `ContinuousMap.toLp_denseRange` and
     `LinearMap.extendOfNorm`.
   - Defines the closed conditional affine subspace `condAffineSubspace S i` of `HaarL2 d M`
     consisting of functions `z + ∑ a b, (P_i)_{ab} Z_{ab}` whose `L²` coefficients depend only
     on the columns in `S \ {i}` (`dependsOnL2 (S.erase i)`).
   - Proves `condAffineSubspace_isClosed` and `linProjL2_eq_starProjection`, identifying
     `linProjL2 S i` with the exact Hilbert-space orthogonal projection onto `condAffineSubspace S i`.
   - Proves `one_recorded_measurement_L2` with genuine `L²` error classes `e, R : Fin d → HaarL2 d M`,
     a.e.-equality invariance (`toLp_congr_ae`, `norm_toLp_congr_ae`, `linProjL2_congr_ae`),
     and the full operator-norm bound `‖(I - L_i) P_i L_i‖ ≤ C / √d` on `HaarL2 d M`.

2. **v2 Theorem 4 (`adaptive_tree_to_queryProcess`, `blockSwitchTree_to_queryProcess`,
   `block_switch_query_cost`, `theorem4_v2`)**:
   - Introduces `BlockSwitchTree d M O q B`, the class of finite adaptive quantum protocols with
     memory `M`, classical adaptive instruments (`node`), early stopping (`stop`), single device
     calls (`query`, costing `1`), and coherent block-switch gates (`blockSwitch m₁ m₂`, switching
     blocks of `m₁` and `m₂` calls at physical cost `m₁ + m₂`, hence `2m` for equal `m`-query blocks).
   - Embeds every `BlockSwitchTree d M O q PUnit` — and in particular every ordinary adaptive query
     tree `ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit` — into `Indefinite.QueryProcess (Fin d) O (Fin q)`
     with the **exact same physical call cap `q`**, padding early-stopped branches via a normalized
     trace functional (`slotNorm`) without creating free calls, and preserving output states and
     acceptance probabilities identically.
   - Derives `adaptive_tree_switch_lower_bound`, `adaptive_tree_switch_lower_bound_fresh`,
     `blockSwitchTree_switch_lower_bound`, and `blockSwitchTree_switch_lower_bound_fresh`
     directly from `ProcessBound.switch_lower_bound` and `NoiseExtras.switch_lower_bound_fresh`.
   - Records the explicit block-switch upper witness and call accounting (`block_switch_query_cost`,
     `theorem4_v2`) via `BlockTest.switch_test` and `NoiseExtras.switch_test_is_process`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder ENNReal NNReal
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section

/-! ==========================================================================
## Part 1: v2 Lemma 19 — Full Haar `L²` Recording Step
========================================================================== -/

section EmbCAux

variable {d : ℕ}

private theorem embC_left_aux (T : Finset (Fin d))
    {W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ} {a : Fin d} (b : Fin d) (ha : a ∈ T) :
    HM.embC T W a b = if a = b then 1 else 0 := by
  simp [HM.embC, ha]

private theorem embC_right_aux (T : Finset (Fin d))
    {W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ} (a : Fin d) {b : Fin d} (hb : b ∈ T) :
    HM.embC T W a b = if a = b then 1 else 0 := by
  by_cases ha : a ∈ T
  · simp [HM.embC, ha]
  · have hab : a ≠ b := fun h => ha (h ▸ hb)
    simp [HM.embC, ha, hb, hab]

private theorem embC_out_aux (T : Finset (Fin d))
    {W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ} {a b : Fin d} (ha : a ∉ T) (hb : b ∉ T) :
    HM.embC T W a b = W ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [HM.embC, ha, hb]

private theorem sum_split_aux (T : Finset (Fin d)) (f : Fin d → ℂ) :
    ∑ k, f k = ∑ k : {k // k ∈ T}, f k + ∑ k : {k // k ∉ T}, f k := by
  convert (Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ T) f).symm

private theorem embC_mul_aux (T : Finset (Fin d)) (A B : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) :
    HM.embC T (A * B) = HM.embC T A * HM.embC T B := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha : a ∈ T
  · rw [embC_left_aux T b ha]
    simp_rw [embC_left_aux T _ ha (W := A)]
    simp [ite_mul, Finset.sum_ite_eq, embC_left_aux T b ha]
  · by_cases hb : b ∈ T
    · rw [embC_right_aux T a hb]
      simp_rw [embC_right_aux T _ hb (W := B)]
      simp [mul_ite, Finset.sum_ite_eq', embC_right_aux T a hb]
    · rw [embC_out_aux T ha hb, Matrix.mul_apply, sum_split_aux T]
      have h1 : ∑ k : {k // k ∈ T}, HM.embC T A a k * HM.embC T B k b = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [embC_right_aux T a k.2]
        have hak : a ≠ k := fun h => ha (h ▸ k.2)
        simp [hak]
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [embC_out_aux T ha k.2, embC_out_aux T k.2 hb]

private theorem embC_one_aux (T : Finset (Fin d)) :
    HM.embC T (1 : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) = 1 := by
  ext a b
  by_cases ha : a ∈ T
  · rw [embC_left_aux T b ha, Matrix.one_apply]
  · by_cases hb : b ∈ T
    · rw [embC_right_aux T a hb, Matrix.one_apply]
    · rw [embC_out_aux T ha hb, Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.mk.injEq]

private theorem embC_star_aux (T : Finset (Fin d)) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) :
    star (HM.embC T W) = HM.embC T (star W) := by
  ext a b
  rw [Matrix.star_apply]
  by_cases ha : a ∈ T
  · rw [embC_right_aux T b ha, embC_left_aux T b ha]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · by_cases hb : b ∈ T
    · rw [embC_left_aux T a hb, embC_right_aux T a hb]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · rw [embC_out_aux T hb ha, embC_out_aux T ha hb, Matrix.star_apply]

private theorem norm_unitary_entry_le_one_aux (U : HM.UG d) (a i : Fin d) :
    ‖(U : CMatrix (Fin d)) a i‖ ≤ 1 := by
  have hsq : ‖(U : CMatrix (Fin d)) a i‖ ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← HMChanceAux.col_norm U i]
    exact Finset.single_le_sum (f := fun x => ‖(U : CMatrix (Fin d)) x i‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ a)
  exact le_of_sq_le_sq hsq zero_le_one

private theorem norm_basisProj_entry_le_one_aux (U : HM.UG d) (i a b : Fin d) :
    ‖(U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)‖ ≤ 1 := by
  rw [norm_mul, norm_star]
  exact mul_le_one₀ (norm_unitary_entry_le_one_aux U a i) (norm_nonneg _)
    (norm_unitary_entry_le_one_aux U b i)

private theorem mulEntry_cont_aux (i a b : Fin d) :
    Continuous (fun U : HM.UG d =>
      (U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) :=
  (continuous_subtype_val.matrix_elem a i).mul (continuous_subtype_val.matrix_elem b i).star

private theorem kerK_cast_expand (n : ℕ) (u v : Fin d → ℂ) :
    ((HM.kerK n u v : ℝ) : ℂ) =
      (n : ℂ) * ((n : ℂ) + 1) *
        (∑ a : Fin d, ∑ b : Fin d, (u a * star (u b)) * (v b * star (v a))) - (n : ℂ) := by
  have hsq : ((‖∑ a : Fin d, star (u a) * v a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : Fin d, ∑ b : Fin d, (u a * star (u b)) * (v b * star (v a)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', star_star]
    ring
  unfold HM.kerK
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, hsq]

end EmbCAux

section HaarL2Base

/-! ### Local measure-theoretic instances on `U(d)` -/

local instance secondCountable_unitary_local {ι : Type} [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) :=
  HMChanceAux.secondCountable_unitary

local instance haar_isHaar_local {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).IsHaarMeasure :=
  HMChanceAux.haar_isHaar

local instance haar_isMulRightInvariant_local {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).IsMulRightInvariant :=
  HMChanceAux.haar_isMulRightInvariant

local instance haar_regular_local {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).Regular := by
  dsimp [unitaryHaarMeasure]
  infer_instance

local instance haar_isInvInvariant_local {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).IsInvInvariant := by
  refine ⟨?_⟩
  let K0 : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) := ⊤
  have hmass : (unitaryHaarMeasure (a := ι)).inv K0 = 1 := by
    rw [Measure.inv_def, Measure.map_apply measurable_inv K0.isCompact.measurableSet]
    change (unitaryHaarMeasure (a := ι)) Set.univ = 1
    exact unitaryHaarMeasure_univ (a := ι)
  have hhaar := (Measure.haarMeasure_eq_iff K0 (unitaryHaarMeasure (a := ι)).inv).2 hmass
  simpa [unitaryHaarMeasure, K0] using hhaar.symm

local instance fact_one_le_two_local : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  fact_one_le_two_ennreal

private theorem integrable_cont_unitary {ι E : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] {F : Matrix.unitaryGroup ι ℂ → E} (hF : Continuous F) :
    Integrable F (unitaryHaarMeasure (a := ι)) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_integral_sq_le_integral_norm_sq {ι E : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Matrix.unitaryGroup ι ℂ → E) (hh : Continuous h) :
    ‖∫ W, h W ∂unitaryHaarMeasure (a := ι)‖ ^ 2 ≤
      ∫ W, ‖h W‖ ^ 2 ∂unitaryHaarMeasure (a := ι) := by
  set μ := unitaryHaarMeasure (a := ι)
  set r : ℝ := ∫ W, ‖h W‖ ∂μ
  have h1 : ‖∫ W, h W ∂μ‖ ≤ r := norm_integral_le_integral_norm h
  have h1sq : ‖∫ W, h W ∂μ‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hvar : 0 ≤ ∫ W, (‖h W‖ - r) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hI2 : Integrable (fun W => ‖h W‖ ^ 2) μ := integrable_cont_unitary (hh.norm.pow 2)
  have hI1 : Integrable (fun W => 2 * r * ‖h W‖) μ := (integrable_cont_unitary hh.norm).const_mul _
  have hI12 : Integrable (fun W => ‖h W‖ ^ 2 - 2 * r * ‖h W‖) μ := hI2.sub hI1
  have hIc : Integrable (fun _ : Matrix.unitaryGroup ι ℂ => r ^ 2) μ := integrable_const _
  have hexp : (fun W => (‖h W‖ - r) ^ 2) = fun W => (‖h W‖ ^ 2 - 2 * r * ‖h W‖) + r ^ 2 := by
    funext W; ring
  rw [hexp, integral_add hI12 hIc, integral_sub hI2 hI1, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hvar
  change 0 ≤ (∫ W, ‖h W‖ ^ 2 ∂μ) - 2 * r * r + r ^ 2 at hvar
  linarith

variable {d : ℕ} [NeZero d]

private theorem embU_mul_aux (T : Finset (Fin d))
    (W W' : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    HMChanceAux.embU T (W * W') = HMChanceAux.embU T W * HMChanceAux.embU T W' :=
  Subtype.ext (embC_mul_aux T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) W')

private theorem embU_one_aux (T : Finset (Fin d)) :
    HMChanceAux.embU T (1 : Matrix.unitaryGroup {l // l ∉ T} ℂ) = (1 : HM.UG d) :=
  Subtype.ext (embC_one_aux T)

private theorem embU_inv_aux (T : Finset (Fin d))
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    HMChanceAux.embU T W⁻¹ = (HMChanceAux.embU T W)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← embU_mul_aux, inv_mul_cancel, embU_one_aux]

private theorem embU_col_in_aux (T : Finset (Fin d)) (U : HM.UG d)
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) {l : Fin d} (hl : l ∈ T) (a : Fin d) :
    ((U * HMChanceAux.embU T W : HM.UG d) : CMatrix (Fin d)) a l =
      (U : CMatrix (Fin d)) a l := by
  change ((U : CMatrix (Fin d)) *
      HM.embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a l = _
  rw [Matrix.mul_apply]
  simp_rw [embC_right_aux T _ hl]
  simp [mul_ite, Finset.sum_ite_eq']

private theorem exists_embU_aux (T : Finset (Fin d)) (U V : HM.UG d)
    (h : ∀ l ∈ T, ∀ a, (U : CMatrix (Fin d)) a l = (V : CMatrix (Fin d)) a l) :
    ∃ W0 : Matrix.unitaryGroup {l // l ∉ T} ℂ, V = U * HMChanceAux.embU T W0 := by
  set Mx : CMatrix (Fin d) := star (U : CMatrix (Fin d)) * (V : CMatrix (Fin d)) with hMx
  have hUU : (U : CMatrix (Fin d)) * star (U : CMatrix (Fin d)) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hMu : star Mx * Mx = 1 := by
    rw [hMx, star_mul, star_star, mul_assoc, ← mul_assoc (U : CMatrix (Fin d)), hUU, one_mul]
    exact Matrix.UnitaryGroup.star_mul_self V
  have hcol : ∀ c l, l ∈ T → Mx c l = (1 : CMatrix (Fin d)) c l := by
    intro c l hl
    rw [hMx, Matrix.mul_apply, ← Matrix.UnitaryGroup.star_mul_self U, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h l hl a]
  have hrow : ∀ l c, l ∈ T → Mx l c = (1 : CMatrix (Fin d)) l c := by
    intro l c hl
    rw [hMx, Matrix.mul_apply, ← Matrix.UnitaryGroup.star_mul_self V, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.star_apply, Matrix.star_apply, h l hl a]
  let W0m : Matrix {l // l ∉ T} {l // l ∉ T} ℂ := Mx.submatrix Subtype.val Subtype.val
  have hemb : HM.embC T W0m = Mx := by
    ext a b
    by_cases ha : a ∈ T
    · rw [embC_left_aux T b ha, hrow a b ha, Matrix.one_apply]
    · by_cases hb : b ∈ T
      · rw [embC_right_aux T a hb, hcol a b hb, Matrix.one_apply]
      · exact (embC_out_aux T ha hb).trans rfl
  have hW0 : W0m ∈ Matrix.unitaryGroup {l // l ∉ T} ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : HM.embC T (star W0m * W0m) = HM.embC T 1 := by
      rw [embC_mul_aux, ← embC_star_aux, hemb, embC_one_aux, hMu]
    ext a b
    have h2 := congrFun (congrFun h1 a) b
    rwa [embC_out_aux T a.2 b.2, embC_out_aux T a.2 b.2] at h2
  refine ⟨⟨W0m, hW0⟩, Subtype.ext ?_⟩
  show (V : CMatrix (Fin d)) = (U : CMatrix (Fin d)) * HM.embC T W0m
  rw [hemb, hMx, ← mul_assoc, hUU, one_mul]

private theorem measurePreserving_mul_right_aux (V : HM.UG d) :
    MeasurePreserving (fun U : HM.UG d => U * V) (HM.haar d) (HM.haar d) :=
  MeasureTheory.measurePreserving_mul_right (HM.haar d) V

variable {M : Type} [Fintype M]

/-! ### The Hilbert space `HaarL2 d M` and dense embedding of continuous functions -/

/-- The full Haar `L²` Hilbert space `L²(U(d), μ_Haar; ℂ^d ⊗ ℂ^M)` of equivalence classes of
square-integrable functions on `U(d)` valued in circuit vectors `HM.Vis d M`. -/
abbrev HaarL2 (d : ℕ) [NeZero d] (M : Type) [Fintype M] : Type :=
  MeasureTheory.Lp (HM.Vis d M) 2 (HM.haar d)

/-- Continuous embedding of `C(U(d), Vis d M)` into `HaarL2 d M`. -/
def toHaarL2 : C(HM.UG d, HM.Vis d M) →L[ℂ] HaarL2 d M :=
  ContinuousMap.toLp (E := HM.Vis d M) 2 (HM.haar d) ℂ

/-- Continuous functions are dense in `HaarL2 d M`. -/
theorem toHaarL2_denseRange : DenseRange (toHaarL2 (d := d) (M := M)) :=
  ContinuousMap.toLp_denseRange (HM.Vis d M) (HM.haar d) ℂ ENNReal.ofNat_ne_top

theorem toHaarL2_coeFn_ae (f : C(HM.UG d, HM.Vis d M)) :
    (toHaarL2 f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] f :=
  ContinuousMap.coeFn_toLp (E := HM.Vis d M) (p := 2) (𝕜 := ℂ) (HM.haar d) f

/-- Two square-integrable functions agreeing almost everywhere define the same class in `HaarL2`. -/
theorem toLp_congr_ae {f g : HM.UG d → HM.Vis d M}
    (hf : MemLp f 2 (HM.haar d)) (hg : MemLp g 2 (HM.haar d))
    (hfg : f =ᵐ[HM.haar d] g) :
    hf.toLp f = hg.toLp g :=
  MemLp.toLp_congr hf hg hfg

/-- Two square-integrable functions agreeing almost everywhere have the same `HaarL2` norm. -/
theorem norm_toLp_congr_ae {f g : HM.UG d → HM.Vis d M}
    (hf : MemLp f 2 (HM.haar d)) (hg : MemLp g 2 (HM.haar d))
    (hfg : f =ᵐ[HM.haar d] g) :
    ‖hf.toLp f‖ = ‖hg.toLp g‖ :=
  congrArg norm (toLp_congr_ae hf hg hfg)

/-- On continuous functions, the `HaarL2` inner product agrees with `HM.l2inner`. -/
theorem inner_toHaarL2 (f g : C(HM.UG d, HM.Vis d M)) :
    inner ℂ (toHaarL2 f) (toHaarL2 g) = HM.l2inner f g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toHaarL2_coeFn_ae f, toHaarL2_coeFn_ae g] with U hfU hgU
  rw [hfU, hgU]

/-- For every element of `HaarL2 d M`, its squared `L²` norm is the Haar integral of `‖f U‖²`. -/
theorem norm_sq_haarL2 (f : HaarL2 d M) :
    ‖f‖ ^ 2 = HM.l2sq (f : HM.UG d → HM.Vis d M) := by
  have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, L2.inner_def]
  have hint : Integrable (fun U : HM.UG d => inner ℂ (f U) (f U)) (HM.haar d) :=
    L2.integrable_inner f f
  rw [← integral_re hint]
  unfold HM.l2sq
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f U)

/-- On continuous functions, the squared `HaarL2` norm agrees with `HM.l2sq`. -/
theorem norm_sq_toHaarL2 (f : C(HM.UG d, HM.Vis d M)) :
    ‖toHaarL2 f‖ ^ 2 = HM.l2sq f := by
  rw [norm_sq_haarL2]
  unfold HM.l2sq
  refine integral_congr_ae ?_
  filter_upwards [toHaarL2_coeFn_ae f] with U hfU
  rw [hfU]

/-- On continuous functions, the `HaarL2` norm agrees with `HM.l2`. -/
theorem norm_toHaarL2 (f : C(HM.UG d, HM.Vis d M)) :
    ‖toHaarL2 f‖ = HM.l2 f := by
  unfold HM.l2
  rw [← norm_sq_toHaarL2 f, Real.sqrt_sq (norm_nonneg _)]

private theorem integrable_sq_norm_haarL2 (f : HaarL2 d M) :
    Integrable (fun U : HM.UG d => ‖f U‖ ^ 2) (HM.haar d) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

/-! ### Right translation on `HaarL2 d M` -/

/-- Right translation `(R_V f)(U) = f(U V)` as a linear isometry on `HaarL2 d M`. -/
def rightMulL2 (V : HM.UG d) : HaarL2 d M →ₗᵢ[ℂ] HaarL2 d M :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (fun U : HM.UG d => U * V)
    (measurePreserving_mul_right_aux V)

theorem rightMulL2_coeFn_ae (V : HM.UG d) (f : HaarL2 d M) :
    (rightMulL2 V f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] fun U => f (U * V) :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right_aux V)

theorem rightMulL2_toHaarL2 (V : HM.UG d) (f : C(HM.UG d, HM.Vis d M)) :
    rightMulL2 V (toHaarL2 f) =
      toHaarL2 ⟨fun U => f (U * V), f.continuous.comp (continuous_id.mul continuous_const)⟩ := by
  apply MeasureTheory.Lp.ext
  have h1 := rightMulL2_coeFn_ae V (toHaarL2 f)
  have h2 := (measurePreserving_mul_right_aux V).quasiMeasurePreserving.ae_eq_comp
    (toHaarL2_coeFn_ae f)
  have h3 := toHaarL2_coeFn_ae (d := d) (M := M)
    ⟨fun U => f (U * V), f.continuous.comp (continuous_id.mul continuous_const)⟩
  exact h1.trans (h2.trans h3.symm)

theorem rightMulL2_mul (V₁ V₂ : HM.UG d) (f : HaarL2 d M) :
    rightMulL2 (V₁ * V₂) f = rightMulL2 V₁ (rightMulL2 V₂ f) := by
  apply MeasureTheory.Lp.ext
  have h1 := rightMulL2_coeFn_ae (V₁ * V₂) f
  have h2 := rightMulL2_coeFn_ae V₁ (rightMulL2 V₂ f)
  have h3 := (measurePreserving_mul_right_aux V₁).quasiMeasurePreserving.ae_eq_comp
    (rightMulL2_coeFn_ae V₂ f)
  filter_upwards [h1, h2, h3] with U hU1 hU2 hU3
  simp only [Function.comp_apply] at hU3
  rw [hU1, hU2, hU3, mul_assoc]

theorem rightMulL2_one (f : HaarL2 d M) : rightMulL2 (1 : HM.UG d) f = f := by
  apply MeasureTheory.Lp.ext
  filter_upwards [rightMulL2_coeFn_ae (1 : HM.UG d) f] with U hU
  simpa using hU

theorem inner_rightMulL2_left (V : HM.UG d) (f g : HaarL2 d M) :
    inner ℂ (rightMulL2 V f) g = inner ℂ f (rightMulL2 V⁻¹ g) := by
  have h := (rightMulL2 (d := d) (M := M) V⁻¹).inner_map_map (rightMulL2 V f) g
  rw [← rightMulL2_mul, inv_mul_cancel, rightMulL2_one] at h
  exact h.symm

/-! ### Entry multiplication `mulEntryL2 i a b` on `HaarL2 d M` -/

omit [NeZero d] in
private def mulEntryCont (i a b : Fin d) :
    C(HM.UG d, HM.Vis d M) →ₗ[ℂ] C(HM.UG d, HM.Vis d M) where
  toFun f := ⟨fun U => ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) • f U,
    (mulEntry_cont_aux i a b).smul f.continuous⟩
  map_add' f g := ContinuousMap.ext fun U => smul_add _ (f U) (g U)
  map_smul' c f := ContinuousMap.ext fun U => smul_comm _ c (f U)

private theorem mulEntry_memLp_aux (i a b : Fin d) (f : HaarL2 d M) :
    MemLp (fun U : HM.UG d =>
      ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) • f U) 2 (HM.haar d) := by
  have haesm : AEStronglyMeasurable
      (fun U : HM.UG d => ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) • f U)
      (HM.haar d) :=
    (mulEntry_cont_aux i a b).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).mono haesm (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_basisProj_entry_le_one_aux U i a b)

/-- Pointwise multiplication by the matrix entry `(P_i)_{ab}(U) = U_{ai} conj(U_{bi})`
as a bounded linear operator on `HaarL2 d M`. -/
def mulEntryL2 (i a b : Fin d) : HaarL2 d M →L[ℂ] HaarL2 d M :=
  LinearMap.mkContinuous
    { toFun := fun f => (mulEntry_memLp_aux i a b f).toLp _
      map_add' := fun f g => by
        apply MeasureTheory.Lp.ext
        filter_upwards [(mulEntry_memLp_aux i a b (f + g)).coeFn_toLp,
          Lp.coeFn_add ((mulEntry_memLp_aux i a b f).toLp _) ((mulEntry_memLp_aux i a b g).toLp _),
          (mulEntry_memLp_aux i a b f).coeFn_toLp, (mulEntry_memLp_aux i a b g).coeFn_toLp,
          Lp.coeFn_add f g] with U h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, smul_add]
      map_smul' := fun c f => by
        apply MeasureTheory.Lp.ext
        filter_upwards [(mulEntry_memLp_aux i a b (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((mulEntry_memLp_aux i a b f).toLp _),
          (mulEntry_memLp_aux i a b f).coeFn_toLp, Lp.coeFn_smul c f] with U h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4, smul_comm] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg f)
      rw [norm_sq_haarL2, norm_sq_haarL2]
      unfold HM.l2sq
      refine integral_mono_ae (integrable_sq_norm_haarL2 _) (integrable_sq_norm_haarL2 f) ?_
      filter_upwards [(mulEntry_memLp_aux i a b f).coeFn_toLp] with U hU
      rw [hU, norm_smul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (norm_basisProj_entry_le_one_aux U i a b)) 2)

theorem mulEntryL2_coeFn_ae (i a b : Fin d) (f : HaarL2 d M) :
    (mulEntryL2 i a b f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d]
      fun U => (ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) i a b) • f U := by
  change ((mulEntry_memLp_aux i a b f).toLp _ : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] _
  filter_upwards [(mulEntry_memLp_aux i a b f).coeFn_toLp] with U hU
  rw [hU, HMChanceAux.basisProjection_apply]

theorem mulEntryL2_toHaarL2 (i a b : Fin d) (f : C(HM.UG d, HM.Vis d M)) :
    mulEntryL2 i a b (toHaarL2 f) = toHaarL2 (mulEntryCont i a b f) := by
  apply MeasureTheory.Lp.ext
  have h0 : (mulEntryL2 i a b (toHaarL2 f) : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d]
      fun U => ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) •
        (toHaarL2 f : HM.UG d → HM.Vis d M) U :=
    (mulEntry_memLp_aux i a b (toHaarL2 f)).coeFn_toLp
  filter_upwards [h0, toHaarL2_coeFn_ae f, toHaarL2_coeFn_ae (mulEntryCont i a b f)] with U h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-! ### Conditional expectation `condExpL2 T` and subspace `dependsOnL2 T` -/

private theorem condExp_continuous_aux (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f : C(HM.UG d, HM.Vis d M)) :
    Continuous (fun U : HM.UG d =>
      ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, f (U * HMChanceAux.embU T W)
        ∂unitaryHaarMeasure (a := {l // l ∉ T})) := by
  have hF : Continuous (fun p : HM.UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      f (p.1 * HMChanceAux.embU T p.2)) :=
    f.continuous.comp (continuous_fst.mul ((HMChanceAux.continuous_embU T).comp continuous_snd))
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := unitaryHaarMeasure (a := {l // l ∉ T}))
      (f := fun U W => f (U * HMChanceAux.embU T W)) hF isCompact_univ

private def condExpCont (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] :
    C(HM.UG d, HM.Vis d M) →ₗ[ℂ] C(HM.UG d, HM.Vis d M) where
  toFun f :=
    ⟨fun U => ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, f (U * HMChanceAux.embU T W)
        ∂unitaryHaarMeasure (a := {l // l ∉ T}),
     condExp_continuous_aux T f⟩
  map_add' f g := ContinuousMap.ext fun U => by
    have hf : Integrable (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        f (U * HMChanceAux.embU T W)) (unitaryHaarMeasure (a := {l // l ∉ T})) :=
      integrable_cont_unitary (f.continuous.comp (continuous_const.mul (HMChanceAux.continuous_embU T)))
    have hg : Integrable (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        g (U * HMChanceAux.embU T W)) (unitaryHaarMeasure (a := {l // l ∉ T})) :=
      integrable_cont_unitary (g.continuous.comp (continuous_const.mul (HMChanceAux.continuous_embU T)))
    change ∫ W, (f (U * HMChanceAux.embU T W) + g (U * HMChanceAux.embU T W))
        ∂unitaryHaarMeasure (a := {l // l ∉ T}) = _
    rw [integral_add hf hg]
    rfl
  map_smul' c f := ContinuousMap.ext fun U => by
    change ∫ W, c • f (U * HMChanceAux.embU T W)
        ∂unitaryHaarMeasure (a := {l // l ∉ T}) = _
    rw [integral_smul]
    rfl

private theorem condExpCont_dependsOn (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f : C(HM.UG d, HM.Vis d M)) :
    HM.DependsOn T (condExpCont T f) := by
  intro U V hUV
  obtain ⟨W0, rfl⟩ := exists_embU_aux T U V hUV
  change ∫ W, f (U * HMChanceAux.embU T W) ∂_ =
    ∫ W, f ((U * HMChanceAux.embU T W0) * HMChanceAux.embU T W) ∂_
  simp only [mul_assoc, ← embU_mul_aux]
  exact (integral_mul_left_eq_self (fun W => f (U * HMChanceAux.embU T W)) W0).symm

private theorem condExpCont_l2_le (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f : C(HM.UG d, HM.Vis d M)) :
    ‖toHaarL2 (condExpCont T f)‖ ≤ 1 * ‖toHaarL2 f‖ := by
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_toHaarL2, norm_sq_toHaarL2]
  unfold HM.l2sq
  have h1 : Integrable (fun U : HM.UG d => ‖condExpCont T f U‖ ^ 2) (HM.haar d) :=
    integrable_cont_unitary ((condExpCont T f).continuous.norm.pow 2)
  have h2cont : Continuous (fun U : HM.UG d =>
      ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, ‖f (U * HMChanceAux.embU T W)‖ ^ 2
        ∂unitaryHaarMeasure (a := {l // l ∉ T})) := by
    have hF : Continuous (fun p : HM.UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        ‖f (p.1 * HMChanceAux.embU T p.2)‖ ^ 2) :=
      (f.continuous.comp (continuous_fst.mul ((HMChanceAux.continuous_embU T).comp continuous_snd))).norm.pow 2
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := unitaryHaarMeasure (a := {l // l ∉ T}))
        (f := fun U W => ‖f (U * HMChanceAux.embU T W)‖ ^ 2) hF isCompact_univ
  have h2 : Integrable (fun U : HM.UG d =>
      ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, ‖f (U * HMChanceAux.embU T W)‖ ^ 2
        ∂unitaryHaarMeasure (a := {l // l ∉ T})) (HM.haar d) :=
    integrable_cont_unitary h2cont
  calc ∫ U, ‖condExpCont T f U‖ ^ 2 ∂HM.haar d
      ≤ ∫ U, (∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, ‖f (U * HMChanceAux.embU T W)‖ ^ 2
          ∂unitaryHaarMeasure (a := {l // l ∉ T})) ∂HM.haar d := by
        refine integral_mono h1 h2 fun U => ?_
        exact norm_integral_sq_le_integral_norm_sq (fun W => f (U * HMChanceAux.embU T W))
          (f.continuous.comp (continuous_const.mul (HMChanceAux.continuous_embU T)))
    _ = ∫ U, ‖f U‖ ^ 2 ∂HM.haar d :=
        (HMChanceAux.integral_resample_aux T (fun U => ‖f U‖ ^ 2) (f.continuous.norm.pow 2)).symm

/-- Conditional expectation averaging over the columns outside `T`, extended to all of `HaarL2 d M`. -/
def condExpL2 (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] : HaarL2 d M →L[ℂ] HaarL2 d M :=
  (toHaarL2.toLinearMap.comp (condExpCont T)).extendOfNorm toHaarL2.toLinearMap

theorem condExpL2_toHaarL2 (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f : C(HM.UG d, HM.Vis d M)) :
    condExpL2 T (toHaarL2 f) = toHaarL2 (condExpCont T f) :=
  LinearMap.extendOfNorm_eq (toHaarL2_denseRange (d := d) (M := M))
    ⟨1, condExpCont_l2_le T⟩ f

theorem condExpL2_norm_le (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] :
    ‖condExpL2 (d := d) (M := M) T‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (toHaarL2_denseRange (d := d) (M := M)) zero_le_one
    (condExpCont_l2_le T)

omit [NeZero d] in
private theorem inner_integral_left_aux {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : Matrix.unitaryGroup ι ℂ → HM.Vis d M) (hF : Integrable F (unitaryHaarMeasure (a := ι)))
    (v : HM.Vis d M) :
    inner ℂ (∫ W, F W ∂unitaryHaarMeasure (a := ι)) v =
      ∫ W, inner ℂ (F W) v ∂unitaryHaarMeasure (a := ι) := by
  rw [← inner_conj_symm (𝕜 := ℂ), ← integral_inner (𝕜 := ℂ) hF v, ← integral_conj]
  congr 1; funext W; rw [inner_conj_symm]

private theorem inner_condExpCont_eq_integral (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f g : C(HM.UG d, HM.Vis d M)) :
    inner ℂ (toHaarL2 (condExpCont T f)) (toHaarL2 g) =
      ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
        inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f)) (toHaarL2 g)
          ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
  rw [inner_toHaarL2]
  unfold HM.l2inner
  have h1 : ∀ U : HM.UG d, inner ℂ (condExpCont T f U) (g U) =
      ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, inner ℂ (f (U * HMChanceAux.embU T W)) (g U)
        ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
    intro U
    exact inner_integral_left_aux _
      (integrable_cont_unitary (f.continuous.comp (continuous_const.mul (HMChanceAux.continuous_embU T))))
      (g U)
  simp_rw [h1]
  have hc : Continuous (Function.uncurry fun (U : HM.UG d)
      (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) =>
      inner ℂ (f (U * HMChanceAux.embU T W)) (g U)) :=
    (f.continuous.comp (continuous_fst.mul ((HMChanceAux.continuous_embU T).comp continuous_snd))).inner
      (g.continuous.comp continuous_fst)
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1; funext W
  rw [rightMulL2_toHaarL2, inner_toHaarL2]
  rfl

private theorem condExpCont_selfAdjoint (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f g : C(HM.UG d, HM.Vis d M)) :
    inner ℂ (toHaarL2 (condExpCont T f)) (toHaarL2 g) =
      inner ℂ (toHaarL2 f) (toHaarL2 (condExpCont T g)) := by
  rw [inner_condExpCont_eq_integral]
  have h2 : inner ℂ (toHaarL2 f) (toHaarL2 (condExpCont T g)) =
      (starRingEnd ℂ) (inner ℂ (toHaarL2 (condExpCont T g)) (toHaarL2 f)) :=
    (inner_conj_symm _ _).symm
  rw [h2, inner_condExpCont_eq_integral, ← integral_conj]
  have hstep : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      (starRingEnd ℂ) (inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 g)) (toHaarL2 f)) =
        inner ℂ (rightMulL2 (HMChanceAux.embU T W⁻¹) (toHaarL2 f)) (toHaarL2 g) := by
    intro W
    rw [inner_conj_symm, inner_rightMulL2_left, embU_inv_aux, inv_inv]
  simp_rw [hstep]
  exact (integral_inv_eq_self (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
    inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f)) (toHaarL2 g))
    (unitaryHaarMeasure (a := {l // l ∉ T}))).symm

theorem condExpL2_selfAdjoint (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f g : HaarL2 d M) :
    inner ℂ (condExpL2 T f) g = inner ℂ f (condExpL2 T g) := by
  refine toHaarL2_denseRange.induction_on₂ ?_ ?_ f g
  · exact isClosed_eq
      (((condExpL2 T).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((condExpL2 T).continuous.comp continuous_snd))
  · intro f₀ g₀
    rw [condExpL2_toHaarL2, condExpL2_toHaarL2]
    exact condExpCont_selfAdjoint T f₀ g₀

/-- The closed subspace of `HaarL2 d M` consisting of `L²` classes that depend only on the columns
in `T` (invariant under right-multiplication by unitaries supported on `Tᶜ`). -/
def dependsOnL2 (T : Finset (Fin d)) : Submodule ℂ (HaarL2 d M) :=
  ⨅ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
    LinearMap.ker ((rightMulL2 (HMChanceAux.embU T W)).toContinuousLinearMap.toLinearMap -
      LinearMap.id)

theorem mem_dependsOnL2_iff (T : Finset (Fin d)) (f : HaarL2 d M) :
    f ∈ dependsOnL2 T ↔ ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      rightMulL2 (HMChanceAux.embU T W) f = f := by
  simp only [dependsOnL2, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap, LinearMap.id_apply,
    sub_eq_zero]

theorem dependsOnL2_isClosed (T : Finset (Fin d)) :
    IsClosed (dependsOnL2 (d := d) (M := M) T : Set (HaarL2 d M)) := by
  have heq : (dependsOnL2 (d := d) (M := M) T : Set (HaarL2 d M)) =
      ⋂ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
        {f : HaarL2 d M | rightMulL2 (HMChanceAux.embU T W) f = f} := by
    ext f
    simp [mem_dependsOnL2_iff]
  rw [heq]
  exact isClosed_iInter fun W =>
    isClosed_eq (rightMulL2 (HMChanceAux.embU T W)).continuous continuous_id

/-- Any `L²` class having a representative that depends only on `T` lies in `dependsOnL2 T`. -/
theorem mem_dependsOnL2_of_ae_dependsOn (T : Finset (Fin d)) {f : HaarL2 d M}
    {g : HM.UG d → HM.Vis d M} (hfg : (f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] g)
    (hg : HM.DependsOn T g) :
    f ∈ dependsOnL2 T := by
  rw [mem_dependsOnL2_iff]
  intro W
  apply MeasureTheory.Lp.ext
  have h1 := rightMulL2_coeFn_ae (HMChanceAux.embU T W) f
  have h2 := (measurePreserving_mul_right_aux (HMChanceAux.embU T W)).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [h1, h2, hfg] with U hU1 hU2 hU3
  simp only [Function.comp_apply] at hU2
  rw [hU1, hU2, hU3]
  exact hg (U * HMChanceAux.embU T W) U (fun l hl a => embU_col_in_aux T U W hl a)

theorem rightMulL2_condExpL2 (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (f : HaarL2 d M) :
    rightMulL2 (HMChanceAux.embU T W) (condExpL2 T f) = condExpL2 T f := by
  refine toHaarL2_denseRange.induction_on f ?_ ?_
  · exact isClosed_eq ((rightMulL2 (HMChanceAux.embU T W)).continuous.comp (condExpL2 T).continuous)
      (condExpL2 T).continuous
  · intro f₀
    rw [condExpL2_toHaarL2]
    exact (mem_dependsOnL2_iff T _).mp
      (mem_dependsOnL2_of_ae_dependsOn T (toHaarL2_coeFn_ae _) (condExpCont_dependsOn T f₀)) W

theorem condExpL2_apply_mem_dependsOnL2 (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f : HaarL2 d M) :
    condExpL2 T f ∈ dependsOnL2 T :=
  (mem_dependsOnL2_iff T _).mpr fun W => rightMulL2_condExpL2 T W f

private theorem inner_condExpL2_of_mem_dependsOnL2 (T : Finset (Fin d)) [Nonempty {l // l ∉ T}]
    (f₀ : C(HM.UG d, HM.Vis d M)) {g : HaarL2 d M} (hg : g ∈ dependsOnL2 T) :
    inner ℂ (condExpL2 T (toHaarL2 f₀)) g = inner ℂ (toHaarL2 f₀) g := by
  have hcont : Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) := by
    have hF : Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        (⟨fun U => f₀ (U * HMChanceAux.embU T W),
          f₀.continuous.comp (continuous_id.mul continuous_const)⟩ : C(HM.UG d, HM.Vis d M))) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (f₀.continuous.comp (continuous_snd.mul ((HMChanceAux.continuous_embU T).comp continuous_fst)))
    have heq : (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) =
        fun W => toHaarL2 ⟨fun U => f₀ (U * HMChanceAux.embU T W),
          f₀.continuous.comp (continuous_id.mul continuous_const)⟩ :=
      funext fun W => rightMulL2_toHaarL2 (HMChanceAux.embU T W) f₀
    rw [heq]
    exact toHaarL2.continuous.comp hF
  have hker : ∀ y : HaarL2 d M,
      inner ℂ (condExpL2 T (toHaarL2 f₀)) y =
        ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
          inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) y
            ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
    let Φ : HaarL2 d M →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun y => ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
            inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) y
              ∂unitaryHaarMeasure (a := {l // l ∉ T})
          map_add' := fun y₁ y₂ => by
            simp_rw [inner_add_right]
            exact integral_add
              (integrable_cont_unitary (hcont.inner continuous_const))
              (integrable_cont_unitary (hcont.inner continuous_const))
          map_smul' := fun c y => by
            simp_rw [inner_smul_right, RingHom.id_apply, smul_eq_mul]
            exact integral_const_mul c _ }
        ‖toHaarL2 f₀‖
        (fun y => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          calc ‖∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
                inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) y
                  ∂unitaryHaarMeasure (a := {l // l ∉ T})‖
              ≤ ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
                  ‖inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) y‖
                    ∂unitaryHaarMeasure (a := {l // l ∉ T}) :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _W : Matrix.unitaryGroup {l // l ∉ T} ℂ, ‖toHaarL2 f₀‖ * ‖y‖
                  ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
                refine integral_mono (integrable_cont_unitary (hcont.inner continuous_const).norm)
                  (integrable_const _) fun W => ?_
                have hle := norm_inner_le_norm (𝕜 := ℂ)
                  (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) y
                have hnm : ‖rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)‖ = ‖toHaarL2 f₀‖ :=
                  (rightMulL2 (HMChanceAux.embU T W)).norm_map (toHaarL2 f₀)
                rwa [hnm] at hle
            _ = ‖toHaarL2 f₀‖ * ‖y‖ := by simp)
    intro y
    change inner ℂ (condExpL2 T (toHaarL2 f₀)) y = Φ y
    refine toHaarL2_denseRange.induction_on y ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) Φ.continuous
    · intro g₀
      rw [condExpL2_toHaarL2]
      exact inner_condExpCont_eq_integral T f₀ g₀
  rw [hker g]
  have hconst : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      inner ℂ (rightMulL2 (HMChanceAux.embU T W) (toHaarL2 f₀)) g = inner ℂ (toHaarL2 f₀) g := by
    intro W
    rw [inner_rightMulL2_left, ← embU_inv_aux, (mem_dependsOnL2_iff T g).mp hg W⁻¹]
  simp_rw [hconst]
  simp

theorem condExpL2_eq_self_iff (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (f : HaarL2 d M) :
    condExpL2 T f = f ↔ f ∈ dependsOnL2 T := by
  constructor
  · intro h
    rw [← h]
    exact condExpL2_apply_mem_dependsOnL2 T f
  · intro hf
    apply ext_inner_left ℂ
    intro g
    rw [← condExpL2_selfAdjoint]
    refine toHaarL2_denseRange.induction_on g ?_ ?_
    · exact isClosed_eq ((condExpL2 T).continuous.inner continuous_const)
        (continuous_id.inner continuous_const)
    · intro f₀
      exact inner_condExpL2_of_mem_dependsOnL2 T f₀ hf

end HaarL2Base

section HaarL2Proj

local instance secondCountable_unitary_local2 {ι : Type} [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) :=
  HMChanceAux.secondCountable_unitary

local instance haar_isHaar_local2 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).IsHaarMeasure :=
  HMChanceAux.haar_isHaar

local instance haar_isMulRightInvariant_local2 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).IsMulRightInvariant :=
  HMChanceAux.haar_isMulRightInvariant

local instance haar_regular_local2 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unitaryHaarMeasure (a := ι)).Regular := by
  dsimp [unitaryHaarMeasure]
  infer_instance

local instance fact_one_le_two_local2 : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  fact_one_le_two_ennreal

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-! ### Column projector `pjL2 j` on `HaarL2 d M` -/

private theorem norm_pj_le_aux (U : HM.UG d) (j : Fin d) (v : HM.Vis d M) :
    ‖HM.pj U j v‖ ≤ ‖v‖ := by
  have hsq : ‖HM.pj U j v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← HM.sum_norm_pj_sq U v]
    exact Finset.single_le_sum (f := fun k => ‖HM.pj U k v‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  exact le_of_sq_le_sq hsq (norm_nonneg v)

private theorem pj_expand_aux (U : HM.UG d) (j : Fin d) (v : HM.Vis d M) :
    HM.pj U j v = ∑ a : Fin d, ∑ b : Fin d,
      ((U : CMatrix (Fin d)) a j * star ((U : CMatrix (Fin d)) b j)) •
        Matrix.toEuclideanLin (Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : CMatrix M)) v := by
  have hmat : HM.colProj (M := M) U j =
      ∑ a : Fin d, ∑ b : Fin d,
        ((U : CMatrix (Fin d)) a j * star ((U : CMatrix (Fin d)) b j)) •
          Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : CMatrix M) := by
    ext x y
    simp only [HM.colProj, Matrix.kronecker, Matrix.kroneckerMap_apply,
      HMChanceAux.basisProjection_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single x.1, Finset.sum_eq_single y.1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  let L : CMatrix (Fin d × M) →ₗ[ℂ] HM.Vis d M :=
    (LinearMap.applyₗ' ℂ v).comp Matrix.toEuclideanLin.toLinearMap
  have hm : ∀ A : CMatrix (Fin d × M), HM.mact A v = L A := fun _ => rfl
  change HM.mact (HM.colProj U j) v = _
  rw [hm, hmat]
  simp only [map_sum, map_smul]
  rfl

private theorem pj_memLp_aux (j : Fin d) (f : HaarL2 d M) :
    MemLp (fun U : HM.UG d => HM.pj U j (f U)) 2 (HM.haar d) := by
  have haesm : AEStronglyMeasurable (fun U : HM.UG d => HM.pj U j (f U)) (HM.haar d) := by
    have heq : (fun U : HM.UG d => HM.pj U j (f U)) =
        fun U : HM.UG d => ∑ a : Fin d, ∑ b : Fin d,
          ((U : CMatrix (Fin d)) a j * star ((U : CMatrix (Fin d)) b j)) •
            (LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin (Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : CMatrix M))))
              (f U) :=
      funext fun U => pj_expand_aux U j (f U)
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun a _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun b _ => ?_
    exact (mulEntry_cont_aux j a b).aestronglyMeasurable.smul
      ((LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : CMatrix M)))).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f))
  exact (Lp.memLp f).mono haesm (Filter.Eventually.of_forall fun U => norm_pj_le_aux U j (f U))

/-- The column projector `P_j` acting as a bounded linear operator on `HaarL2 d M`. -/
def pjL2 (j : Fin d) : HaarL2 d M →L[ℂ] HaarL2 d M :=
  LinearMap.mkContinuous
    { toFun := fun f => (pj_memLp_aux j f).toLp _
      map_add' := fun f g => by
        apply MeasureTheory.Lp.ext
        filter_upwards [(pj_memLp_aux j (f + g)).coeFn_toLp,
          Lp.coeFn_add ((pj_memLp_aux j f).toLp _) ((pj_memLp_aux j g).toLp _),
          (pj_memLp_aux j f).coeFn_toLp, (pj_memLp_aux j g).coeFn_toLp,
          Lp.coeFn_add f g] with U h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, HMOneStepAux.pj_add]
      map_smul' := fun c f => by
        apply MeasureTheory.Lp.ext
        filter_upwards [(pj_memLp_aux j (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((pj_memLp_aux j f).toLp _),
          (pj_memLp_aux j f).coeFn_toLp, Lp.coeFn_smul c f] with U h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4]
        exact HMOneStepAux.mact_smul _ c (f U) }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg f)
      rw [norm_sq_haarL2, norm_sq_haarL2]
      unfold HM.l2sq
      refine integral_mono_ae (integrable_sq_norm_haarL2 _) (integrable_sq_norm_haarL2 f) ?_
      filter_upwards [(pj_memLp_aux j f).coeFn_toLp] with U hU
      rw [hU]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_pj_le_aux U j (f U)) 2)

theorem pjL2_coeFn_ae (j : Fin d) (f : HaarL2 d M) :
    (pjL2 j f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] fun U => HM.pj U j (f U) :=
  (pj_memLp_aux j f).coeFn_toLp

theorem pjL2_toHaarL2 (j : Fin d) (f : C(HM.UG d, HM.Vis d M)) :
    pjL2 j (toHaarL2 f) =
      toHaarL2 ⟨fun U => HM.pj U j (f U), HMOneStepAux.pj_continuous j f.continuous⟩ := by
  apply MeasureTheory.Lp.ext
  filter_upwards [pjL2_coeFn_ae j (toHaarL2 f), toHaarL2_coeFn_ae f,
    toHaarL2_coeFn_ae (d := d) (M := M)
      ⟨fun U => HM.pj U j (f U), HMOneStepAux.pj_continuous j f.continuous⟩] with U h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem pjL2_norm_le (j : Fin d) : ‖pjL2 (d := d) (M := M) j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem pjL2_selfAdjoint (j : Fin d) (f g : HaarL2 d M) :
    inner ℂ (pjL2 j f) g = inner ℂ f (pjL2 j g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [pjL2_coeFn_ae j f, pjL2_coeFn_ae j g] with U hfU hgU
  rw [hfU, hgU, HM.inner_pj_left]

theorem pjL2_comp_pjL2 (i j : Fin d) (f : HaarL2 d M) :
    pjL2 i (pjL2 j f) = if i = j then pjL2 j f else 0 := by
  split_ifs with h
  · subst h
    apply MeasureTheory.Lp.ext
    filter_upwards [pjL2_coeFn_ae i (pjL2 i f), pjL2_coeFn_ae i f] with U h1 h2
    rw [h1, h2, HM.pj_pj, if_pos rfl]
  · apply MeasureTheory.Lp.ext
    filter_upwards [pjL2_coeFn_ae i (pjL2 j f), pjL2_coeFn_ae j f,
      Lp.coeFn_zero (HM.Vis d M) 2 (HM.haar d)] with U h1 h2 h0
    rw [h1, h2, h0, HM.pj_pj, if_neg h]
    rfl

theorem sum_norm_pjL2_sq (f : HaarL2 d M) :
    ∑ j : Fin d, ‖pjL2 j f‖ ^ 2 = ‖f‖ ^ 2 := by
  simp_rw [norm_sq_haarL2, HM.l2sq]
  rw [← integral_finsetSum]
  · refine integral_congr_ae ?_
    have hae : ∀ᵐ U ∂HM.haar d, ∀ j : Fin d, (pjL2 j f : HM.UG d → HM.Vis d M) U = HM.pj U j (f U) :=
      ae_all_iff.mpr fun j => pjL2_coeFn_ae j f
    filter_upwards [hae] with U hU
    simp_rw [hU]
    exact HM.sum_norm_pj_sq U (f U)
  · intro j _
    exact integrable_sq_norm_haarL2 (pjL2 j f)

/-! ### The `L²` linear projector `linProjL2 S i` and closed conditional affine subspace -/

omit [DecidableEq M] in
private theorem linProjCont_add_aux (S : Finset (Fin d)) (i : Fin d)
    (f g : C(HM.UG d, HM.Vis d M)) (U : HM.UG d) :
    HM.linProj S i (fun V => f V + g V) U = HM.linProj S i f U + HM.linProj S i g U := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  have hcont : ∀ h : C(HM.UG d, HM.Vis d M),
      Continuous (fun W : Matrix.unitaryGroup {l // l ∉ S.erase i} ℂ =>
        ((HM.kerK (d - (S.erase i).card) (fun a => (U : CMatrix (Fin d)) a i)
          (fun a => ((U : CMatrix (Fin d)) *
            HM.embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ)) a i) : ℝ) : ℂ) •
          HM.extU h ((U : CMatrix (Fin d)) *
            HM.embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ))) := by
    intro h
    have hY : Continuous (fun W : Matrix.unitaryGroup {l // l ∉ S.erase i} ℂ =>
        U * HMChanceAux.embU (S.erase i) W) :=
      continuous_const.mul (HMChanceAux.continuous_embU (S.erase i))
    have heq : (fun W : Matrix.unitaryGroup {l // l ∉ S.erase i} ℂ =>
        ((HM.kerK (d - (S.erase i).card) (fun a => (U : CMatrix (Fin d)) a i)
          (fun a => ((U : CMatrix (Fin d)) *
            HM.embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ)) a i) : ℝ) : ℂ) •
          HM.extU h ((U : CMatrix (Fin d)) *
            HM.embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ))) =
        fun W => ((HM.kerK (d - (S.erase i).card) (fun a => (U : CMatrix (Fin d)) a i)
          (fun a => ((U * HMChanceAux.embU (S.erase i) W : HM.UG d) : CMatrix (Fin d)) a i) : ℝ) : ℂ) •
          h (U * HMChanceAux.embU (S.erase i) W) := by
      funext W
      rw [HMChanceAux.extU_mul_embC]
      rfl
    rw [heq]
    refine (Complex.continuous_ofReal.comp ?_).smul (h.continuous.comp hY)
    unfold HM.kerK
    exact (continuous_const.mul ((continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((continuous_subtype_val.comp hY).matrix_elem a i)).norm.pow 2)).sub
      continuous_const
  unfold HM.linProj
  rw [← integral_add (integrable_cont_unitary (hcont f)) (integrable_cont_unitary (hcont g))]
  congr 1; funext W
  rw [HMChanceAux.extU_mul_embC, HMChanceAux.extU_mul_embC, HMChanceAux.extU_mul_embC, smul_add]

omit [DecidableEq M] in
private theorem linProjCont_smul_aux (S : Finset (Fin d)) (i : Fin d)
    (c : ℂ) (f : C(HM.UG d, HM.Vis d M)) (U : HM.UG d) :
    HM.linProj S i (fun V => c • f V) U = c • HM.linProj S i f U := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  unfold HM.linProj
  rw [← integral_smul]
  congr 1; funext W
  rw [HMChanceAux.extU_mul_embC, HMChanceAux.extU_mul_embC, smul_comm]

private def linProjCont (S : Finset (Fin d)) (i : Fin d) :
    C(HM.UG d, HM.Vis d M) →ₗ[ℂ] C(HM.UG d, HM.Vis d M) where
  toFun f := ⟨HM.linProj S i f, HM.linProj_continuous S i f f.continuous⟩
  map_add' f g := ContinuousMap.ext fun U => linProjCont_add_aux S i f g U
  map_smul' c f := ContinuousMap.ext fun U => linProjCont_smul_aux S i c f U

private theorem linProjCont_l2_le (S : Finset (Fin d)) (i : Fin d)
    (f : C(HM.UG d, HM.Vis d M)) :
    ‖toHaarL2 (linProjCont S i f)‖ ≤ 1 * ‖toHaarL2 f‖ := by
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_toHaarL2, norm_sq_toHaarL2]
  change HM.l2sq (HM.linProj S i f) ≤ HM.l2sq f
  have hpyth := (HM.linProj_idem_pythag S i f f.continuous).2
  have hnn : 0 ≤ HM.l2sq (fun U => f U - HM.linProj S i f U) := HMOneStepAux.l2sq_nonneg _
  linarith

/-- The conditional affine projector `L_{S,i}` extended from continuous functions to the full Haar
`L²` space `HaarL2 d M` via `ContinuousMap.toLp_denseRange` and `LinearMap.extendOfNorm`. -/
def linProjL2 (S : Finset (Fin d)) (i : Fin d) : HaarL2 d M →L[ℂ] HaarL2 d M :=
  (toHaarL2.toLinearMap.comp (linProjCont S i)).extendOfNorm toHaarL2.toLinearMap

theorem linProjL2_toHaarL2 (S : Finset (Fin d)) (i : Fin d) (f : C(HM.UG d, HM.Vis d M)) :
    linProjL2 S i (toHaarL2 f) = toHaarL2 (linProjCont S i f) :=
  LinearMap.extendOfNorm_eq (toHaarL2_denseRange (d := d) (M := M))
    ⟨1, linProjCont_l2_le S i⟩ f

theorem linProjL2_norm_le (S : Finset (Fin d)) (i : Fin d) :
    ‖linProjL2 (d := d) (M := M) S i‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (toHaarL2_denseRange (d := d) (M := M)) zero_le_one
    (linProjCont_l2_le S i)

/-- `linProjL2 S i` respects almost-everywhere equality of `L²` representatives. -/
theorem linProjL2_congr_ae (S : Finset (Fin d)) (i : Fin d)
    {f g : HM.UG d → HM.Vis d M} (hf : MemLp f 2 (HM.haar d)) (hg : MemLp g 2 (HM.haar d))
    (hfg : f =ᵐ[HM.haar d] g) :
    linProjL2 S i (hf.toLp f) = linProjL2 S i (hg.toLp g) :=
  congrArg (linProjL2 S i) (toLp_congr_ae hf hg hfg)

/-- `L_{S,i}` is self-adjoint on the full Haar `L²` space `HaarL2 d M`. -/
theorem linProjL2_selfAdjoint (S : Finset (Fin d)) (i : Fin d) (f g : HaarL2 d M) :
    inner ℂ (linProjL2 S i f) g = inner ℂ f (linProjL2 S i g) := by
  refine toHaarL2_denseRange.induction_on₂ ?_ ?_ f g
  · exact isClosed_eq
      (((linProjL2 S i).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((linProjL2 S i).continuous.comp continuous_snd))
  · intro f₀ g₀
    rw [linProjL2_toHaarL2, linProjL2_toHaarL2, inner_toHaarL2, inner_toHaarL2]
    exact HM.linProj_selfAdjoint S i f₀ g₀ f₀.continuous g₀.continuous

/-- `L_{S,i}` is idempotent on the full Haar `L²` space `HaarL2 d M`. -/
theorem linProjL2_idem (S : Finset (Fin d)) (i : Fin d) (f : HaarL2 d M) :
    linProjL2 S i (linProjL2 S i f) = linProjL2 S i f := by
  refine toHaarL2_denseRange.induction_on f ?_ ?_
  · exact isClosed_eq ((linProjL2 S i).continuous.comp (linProjL2 S i).continuous)
      (linProjL2 S i).continuous
  · intro f₀
    rw [linProjL2_toHaarL2, linProjL2_toHaarL2]
    congr 1
    exact ContinuousMap.ext fun U => congrFun (HM.linProj_idem_pythag S i f₀ f₀.continuous).1 U

/-- Pythagorean identity `‖f‖² = ‖L_{S,i} f‖² + ‖f - L_{S,i} f‖²` on `HaarL2 d M`. -/
theorem linProjL2_pythag (S : Finset (Fin d)) (i : Fin d) (f : HaarL2 d M) :
    ‖f‖ ^ 2 = ‖linProjL2 S i f‖ ^ 2 + ‖f - linProjL2 S i f‖ ^ 2 := by
  have horth : inner ℂ (linProjL2 S i f) (f - linProjL2 S i f) = 0 := by
    rw [linProjL2_selfAdjoint, map_sub, linProjL2_idem, sub_self, inner_zero_right]
  have hsum : f = linProjL2 S i f + (f - linProjL2 S i f) := by abel
  conv_lhs => rw [hsum]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- The conditional affine subspace of `HaarL2 d M`: functions of the form
`z + ∑ a b, (P_i)_{ab} Z_{ab}` whose `L²` coefficients `z, Z_{ab}` depend only on the other seen
columns `S \ {i}` (`dependsOnL2 (S.erase i)`). -/
def condAffineSubspace (S : Finset (Fin d)) (i : Fin d) : Submodule ℂ (HaarL2 d M) where
  carrier := { f | ∃ (z : HaarL2 d M) (Z : Fin d → Fin d → HaarL2 d M),
    z ∈ dependsOnL2 (S.erase i) ∧
    (∀ a b, Z a b ∈ dependsOnL2 (S.erase i)) ∧
    f = z + ∑ a : Fin d, ∑ b : Fin d, mulEntryL2 i a b (Z a b) }
  zero_mem' := ⟨0, fun _ _ => 0, zero_mem _, fun _ _ => zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, Z₁, hz₁, hZ₁, rfl⟩ ⟨z₂, Z₂, hz₂, hZ₂, rfl⟩
    refine ⟨z₁ + z₂, fun a b => Z₁ a b + Z₂ a b, add_mem hz₁ hz₂,
      fun a b => add_mem (hZ₁ a b) (hZ₂ a b), ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro c _ ⟨z, Z, hz, hZ, rfl⟩
    refine ⟨c • z, fun a b => c • Z a b, Submodule.smul_mem _ c hz,
      fun a b => Submodule.smul_mem _ c (hZ a b), ?_⟩
    simp only [smul_add, Finset.smul_sum, map_smul]

private theorem linProjCont_eq_affine_decomp (S : Finset (Fin d)) (i : Fin d)
    (f : C(HM.UG d, HM.Vis d M)) :
    haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
    toHaarL2 (linProjCont S i f) =
      -(((d - (S.erase i).card : ℕ) : ℂ) • toHaarL2 (condExpCont (S.erase i) f)) +
        ∑ a : Fin d, ∑ b : Fin d,
          mulEntryL2 i a b
            ((((d - (S.erase i).card : ℕ) : ℂ) * (((d - (S.erase i).card : ℕ) : ℂ) + 1)) •
              toHaarL2 (condExpCont (S.erase i) (mulEntryCont i b a f))) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  let T := S.erase i
  let n : ℂ := ((d - T.card : ℕ) : ℂ)
  let rhsC : C(HM.UG d, HM.Vis d M) :=
    -(n • condExpCont T f) +
      ∑ a : Fin d, ∑ b : Fin d,
        mulEntryCont i a b ((n * (n + 1)) • condExpCont T (mulEntryCont i b a f))
  have hrhs : toHaarL2 rhsC =
      -(n • toHaarL2 (condExpCont T f)) +
        ∑ a : Fin d, ∑ b : Fin d,
          mulEntryL2 i a b ((n * (n + 1)) • toHaarL2 (condExpCont T (mulEntryCont i b a f))) := by
    simp only [rhsC, map_add, map_neg, map_smul, map_sum, ← mulEntryL2_toHaarL2]
  rw [← hrhs]
  congr 1
  refine ContinuousMap.ext fun U => ?_
  have hrhsU : rhsC U = -(n • condExpCont T f U) +
      ∑ a : Fin d, ∑ b : Fin d,
        ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) •
          ((n * (n + 1)) • condExpCont T (mulEntryCont i b a f) U) := by
    simp only [rhsC, ContinuousMap.coe_add, ContinuousMap.coe_neg, ContinuousMap.coe_smul,
      ContinuousMap.coe_sum, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply]
    rfl
  rw [hrhsU]
  change HM.linProj S i f U = _
  have hY : Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      U * HMChanceAux.embU T W) :=
    continuous_const.mul (HMChanceAux.continuous_embU T)
  have hfY : Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      f (U * HMChanceAux.embU T W)) := f.continuous.comp hY
  have hab : ∀ a b : Fin d, Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) •
        ((n * (n + 1)) •
          ((((U * HMChanceAux.embU T W : HM.UG d) : CMatrix (Fin d)) b i *
            star (((U * HMChanceAux.embU T W : HM.UG d) : CMatrix (Fin d)) a i)) •
              f (U * HMChanceAux.embU T W)))) := fun a b =>
    continuous_const.smul (continuous_const.smul
      ((((continuous_subtype_val.comp hY).matrix_elem b i).mul
        ((continuous_subtype_val.comp hY).matrix_elem a i).star).smul hfY))
  have hpt : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ((HM.kerK (d - T.card) (fun a => (U : CMatrix (Fin d)) a i)
          (fun a => ((U : CMatrix (Fin d)) *
            HM.embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i) : ℝ) : ℂ) •
        HM.extU f ((U : CMatrix (Fin d)) *
          HM.embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) =
      -(n • f (U * HMChanceAux.embU T W)) +
        ∑ a : Fin d, ∑ b : Fin d,
          ((U : CMatrix (Fin d)) a i * star ((U : CMatrix (Fin d)) b i)) •
            ((n * (n + 1)) •
              ((((U * HMChanceAux.embU T W : HM.UG d) : CMatrix (Fin d)) b i *
                star (((U * HMChanceAux.embU T W : HM.UG d) : CMatrix (Fin d)) a i)) •
                  f (U * HMChanceAux.embU T W))) := by
    intro W
    have hmul : ∀ c : Fin d, ((U : CMatrix (Fin d)) *
        HM.embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) c i =
        ((U * HMChanceAux.embU T W : HM.UG d) : CMatrix (Fin d)) c i := fun _ => rfl
    rw [HMChanceAux.extU_mul_embC, kerK_cast_expand, sub_smul, sub_eq_neg_add,
      Finset.mul_sum, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, smul_smul, hmul b, hmul a]
    congr 1
    dsimp only [n]
    ring
  unfold HM.linProj
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_cont_unitary (continuous_const.smul hfY).neg)
      (integrable_cont_unitary (continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun b _ => hab a b)),
    integral_neg, integral_smul]
  congr 1
  rw [integral_finsetSum _ (fun a _ => integrable_cont_unitary
    (continuous_finsetSum _ fun b _ => hab a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => integrable_cont_unitary (hab a b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul, integral_smul]
  rfl

/-- Explicit conditional affine decomposition of `linProjL2 S i f` for every `f : HaarL2 d M`. -/
theorem linProjL2_eq_affine_decomp (S : Finset (Fin d)) (i : Fin d) (f : HaarL2 d M) :
    haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
    linProjL2 S i f =
      -(((d - (S.erase i).card : ℕ) : ℂ) • condExpL2 (S.erase i) f) +
        ∑ a : Fin d, ∑ b : Fin d,
          mulEntryL2 i a b
            ((((d - (S.erase i).card : ℕ) : ℂ) * (((d - (S.erase i).card : ℕ) : ℂ) + 1)) •
              condExpL2 (S.erase i) (mulEntryL2 i b a f)) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  let n : ℂ := ((d - (S.erase i).card : ℕ) : ℂ)
  let RHS : HaarL2 d M →L[ℂ] HaarL2 d M :=
    -(n • condExpL2 (S.erase i)) +
      ∑ a : Fin d, ∑ b : Fin d,
        (mulEntryL2 i a b).comp
          ((n * (n + 1)) • ((condExpL2 (S.erase i)).comp (mulEntryL2 i b a)))
  suffices h : linProjL2 S i f = RHS f by
    simpa only [RHS, n, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply] using h
  refine toHaarL2_denseRange.induction_on f ?_ ?_
  · exact isClosed_eq (linProjL2 S i).continuous RHS.continuous
  · intro f₀
    rw [linProjL2_toHaarL2, linProjCont_eq_affine_decomp S i f₀]
    simp only [RHS, n, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, mulEntryL2_toHaarL2, condExpL2_toHaarL2]

theorem linProjL2_apply_mem_condAffineSubspace (S : Finset (Fin d)) (i : Fin d) (f : HaarL2 d M) :
    linProjL2 S i f ∈ condAffineSubspace S i := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  let n : ℂ := ((d - (S.erase i).card : ℕ) : ℂ)
  refine ⟨-(n • condExpL2 (S.erase i) f),
    fun a b => (n * (n + 1)) • condExpL2 (S.erase i) (mulEntryL2 i b a f),
    neg_mem (Submodule.smul_mem _ _ (condExpL2_apply_mem_dependsOnL2 _ _)),
    fun a b => Submodule.smul_mem _ _ (condExpL2_apply_mem_dependsOnL2 _ _),
    linProjL2_eq_affine_decomp S i f⟩

private theorem linProjL2_fix_condExpL2 (S : Finset (Fin d)) (i : Fin d) (u : HaarL2 d M) :
    haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
    linProjL2 S i (condExpL2 (S.erase i) u) = condExpL2 (S.erase i) u := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  refine toHaarL2_denseRange.induction_on u ?_ ?_
  · exact isClosed_eq ((linProjL2 S i).continuous.comp (condExpL2 (S.erase i)).continuous)
      (condExpL2 (S.erase i)).continuous
  · intro f₀
    rw [condExpL2_toHaarL2, linProjL2_toHaarL2]
    congr 1
    refine ContinuousMap.ext fun U => ?_
    have hfix := HM.linProj_fix_affine S i (condExpCont (S.erase i) f₀) (fun _ _ _ => 0)
      (condExpCont (S.erase i) f₀).continuous (fun _ _ => continuous_const)
      (condExpCont_dependsOn (S.erase i) f₀) (fun _ _ _ _ _ => rfl)
    simp only [smul_zero, Finset.sum_const_zero, add_zero] at hfix
    exact congrFun hfix U

private theorem linProjL2_fix_mulEntry_condExpL2 (S : Finset (Fin d)) (i a b : Fin d)
    (v : HaarL2 d M) :
    haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
    linProjL2 S i (mulEntryL2 i a b (condExpL2 (S.erase i) v)) =
      mulEntryL2 i a b (condExpL2 (S.erase i) v) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  refine toHaarL2_denseRange.induction_on v ?_ ?_
  · exact isClosed_eq
      ((linProjL2 S i).continuous.comp
        ((mulEntryL2 i a b).continuous.comp (condExpL2 (S.erase i)).continuous))
      ((mulEntryL2 i a b).continuous.comp (condExpL2 (S.erase i)).continuous)
  · intro f₀
    rw [condExpL2_toHaarL2, mulEntryL2_toHaarL2, linProjL2_toHaarL2]
    congr 1
    refine ContinuousMap.ext fun U => ?_
    let Z : Fin d → Fin d → HM.UG d → HM.Vis d M :=
      fun a' b' U' => if a' = a ∧ b' = b then condExpCont (S.erase i) f₀ U' else 0
    have hZc : ∀ a' b', Continuous (Z a' b') := fun a' b' => by
      by_cases h : a' = a ∧ b' = b
      · simpa [Z, h] using (condExpCont (S.erase i) f₀).continuous
      · simpa [Z, h] using (continuous_const : Continuous (fun _ : HM.UG d => (0 : HM.Vis d M)))
    have hZd : ∀ a' b', HM.DependsOn (S.erase i) (Z a' b') := fun a' b' U₁ U₂ hU => by
      by_cases h : a' = a ∧ b' = b
      · simpa [Z, h] using condExpCont_dependsOn (S.erase i) f₀ U₁ U₂ hU
      · simp [Z, h]
    have hfix := HM.linProj_fix_affine S i (fun _ => 0) Z continuous_const hZc
      (fun _ _ _ => rfl) hZd
    have hfun : (fun U' : HM.UG d => (0 : HM.Vis d M) +
        ∑ a' : Fin d, ∑ b' : Fin d,
          ((U' : CMatrix (Fin d)) a' i * star ((U' : CMatrix (Fin d)) b' i)) • Z a' b' U') =
        (mulEntryCont i a b (condExpCont (S.erase i) f₀) : HM.UG d → HM.Vis d M) := by
      funext U'
      rw [zero_add, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [Z, mulEntryCont]
        · intro b' _ hb'; simp [Z, hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [Z, ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hfun] at hfix
    exact congrFun hfix U

/-- Characterization of `condAffineSubspace S i`: it is precisely the fixed-point space (and range)
of `linProjL2 S i`. -/
theorem mem_condAffineSubspace_iff (S : Finset (Fin d)) (i : Fin d) (f : HaarL2 d M) :
    f ∈ condAffineSubspace S i ↔ linProjL2 S i f = f := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  constructor
  · rintro ⟨z, Z, hz, hZ, rfl⟩
    have hz' : condExpL2 (S.erase i) z = z := (condExpL2_eq_self_iff (S.erase i) z).mpr hz
    have hZ' : ∀ a b, condExpL2 (S.erase i) (Z a b) = Z a b :=
      fun a b => (condExpL2_eq_self_iff (S.erase i) (Z a b)).mpr (hZ a b)
    have h1 : linProjL2 S i z = z := by
      rw [← hz', linProjL2_fix_condExpL2, hz']
    have h2 : ∀ a : Fin d, linProjL2 S i (∑ b : Fin d, mulEntryL2 i a b (Z a b)) =
        ∑ b : Fin d, mulEntryL2 i a b (Z a b) := fun a => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hZ' a b, linProjL2_fix_mulEntry_condExpL2, hZ' a b]
    rw [map_add, map_sum, h1, Finset.sum_congr rfl fun a _ => h2 a]
  · intro hf
    rw [← hf]
    exact linProjL2_apply_mem_condAffineSubspace S i f

/-- The conditional affine subspace `condAffineSubspace S i` is closed in `HaarL2 d M`. -/
theorem condAffineSubspace_isClosed (S : Finset (Fin d)) (i : Fin d) :
    IsClosed (condAffineSubspace (d := d) (M := M) S i : Set (HaarL2 d M)) := by
  have heq : (condAffineSubspace (d := d) (M := M) S i : Set (HaarL2 d M)) =
      {f : HaarL2 d M | linProjL2 S i f = f} := by
    ext f
    exact mem_condAffineSubspace_iff S i f
  rw [heq]
  exact isClosed_eq (linProjL2 S i).continuous continuous_id

instance condAffineSubspace_hasOrthogonalProjection (S : Finset (Fin d)) (i : Fin d) :
    (condAffineSubspace (d := d) (M := M) S i).HasOrthogonalProjection := by
  haveI : CompleteSpace (condAffineSubspace (d := d) (M := M) S i) :=
    (condAffineSubspace_isClosed S i).completeSpace_coe
  infer_instance

/-- `linProjL2 S i` is literally the Hilbert-space orthogonal projection (`Submodule.starProjection`)
onto the closed conditional affine subspace `condAffineSubspace S i` of `HaarL2 d M`. -/
theorem linProjL2_eq_starProjection (S : Finset (Fin d)) (i : Fin d) :
    linProjL2 (d := d) (M := M) S i = (condAffineSubspace (d := d) (M := M) S i).starProjection := by
  refine ContinuousLinearMap.ext fun f => ?_
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (linProjL2_apply_mem_condAffineSubspace S i f) ?_
  intro w hw
  have hLw : linProjL2 S i w = w := (mem_condAffineSubspace_iff S i w).mp hw
  rw [inner_sub_left, linProjL2_selfAdjoint, hLw, sub_self]

/-! ### Full `L²` operator-norm bound `‖(I - L_i) P_i L_i‖ ≤ 2 / √d` and range facts -/

/-- Pointwise bound on all of `HaarL2 d M`: `‖(I - L_i) P_i L_i f‖ ≤ (2 / √d) ‖f‖`. -/
theorem linProjL2_comm_apply_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d)
    (i : Fin d) (hi : i ∈ S) (f : HaarL2 d M) :
    ‖pjL2 i (linProjL2 S i f) - linProjL2 S i (pjL2 i (linProjL2 S i f))‖ ≤
      2 / Real.sqrt d * ‖f‖ := by
  let T : HaarL2 d M →L[ℂ] HaarL2 d M :=
    (ContinuousLinearMap.id ℂ (HaarL2 d M) - linProjL2 S i).comp ((pjL2 i).comp (linProjL2 S i))
  change ‖T f‖ ≤ 2 / Real.sqrt d * ‖f‖
  refine toHaarL2_denseRange.induction_on f ?_ ?_
  · exact isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  · intro f₀
    have hTf : T (toHaarL2 f₀) =
        toHaarL2 ⟨fun U => HM.pj U i (HM.linProj S i f₀ U) -
          HM.linProj S i (fun V => HM.pj V i (HM.linProj S i f₀ V)) U,
          (HMOneStepAux.pj_continuous i (HM.linProj_continuous S i f₀ f₀.continuous)).sub
            (HM.linProj_continuous S i _
              (HMOneStepAux.pj_continuous i (HM.linProj_continuous S i f₀ f₀.continuous)))⟩ := by
      simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, linProjL2_toHaarL2, pjL2_toHaarL2]
      rw [← map_sub]
      rfl
    rw [hTf, norm_toHaarL2, norm_toHaarL2]
    exact HM.l6_bound S hS i hi f₀ f₀.continuous

/-- Operator-norm bound on `HaarL2 d M`: `‖(I - L_i) P_i L_i‖ ≤ 2 / √d`. -/
theorem linProjL2_opNorm_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d)
    (i : Fin d) (hi : i ∈ S) :
    ‖(ContinuousLinearMap.id ℂ (HaarL2 d M) - linProjL2 S i).comp
      ((pjL2 i).comp (linProjL2 S i))‖ ≤ 2 / Real.sqrt d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (linProjL2_comm_apply_le S hS i hi)

/-- The evaluation `Γ_S w` as an element of `HaarL2 d M`. -/
def gamL2 (S : Finset (Fin d)) (w : HM.Ten d M) : HaarL2 d M :=
  toHaarL2 ⟨HM.gam S w, HM.gam_continuous S w⟩

theorem norm_sq_gamL2 (S : Finset (Fin d)) (w : HM.Ten d M) :
    ‖gamL2 S w‖ ^ 2 = HM.l2sq (HM.gam S w) :=
  norm_sq_toHaarL2 ⟨HM.gam S w, HM.gam_continuous S w⟩

/-- Full `L²` range facts for `linProjL2`: `Γ_S w` lies in the range of `L_{S,i}`;
multiplication by `P_j` (`j ≠ i`) maps `ran(L_{S,i})` into `ran(L_{S ∪ {j}, i})`;
and a fresh label `i ∉ S` applied to `f ∈ dependsOnL2 S` lands in `ran(L_{S ∪ {i}, i})`. -/
theorem linProjL2_range_facts (S : Finset (Fin d)) (i : Fin d) :
    (i ∈ S → ∀ w : HM.Ten d M, w ∈ HM.suppSub (M := M) S →
      linProjL2 S i (gamL2 S w) = gamL2 S w) ∧
    (∀ j : Fin d, j ≠ i → ∀ f : HaarL2 d M,
      linProjL2 (insert j S) i (pjL2 j (linProjL2 S i f)) = pjL2 j (linProjL2 S i f)) ∧
    (i ∉ S → ∀ f : HaarL2 d M, f ∈ dependsOnL2 S →
      linProjL2 (insert i S) i (pjL2 i f) = pjL2 i f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi w hw
    unfold gamL2
    rw [linProjL2_toHaarL2]
    congr 1
    exact ContinuousMap.ext fun U => congrFun ((HM.linProj_range_facts S i).1 hi w hw) U
  · intro j hji f
    refine toHaarL2_denseRange.induction_on f ?_ ?_
    · exact isClosed_eq
        ((linProjL2 (insert j S) i).continuous.comp
          ((pjL2 j).continuous.comp (linProjL2 S i).continuous))
        ((pjL2 j).continuous.comp (linProjL2 S i).continuous)
    · intro f₀
      rw [linProjL2_toHaarL2, pjL2_toHaarL2, linProjL2_toHaarL2]
      congr 1
      exact ContinuousMap.ext fun U =>
        congrFun ((HM.linProj_range_facts S i).2.1 j hji f₀ f₀.continuous) U
  · intro hi f hf
    haveI : Nonempty {l // l ∉ S} := ⟨⟨i, hi⟩⟩
    have hf' : condExpL2 S f = f := (condExpL2_eq_self_iff S f).mpr hf
    rw [← hf']
    refine toHaarL2_denseRange.induction_on f ?_ ?_
    · exact isClosed_eq
        ((linProjL2 (insert i S) i).continuous.comp
          ((pjL2 i).continuous.comp (condExpL2 S).continuous))
        ((pjL2 i).continuous.comp (condExpL2 S).continuous)
    · intro f₀
      rw [condExpL2_toHaarL2, pjL2_toHaarL2, linProjL2_toHaarL2]
      congr 1
      exact ContinuousMap.ext fun U =>
        congrFun ((HM.linProj_range_facts S i).2.2 hi _ (condExpCont S f₀).continuous
          (condExpCont_dependsOn S f₀)) U

/-! ### v2 Lemma 19 (`one_recorded_measurement_L2`) -/

/-- **v2 Lemma 19 (One recorded measurement in the full Haar `L²` space).**
Extends `Indefinite.HM.one_recorded_measurement` from continuous functions to `HaarL2 d M`:
- `gamL2 S w` preserves squared norms on traceless tensors up to `1 + O(k²/d)`;
- for `k < q` there is a linear map `sp : Ten d M →ₗ[ℂ] (Fin d → Ten d M)` isometric on traceless
  tensors, landing in `IsTL (insert j S)`, with reduced-state trace-norm error `≤ C(k+1)‖w‖²/d`;
- the one-step decomposition `pjL2 j (gamL2 S w) - gamL2 (insert j S) (sp w j) = e j + R j`
  holds in `HaarL2 d M` with genuine `L²` classes `e, R : Fin d → HaarL2 d M` (admitting
  continuous representatives), `e j = 0` for `j ∉ S`, `pjL2 i (e i) = e i`,
  `√(∑ j ‖R j‖²) ≤ C / √d * ‖w‖`, `‖e i‖ ≤ C / √d * ‖w‖`, `‖linProjL2 S i (e i)‖ ≤ C / d * ‖w‖`;
- and `linProjL2 S i = (condAffineSubspace S i).starProjection` satisfies the full `L²`
  operator-norm bound `‖(I - L_i) P_i L_i‖ ≤ C / √d` on all of `HaarL2 d M`. -/
theorem one_recorded_measurement_L2 :
    ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ} [NeZero d] {q : ℕ} {M : Type} [Fintype M] [DecidableEq M],
        (q : ℝ) ^ 2 / d ≤ c₀ → ∀ S : Finset (Fin d), S.card ≤ q →
          (∀ w : HM.Ten d M, HM.IsTL S w →
            |‖gamL2 S w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2) ∧
          (S.card < q → ∃ sp : HM.Ten d M →ₗ[ℂ] (Fin d → HM.Ten d M),
            (∀ w : HM.Ten d M, HM.IsTL S w → ∑ j : Fin d, ‖sp w j‖ ^ 2 = ‖w‖ ^ 2) ∧
            (∀ w : HM.Ten d M, HM.IsTL S w → ∀ j : Fin d, HM.IsTL (insert j S) (sp w j)) ∧
            (∀ w : HM.Ten d M, HM.IsTL S w →
              traceNorm (∑ j : Fin d, HM.hidTrace (sp w j) - HM.omegaQ (HM.hidTrace w)) ≤
                C * ((S.card : ℝ) + 1) * ‖w‖ ^ 2 / d) ∧
            (∀ w : HM.Ten d M, HM.IsTL S w → ∃ e R : Fin d → HaarL2 d M,
              (∀ j : Fin d, pjL2 j (gamL2 S w) - gamL2 (insert j S) (sp w j) = e j + R j) ∧
              Real.sqrt (∑ j : Fin d, ‖R j‖ ^ 2) ≤ C / Real.sqrt d * ‖w‖ ∧
              (∀ j : Fin d, j ∉ S → e j = 0) ∧
              ∀ i ∈ S, pjL2 i (e i) = e i ∧
                ‖e i‖ ≤ C / Real.sqrt d * ‖w‖ ∧
                ‖linProjL2 S i (e i)‖ ≤ C / d * ‖w‖) ∧
            ∀ i ∈ S,
              linProjL2 (d := d) (M := M) S i = (condAffineSubspace (d := d) (M := M) S i).starProjection ∧
              ‖(ContinuousLinearMap.id ℂ (HaarL2 d M) - linProjL2 S i).comp
                ((pjL2 i).comp (linProjL2 S i))‖ ≤ C / Real.sqrt d ∧
              ∀ f : HaarL2 d M,
                ‖pjL2 i (linProjL2 S i f) - linProjL2 S i (pjL2 i (linProjL2 S i f))‖ ≤
                  C / Real.sqrt d * ‖f‖) := by
  refine ⟨64, by norm_num, 1 / 10000, by norm_num, ?_⟩
  intro d _ q M _ _ hq S hSq
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hq' : 10000 * q ^ 2 ≤ d := by
    rw [div_le_iff₀ hD] at hq
    have h2 : ((10000 * q ^ 2 : ℕ) : ℝ) ≤ d := by
      push_cast
      linarith
    exact_mod_cast h2
  have hk16 : 16 * S.card ^ 2 ≤ d :=
    le_trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hSq 2)) hq'
  refine ⟨fun w hw => ?_, fun hlt => ?_⟩
  · rw [norm_sq_gamL2]
    calc |HM.l2sq (HM.gam S w) - ‖w‖ ^ 2| ≤ 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 :=
          HM.l2sq_gam_sub S hk16 w hw
      _ ≤ 64 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _))
            (sq_nonneg _)
  · have hSm : HM.Small d S.card := by
      show 10000 * (S.card + 1) ^ 2 ≤ d
      exact le_trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2)) hq'
    obtain ⟨h400, -, -, -⟩ := HMOneStepAux.small_facts hSm
    refine ⟨HMOneStepAux.splitL S, fun w hw => HM.split_norm S hSm w hw,
      fun w hw j => HM.split_tl S hSm w hw j, fun w hw => ?_, fun w hw => ?_,
      fun i hi => ?_⟩
    · calc traceNorm (∑ j : Fin d, HM.hidTrace (HMOneStepAux.splitL S w j) -
            HM.omegaQ (HM.hidTrace w))
          ≤ 16 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 := HM.split_state S hSm w hw
        _ ≤ 64 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (Nat.cast_nonneg _))
            (sq_nonneg _)
        _ = 64 * ((S.card : ℝ) + 1) * ‖w‖ ^ 2 / d := by ring
    · obtain ⟨hE0, hEi⟩ := HM.errE_props S hSm w hw
      let eC : Fin d → C(HM.UG d, HM.Vis d M) :=
        fun j => ⟨HM.errE S w j, (HM.err_continuous S w j).1⟩
      let RC : Fin d → C(HM.UG d, HM.Vis d M) :=
        fun j => ⟨HM.errR S w j, (HM.err_continuous S w j).2⟩
      refine ⟨fun j => toHaarL2 (eC j), fun j => toHaarL2 (RC j), ?_, ?_, ?_, ?_⟩
      · intro j
        unfold gamL2
        rw [pjL2_toHaarL2, ← map_sub, ← map_add]
        congr 1
        exact ContinuousMap.ext fun U => HM.step_decomp S w j U
      · simp_rw [norm_sq_toHaarL2]
        exact HM.errR_bound S hSm w hw
      · intro j hj
        have hzero : eC j = 0 := ContinuousMap.ext fun U => congrFun (hE0 j hj) U
        change toHaarL2 (eC j) = 0
        rw [hzero, map_zero]
      · intro i hi
        obtain ⟨h1, h2, h3⟩ := hEi i hi
        refine ⟨?_, ?_, ?_⟩
        · rw [pjL2_toHaarL2]
          congr 1
          exact ContinuousMap.ext fun U => h1 U
        · rw [norm_toHaarL2]
          exact h2.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _))
        · rw [linProjL2_toHaarL2, norm_toHaarL2]
          exact h3.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (norm_nonneg _))
    · refine ⟨linProjL2_eq_starProjection S i, ?_, ?_⟩
      · exact (linProjL2_opNorm_le S h400 i hi).trans
          (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
      · intro f
        exact (linProjL2_comm_apply_le S h400 i hi f).trans
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _))

end HaarL2Proj

/-! ==========================================================================
## Part 2: v2 Theorem 4 — Slot-Model Embeddings & Block-Switch Call Accounting
========================================================================== -/

section SlotEmbeddings

/-! ### Normalized slot-padding functional, Kronecker lift, and bilinear full switch -/

/-- Linear functional sending a matrix map `Φ` on `Fin d` to `Tr(Φ(|0⟩⟨0|))`.
On every trace-preserving map (in particular every quantum channel) it equals `1`;
used to pad early-stopped branches cleanly without creating free oracle calls. -/
def slotNorm {d : ℕ} [NeZero d] : MatrixMap (Fin d) (Fin d) →ₗ[ℂ] ℂ where
  toFun Φ := (Φ (Matrix.single (0 : Fin d) 0 1)).trace
  map_add' Φ Ψ := by simp [Matrix.trace_add]
  map_smul' c Φ := by simp [Matrix.trace_smul]

theorem slotNorm_channel {d : ℕ} [NeZero d] (C : Channel (Fin d) (Fin d)) :
    slotNorm C.map = 1 := by
  change (C.map (Matrix.single (0 : Fin d) 0 1)).trace = 1
  rw [C.tracePreserving, Matrix.trace_single_eq_same]

/-- Multilinear constant map padded to `q` slots by `∏ k, slotNorm (Φ k)`. -/
def multilinearPad {d q : ℕ} [NeZero d] {B O : Type} [Fintype B] [DecidableEq B]
    [Fintype O] [DecidableEq O] (M₀ : MatrixMap B O) :
    MultilinearMap ℂ (fun _ : Fin q => MatrixMap (Fin d) (Fin d)) (MatrixMap B O) where
  toFun Φ := (∏ k : Fin q, slotNorm (Φ k)) • M₀
  map_update_add' := by
    intro _ Φ i x y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, map_add]
    have hrest : ∀ v : MatrixMap (Fin d) (Fin d),
        ∏ k ∈ Finset.univ.erase i, slotNorm (Function.update Φ i v k) =
          ∏ k ∈ Finset.univ.erase i, slotNorm (Φ k) := fun v =>
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest (x + y), hrest x, hrest y, add_mul, add_smul]
  map_update_smul' := by
    intro _ Φ i c x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, map_smul, smul_eq_mul]
    have hrest : ∀ v : MatrixMap (Fin d) (Fin d),
        ∏ k ∈ Finset.univ.erase i, slotNorm (Function.update Φ i v k) =
          ∏ k ∈ Finset.univ.erase i, slotNorm (Φ k) := fun v =>
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest (c • x), hrest x, mul_assoc, mul_smul]

theorem multilinearPad_channels {d q : ℕ} [NeZero d] {B O : Type} [Fintype B] [DecidableEq B]
    [Fintype O] [DecidableEq O] (M₀ : MatrixMap B O) (Φ : Fin q → Channel (Fin d) (Fin d)) :
    multilinearPad M₀ (fun k => (Φ k).map) = M₀ := by
  change (∏ k : Fin q, slotNorm (Φ k).map) • M₀ = M₀
  simp [slotNorm_channel]

/-- `Φ ↦ Φ ⊗ id_M` as a `ℂ`-linear map on `MatrixMap`. -/
def kronRightIdLinear {a M : Type} [Fintype a] [DecidableEq a] [Fintype M] [DecidableEq M] :
    MatrixMap a a →ₗ[ℂ] MatrixMap (a × M) (a × M) where
  toFun Φ := MatrixMap.kron Φ (LinearMap.id : MatrixMap M M)
  map_add' Φ Ψ := SimulationEdgesAux.mapKron_add_left Φ Ψ LinearMap.id
  map_smul' c Φ := SimulationEdgesAux.mapKron_smul_left c Φ LinearMap.id

theorem kronRightIdLinear_channel {a M : Type} [Fintype a] [DecidableEq a]
    [Fintype M] [DecidableEq M] (C : Channel a a) :
    kronRightIdLinear (M := M) C.map = (C.prod (Channel.idChannel M)).map := by
  change MatrixMap.kron C.map LinearMap.id = MatrixMap.kron C.map (Channel.idChannel M).map
  rw [ProcessBoundAux.idChannel_map]

/-- Linear map `X ↦ fullSwitchOf Φ Ψ X` on `(a ⊕ a)` matrices. -/
def fullSwitchMap {a : Type} [Fintype a] [DecidableEq a] (Φ Ψ : MatrixMap a a) :
    MatrixMap (a ⊕ a) (a ⊕ a) where
  toFun := fullSwitchOf Φ Ψ
  map_add' X Y := by
    have hcb : ∀ (A B : MatrixMap a a) (U V : CMatrix a),
        crossBlock A B (U + V) = crossBlock A B U + crossBlock A B V := by
      intro A B U V
      ext p q
      simp only [crossBlock, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have h11 : (X + Y).toBlocks₁₁ = X.toBlocks₁₁ + Y.toBlocks₁₁ := rfl
    have h12 : (X + Y).toBlocks₁₂ = X.toBlocks₁₂ + Y.toBlocks₁₂ := rfl
    have h21 : (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ := rfl
    have h22 : (X + Y).toBlocks₂₂ = X.toBlocks₂₂ + Y.toBlocks₂₂ := rfl
    simp only [fullSwitchOf, h11, h12, h21, h22, map_add, hcb, Matrix.fromBlocks_add]
  map_smul' c X := by
    have hcb : ∀ (A B : MatrixMap a a) (U : CMatrix a),
        crossBlock A B (c • U) = c • crossBlock A B U := by
      intro A B U
      ext p q
      simp only [crossBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    have h11 : (c • X).toBlocks₁₁ = c • X.toBlocks₁₁ := rfl
    have h12 : (c • X).toBlocks₁₂ = c • X.toBlocks₁₂ := rfl
    have h21 : (c • X).toBlocks₂₁ = c • X.toBlocks₂₁ := rfl
    have h22 : (c • X).toBlocks₂₂ = c • X.toBlocks₂₂ := rfl
    simp only [fullSwitchOf, h11, h12, h21, h22, map_smul, hcb, Matrix.fromBlocks_smul,
      RingHom.id_apply]

/-- `fullSwitchMap` as a bilinear map in the two channel maps `(Φ, Ψ)`. -/
def fullSwitchBilinear {a : Type} [Fintype a] [DecidableEq a] :
    MatrixMap a a →ₗ[ℂ] MatrixMap a a →ₗ[ℂ] MatrixMap (a ⊕ a) (a ⊕ a) :=
  LinearMap.mk₂ ℂ fullSwitchMap
    (fun Φ₁ Φ₂ Ψ => LinearMap.ext fun X => ProcessBoundAux.fullSwitchOf_add_left Φ₁ Φ₂ Ψ X)
    (fun z Φ Ψ => LinearMap.ext fun X => ProcessBoundAux.fullSwitchOf_smul_left z Φ Ψ X)
    (fun Φ Ψ₁ Ψ₂ => LinearMap.ext fun X => ProcessBoundAux.fullSwitchOf_add_right Φ Ψ₁ Ψ₂ X)
    (fun z Φ Ψ => LinearMap.ext fun X => ProcessBoundAux.fullSwitchOf_smul_right z Φ Ψ X)

/-- The quantum switch of two channels on `a` as a channel on `a ⊕ a`. -/
def fullSwitchChannelSum {a : Type} [Fintype a] [DecidableEq a] (C₁ C₂ : Channel a a) :
    Channel (a ⊕ a) (a ⊕ a) :=
  ICO.EmbeddingChannels.krausChannel
    (fun p : (a × a) × (a × a) => ICO.SwitchObservable.switchKraus (C₁.kraus p.1) (C₂.kraus p.2))
    (by
      rw [Fintype.sum_prod_type]
      exact ICO.SwitchObservable.switch_kraus_complete C₁.kraus C₂.kraus
        (TC.kraus_complete_of_channel C₁) (TC.kraus_complete_of_channel C₂))

theorem fullSwitchChannelSum_map {a : Type} [Fintype a] [DecidableEq a] (C₁ C₂ : Channel a a) :
    (fullSwitchChannelSum C₁ C₂).map = fullSwitchMap C₁.map C₂.map := by
  apply LinearMap.ext
  intro X
  change ∑ p : (a × a) × (a × a),
      ICO.SwitchObservable.switchKraus (C₁.kraus p.1) (C₂.kraus p.2) * X *
        (ICO.SwitchObservable.switchKraus (C₁.kraus p.1) (C₂.kraus p.2))ᴴ =
    fullSwitchOf C₁.map C₂.map X
  rw [Fintype.sum_prod_type]
  change fullSwitch C₁.kraus C₂.kraus X = fullSwitchOf C₁.map C₂.map X
  rw [fullSwitch_eq_fullSwitchOf, ← C₁.map_eq_ofKraus, ← C₂.map_eq_ofKraus]

/-- Iterated composition `C^m` of a channel `C : Channel a a`. -/
def channelPow {a : Type} [Fintype a] [DecidableEq a] (C : Channel a a) : ℕ → Channel a a
  | 0 => Channel.idChannel a
  | m + 1 => C.comp (channelPow C m)

theorem channelPow_map {a : Type} [Fintype a] [DecidableEq a] (C : Channel a a) (m : ℕ) :
    (channelPow C m).map = (List.ofFn fun _ : Fin m => C.map).prod := by
  induction m with
  | zero =>
    rw [channelPow, ProcessBoundAux.idChannel_map, List.ofFn_zero, List.prod_nil]
    rfl
  | succ m ih =>
    rw [channelPow, TC.channel_comp_map, List.ofFn_succ, List.prod_cons, ← ih]
    rfl

/-! ### Multilinear composition combinators -/

/-- Post-composition by a fixed linear map `Ψ` as a linear map on `MatrixMap`. -/
private def postCompLinear {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (Ψ : MatrixMap A B) : MatrixMap B C →ₗ[ℂ] MatrixMap A C where
  toFun Φ := Φ.comp Ψ
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

/-- Composition of two multilinear `MatrixMap`-valued functions on disjoint slot sets `ι₁ ⊕ ι₂`. -/
private def compMultilinear {V A B C ι₁ ι₂ : Type} [AddCommMonoid V] [Module ℂ V]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (tail : MultilinearMap ℂ (fun _ : ι₂ => V) (MatrixMap B C))
    (head : MultilinearMap ℂ (fun _ : ι₁ => V) (MatrixMap A B)) :
    MultilinearMap ℂ (fun _ : ι₁ ⊕ ι₂ => V) (MatrixMap A C) where
  toFun Φ := (tail (fun j => Φ (Sum.inr j))).comp (head (fun i => Φ (Sum.inl i)))
  map_update_add' := by
    intro _ Φ s x y
    rcases s with i₀ | j₀
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inl i₀) v (Sum.inl i)) =
          Function.update (fun i => Φ (Sum.inl i)) i₀ v := fun v => by
        funext i
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h')), Function.update_of_ne h]
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inl i₀) v (Sum.inr j)) =
          fun j => Φ (Sum.inr j) := fun v => by
        funext j; exact Function.update_of_ne (by simp) _ _
      rw [hinl, hinl, hinl, hinr, hinr, hinr, head.map_update_add]
      apply LinearMap.ext; intro X; simp
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inr j₀) v (Sum.inl i)) =
          fun i => Φ (Sum.inl i) := fun v => by
        funext i; exact Function.update_of_ne (by simp) _ _
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inr j₀) v (Sum.inr j)) =
          Function.update (fun j => Φ (Sum.inr j)) j₀ v := fun v => by
        funext j
        by_cases h : j = j₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h')), Function.update_of_ne h]
      rw [hinl, hinl, hinl, hinr, hinr, hinr, tail.map_update_add]
      apply LinearMap.ext; intro X; simp
  map_update_smul' := by
    intro _ Φ s c x
    rcases s with i₀ | j₀
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inl i₀) v (Sum.inl i)) =
          Function.update (fun i => Φ (Sum.inl i)) i₀ v := fun v => by
        funext i
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h')), Function.update_of_ne h]
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inl i₀) v (Sum.inr j)) =
          fun j => Φ (Sum.inr j) := fun v => by
        funext j; exact Function.update_of_ne (by simp) _ _
      rw [hinl, hinl, hinr, hinr, head.map_update_smul]
      apply LinearMap.ext; intro X; simp
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inr j₀) v (Sum.inl i)) =
          fun i => Φ (Sum.inl i) := fun v => by
        funext i; exact Function.update_of_ne (by simp) _ _
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inr j₀) v (Sum.inr j)) =
          Function.update (fun j => Φ (Sum.inr j)) j₀ v := fun v => by
        funext j
        by_cases h : j = j₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h')), Function.update_of_ne h]
      rw [hinl, hinl, hinr, hinr, tail.map_update_smul]
      apply LinearMap.ext; intro X; simp

/-- Prepend a single device-call slot `Fin 1` to `Fin q` (indexing `Fin (q + 1)`). -/
private def consMultilinear {d q : ℕ} {A B C : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (tail : MultilinearMap ℂ (fun _ : Fin q => MatrixMap (Fin d) (Fin d)) (MatrixMap B C))
    (head : MatrixMap (Fin d) (Fin d) →ₗ[ℂ] MatrixMap A B) :
    MultilinearMap ℂ (fun _ : Fin (q + 1) => MatrixMap (Fin d) (Fin d)) (MatrixMap A C) where
  toFun Φ := (tail (Fin.tail Φ)).comp (head (Φ 0))
  map_update_add' := by
    intro _ Φ i x y
    refine Fin.cases ?_ ?_ i
    · have htail : ∀ v : MatrixMap (Fin d) (Fin d), Fin.tail (Function.update Φ 0 v) = Fin.tail Φ :=
        fun v => funext fun k => by
          change Function.update Φ 0 v k.succ = Φ k.succ
          exact Function.update_of_ne (Fin.succ_ne_zero k) v Φ
      rw [Function.update_self, Function.update_self, Function.update_self,
        htail (x + y), htail x, htail y, map_add]
      apply LinearMap.ext; intro X; simp
    · intro j
      have hhead : ∀ v : MatrixMap (Fin d) (Fin d), Function.update Φ j.succ v 0 = Φ 0 :=
        fun v => Function.update_of_ne (Fin.succ_ne_zero j).symm v Φ
      have htail : ∀ v : MatrixMap (Fin d) (Fin d),
          Fin.tail (Function.update Φ j.succ v) = Function.update (Fin.tail Φ) j v := fun v => by
        funext k
        change Function.update Φ j.succ v k.succ = Function.update (Fin.tail Φ) j v k
        by_cases hk : k = j
        · subst hk; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h => hk (Fin.succ_inj.mp h)), Function.update_of_ne hk]
          rfl
      rw [hhead (x + y), hhead x, hhead y, htail (x + y), htail x, htail y, tail.map_update_add]
      apply LinearMap.ext; intro X; simp
  map_update_smul' := by
    intro _ Φ i c x
    refine Fin.cases ?_ ?_ i
    · have htail : ∀ v : MatrixMap (Fin d) (Fin d), Fin.tail (Function.update Φ 0 v) = Fin.tail Φ :=
        fun v => funext fun k => by
          change Function.update Φ 0 v k.succ = Φ k.succ
          exact Function.update_of_ne (Fin.succ_ne_zero k) v Φ
      rw [Function.update_self, Function.update_self, htail (c • x), htail x, map_smul]
      apply LinearMap.ext; intro X; simp
    · intro j
      have hhead : ∀ v : MatrixMap (Fin d) (Fin d), Function.update Φ j.succ v 0 = Φ 0 :=
        fun v => Function.update_of_ne (Fin.succ_ne_zero j).symm v Φ
      have htail : ∀ v : MatrixMap (Fin d) (Fin d),
          Fin.tail (Function.update Φ j.succ v) = Function.update (Fin.tail Φ) j v := fun v => by
        funext k
        change Function.update Φ j.succ v k.succ = Function.update (Fin.tail Φ) j v k
        by_cases hk : k = j
        · subst hk; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h => hk (Fin.succ_inj.mp h)), Function.update_of_ne hk]
          rfl
      rw [hhead (c • x), hhead x, htail (c • x), htail x, tail.map_update_smul]
      apply LinearMap.ext; intro X; simp

/-- Reindex the domain of a multilinear map along an equivalence `e : ι' ≃ ι`. -/
private def reindexMultilinear {V W ι ι' : Type} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] [DecidableEq ι]
    (e : ι' ≃ ι) (f : MultilinearMap ℂ (fun _ : ι => V) W) :
    MultilinearMap ℂ (fun _ : ι' => V) W where
  toFun Φ := f (Φ ∘ e.symm)
  map_update_add' := by
    intro _ Φ i x y
    have hupd : ∀ v : V, (Function.update Φ i v) ∘ e.symm = Function.update (Φ ∘ e.symm) (e i) v := by
      intro v
      funext j
      simp only [Function.comp_apply]
      by_cases h : e.symm j = i
      · have hj : j = e i := by rw [← h, Equiv.apply_symm_apply]
        subst hj
        rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
      · have hj : j ≠ e i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
        rw [Function.update_of_ne h, Function.update_of_ne hj]
        rfl
    rw [hupd, hupd, hupd, f.map_update_add]
  map_update_smul' := by
    intro _ Φ i c x
    have hupd : ∀ v : V, (Function.update Φ i v) ∘ e.symm = Function.update (Φ ∘ e.symm) (e i) v := by
      intro v
      funext j
      simp only [Function.comp_apply]
      by_cases h : e.symm j = i
      · have hj : j = e i := by rw [← h, Equiv.apply_symm_apply]
        subst hj
        rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
      · have hj : j ≠ e i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
        rw [Function.update_of_ne h, Function.update_of_ne hj]
        rfl
    rw [hupd, hupd, f.map_update_smul]

/-- Multilinear gate switching a block of `m₁` device calls against a block of `m₂` device calls,
acting on `(Fin d ⊕ Fin d) × M` (control-target plus untouched memory `M`). -/
def blockSwitchGateMultiMap {d : ℕ} {M : Type} [Fintype M] [DecidableEq M] (m₁ m₂ : ℕ) :
    MultilinearMap ℂ (fun _ : Fin m₁ ⊕ Fin m₂ => MatrixMap (Fin d) (Fin d))
      (MatrixMap ((Fin d ⊕ Fin d) × M) ((Fin d ⊕ Fin d) × M)) :=
  (kronRightIdLinear (a := Fin d ⊕ Fin d) (M := M)).compMultilinearMap
    ((TensorProduct.lift (fullSwitchBilinear (a := Fin d))).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ m₁ (MatrixMap (Fin d) (Fin d))).domCoprod
        (MultilinearMap.mkPiAlgebraFin ℂ m₂ (MatrixMap (Fin d) (Fin d)))))

private theorem blockSwitchGateMultiMap_apply {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (m₁ m₂ : ℕ) (Φ : Fin m₁ ⊕ Fin m₂ → MatrixMap (Fin d) (Fin d)) :
    blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂ Φ =
      kronRightIdLinear (M := M)
        (fullSwitchMap (List.ofFn fun i => Φ (Sum.inl i)).prod
          (List.ofFn fun j => Φ (Sum.inr j)).prod) := by
  unfold blockSwitchGateMultiMap
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul,
    MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rfl

private theorem blockSwitchGateMultiMap_cptp {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (m₁ m₂ : ℕ) (Φ : Fin m₁ ⊕ Fin m₂ → Channel (Fin d) (Fin d)) :
    ∃ D : Channel ((Fin d ⊕ Fin d) × M) ((Fin d ⊕ Fin d) × M),
      D.map = blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂ (fun k => (Φ k).map) := by
  obtain ⟨C₁, hC₁⟩ := ProcessBoundAux.exists_channel_ofFn_prod m₁ (fun i => Φ (Sum.inl i))
  obtain ⟨C₂, hC₂⟩ := ProcessBoundAux.exists_channel_ofFn_prod m₂ (fun j => Φ (Sum.inr j))
  refine ⟨(fullSwitchChannelSum C₁ C₂).prod (Channel.idChannel M), ?_⟩
  rw [blockSwitchGateMultiMap_apply, ← hC₁, ← hC₂, ← fullSwitchChannelSum_map,
    kronRightIdLinear_channel]

/-! ### Adaptive block-switch protocols (`BlockSwitchTree`) and slot-model embedding -/

/-- Finite adaptive quantum protocol with memory `M` and physical device-call cap `q`,
allowing early stopping (`stop`), single device calls (`query`, costing `1`),
coherent block-switch gates (`blockSwitch m₁ m₂`, switching a block of `m₁` calls against a
block of `m₂` calls at physical cost `m₁ + m₂`), and arbitrary adaptive classical instruments
(`node`). -/
inductive BlockSwitchTree (d : ℕ) (M O : Type) [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] :
    ℕ → (B : Type) → [Fintype B] → [DecidableEq B] → Type 1 where
  | stop {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
      (after : Channel B O) : BlockSwitchTree d M O q B
  | query {q : ℕ}
      (after : BlockSwitchTree d M O q (Fin d × M)) :
      BlockSwitchTree d M O (q + 1) (Fin d × M)
  | blockSwitch {q : ℕ} (m₁ m₂ : ℕ)
      (after : BlockSwitchTree d M O q ((Fin d ⊕ Fin d) × M)) :
      BlockSwitchTree d M O (q + (m₁ + m₂)) ((Fin d ⊕ Fin d) × M)
  | node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
      [DecidableEq B] [DecidableEq C] [DecidableEq L]
      (I : ICO.InstrumentCompression.Instrument B C L)
      (next : L → BlockSwitchTree d M O q C) :
      BlockSwitchTree d M O q B

/-- Operational channel of a `BlockSwitchTree` run with a single device channel `A`. -/
def BlockSwitchTree.channel {d q : ℕ} {M O B : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (tree : BlockSwitchTree d M O q B) (A : Channel (Fin d) (Fin d)) : Channel B O := by
  induction tree with
  | stop after => exact after
  | query _ ih => exact ih.comp (A.prod (Channel.idChannel M))
  | blockSwitch m₁ m₂ _ ih =>
      exact ih.comp ((fullSwitchChannelSum (channelPow A m₁) (channelPow A m₂)).prod
        (Channel.idChannel M))
  | node I _ ih => exact ICO.InstrumentCompression.adaptiveChannel I ih

/-- Inclusion of every ordinary adaptive query tree `ICO.BudgetQueryTree.Tree` (with a single
device plugged into both box slots) into `BlockSwitchTree` with the exact same call budget `q`. -/
def BlockSwitchTree.ofBudgetQueryTree {d q : ℕ} {M O B : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) : BlockSwitchTree d M O q B := by
  induction tree with
  | stop after => exact .stop after
  | query _ _ ih => exact .query ih
  | node I _ ih => exact .node I ih

theorem BlockSwitchTree.ofBudgetQueryTree_channel {d q : ℕ} {M O B : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) (A : Channel (Fin d) (Fin d)) :
    (BlockSwitchTree.ofBudgetQueryTree tree).channel A =
      tree.channel (A.prod (Channel.idChannel M)) (A.prod (Channel.idChannel M)) := by
  induction tree with
  | stop after =>
      exact TC.channel_ext rfl
  | query b after ih =>
      apply TC.channel_ext
      rw [ICO.BudgetQueryTree.Tree.query_map]
      cases b
      · change ((ofBudgetQueryTree after).channel A).map.comp (A.prod (Channel.idChannel M)).map = _
        rw [ih]
        rfl
      · change ((ofBudgetQueryTree after).channel A).map.comp (A.prod (Channel.idChannel M)).map = _
        rw [ih]
        rfl
  | node I next ih =>
      apply TC.channel_ext
      change ICO.InstrumentCompression.adaptiveMap I (fun l => (ofBudgetQueryTree (next l)).channel A) =
        ICO.InstrumentCompression.adaptiveMap I
          (fun l => (next l).channel (A.prod (Channel.idChannel M)) (A.prod (Channel.idChannel M)))
      congr 1
      funext l
      exact ih l

/-- Canonical equivalence splitting `Fin (q + (m₁ + m₂))` into `(Fin m₁ ⊕ Fin m₂) ⊕ Fin q`. -/
private def splitSlotsEquiv (q m₁ m₂ : ℕ) :
    Fin (q + (m₁ + m₂)) ≃ (Fin m₁ ⊕ Fin m₂) ⊕ Fin q :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin (m₁ + m₂))).trans
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin q))))

/-- Exact `q`-slot multilinear representation of a `BlockSwitchTree d M O q B`.
Early-stopped branches are padded via `multilinearPad` (evaluating `slotNorm` on unused slots);
each `query` consumes `1` slot; each `blockSwitch m₁ m₂` consumes `m₁ + m₂` slots. -/
def blockSwitchMultiMap {d q : ℕ} [NeZero d] {M O B : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (tree : BlockSwitchTree d M O q B) :
    MultilinearMap ℂ (fun _ : Fin q => MatrixMap (Fin d) (Fin d)) (MatrixMap B O) := by
  induction tree with
  | stop after => exact multilinearPad after.map
  | query _ ih => exact consMultilinear ih (kronRightIdLinear (a := Fin d) (M := M))
  | @blockSwitch q' m₁ m₂ _ ih =>
      exact reindexMultilinear (splitSlotsEquiv q' m₁ m₂)
        (compMultilinear ih (blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂))
  | node I _ ih =>
      exact ∑ l, (postCompLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap (ih l)

/-- On every `q`-tuple of quantum channels, `blockSwitchMultiMap tree` produces a CPTP channel. -/
theorem blockSwitchMultiMap_cptp {d q : ℕ} [NeZero d] {M O B : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (tree : BlockSwitchTree d M O q B) (Φ : Fin q → Channel (Fin d) (Fin d)) :
    ∃ C : Channel B O, C.map = blockSwitchMultiMap tree (fun k => (Φ k).map) := by
  induction tree with
  | stop after =>
      refine ⟨after, ?_⟩
      exact (multilinearPad_channels after.map Φ).symm
  | query after ih =>
      obtain ⟨C, hC⟩ := ih (Fin.tail Φ)
      refine ⟨C.comp ((Φ 0).prod (Channel.idChannel M)), ?_⟩
      change C.map.comp ((Φ 0).prod (Channel.idChannel M)).map =
        (blockSwitchMultiMap after (Fin.tail (fun k => (Φ k).map))).comp
          (kronRightIdLinear (M := M) (Φ 0).map)
      rw [kronRightIdLinear_channel, hC]
      rfl
  | @blockSwitch q' m₁ m₂ after ih =>
      let e := splitSlotsEquiv q' m₁ m₂
      let Φ' : (Fin m₁ ⊕ Fin m₂) ⊕ Fin q' → Channel (Fin d) (Fin d) := Φ ∘ e.symm
      obtain ⟨D, hD⟩ := blockSwitchGateMultiMap_cptp (d := d) (M := M) m₁ m₂ (fun s => Φ' (Sum.inl s))
      obtain ⟨C, hC⟩ := ih (fun k => Φ' (Sum.inr k))
      refine ⟨C.comp D, ?_⟩
      change C.map.comp D.map =
        (blockSwitchMultiMap after (fun j => (Φ (e.symm (Sum.inr j))).map)).comp
          (blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂ (fun i => (Φ (e.symm (Sum.inl i))).map))
      rw [hC, hD]
      rfl
  | @node _ _ C₀ L _ _ _ _ _ _ I next ih =>
      have h : ∀ l : L, ∃ C : Channel C₀ O, C.map = blockSwitchMultiMap (next l) (fun k => (Φ k).map) :=
        fun l => ih l Φ
      choose C hC using h
      refine ⟨ICO.InstrumentCompression.adaptiveChannel I C, ?_⟩
      change ∑ l, (C l).map.comp (ICO.InstrumentCompression.branchMap I l) =
        (∑ l, (postCompLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap
          (blockSwitchMultiMap (next l))) (fun k => (Φ k).map)
      simp only [MultilinearMap.sum_apply, LinearMap.compMultilinearMap_apply,
        postCompLinear, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hC l]

/-- On a uniform tuple `fun _ => A.map`, `blockSwitchMultiMap tree` agrees identically with the
operational channel `(tree.channel A).map`. -/
theorem blockSwitchMultiMap_diag {d q : ℕ} [NeZero d] {M O B : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (tree : BlockSwitchTree d M O q B) (A : Channel (Fin d) (Fin d)) :
    blockSwitchMultiMap tree (fun _ => A.map) = (tree.channel A).map := by
  induction tree with
  | stop after =>
      exact multilinearPad_channels after.map (fun _ => A)
  | query after ih =>
      change (blockSwitchMultiMap after (fun _ => A.map)).comp (kronRightIdLinear (M := M) A.map) =
        (after.channel A).map.comp (A.prod (Channel.idChannel M)).map
      rw [ih, kronRightIdLinear_channel]
  | @blockSwitch q' m₁ m₂ after ih =>
      change (blockSwitchMultiMap after (fun _ => A.map)).comp
          (blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂ (fun _ => A.map)) =
        (after.channel A).map.comp
          (((fullSwitchChannelSum (channelPow A m₁) (channelPow A m₂)).prod
            (Channel.idChannel M)).map)
      rw [ih, blockSwitchGateMultiMap_apply, ← channelPow_map, ← channelPow_map,
        ← fullSwitchChannelSum_map, kronRightIdLinear_channel]
  | node I next ih =>
      change (∑ l, (postCompLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap
          (blockSwitchMultiMap (next l))) (fun _ => A.map) =
        ∑ l, ((next l).channel A).map.comp (ICO.InstrumentCompression.branchMap I l)
      simp only [MultilinearMap.sum_apply, LinearMap.compMultilinearMap_apply,
        postCompLinear, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih l]

/-- Embed every adaptive block-switch protocol `BlockSwitchTree d M O q PUnit` into
`Indefinite.QueryProcess (Fin d) O (Fin q)` with the **exact same physical call cap `q`**. -/
def blockSwitchTree_to_queryProcess {d q : ℕ} [NeZero d] {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (tree : BlockSwitchTree d M O q PUnit) :
    Indefinite.QueryProcess (Fin d) O (Fin q) where
  out := (LinearMap.applyₗ' ℂ (1 : CMatrix PUnit)).compMultilinearMap (blockSwitchMultiMap tree)
  out_posSemidef Φ := by
    obtain ⟨C, hC⟩ := blockSwitchMultiMap_cptp tree Φ
    change (blockSwitchMultiMap tree (fun k => (Φ k).map) (1 : CMatrix PUnit)).PosSemidef
    rw [← hC]
    exact C.mapsPositive (1 : CMatrix PUnit) Matrix.PosSemidef.one
  out_trace Φ := by
    obtain ⟨C, hC⟩ := blockSwitchMultiMap_cptp tree Φ
    change (blockSwitchMultiMap tree (fun k => (Φ k).map) (1 : CMatrix PUnit)).trace = 1
    rw [← hC, C.tracePreserving]
    simp

theorem blockSwitchTree_to_queryProcess_out {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : BlockSwitchTree d M O q PUnit) (A : Channel (Fin d) (Fin d)) :
    (blockSwitchTree_to_queryProcess tree).out (fun _ => A.map) = (tree.channel A).map 1 := by
  change blockSwitchMultiMap tree (fun _ => A.map) 1 = (tree.channel A).map 1
  rw [blockSwitchMultiMap_diag]

/-- **v2 Theorem 4 embedding (`adaptive_tree_to_queryProcess`)**:
Every finite adaptive query tree `ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit` (using a single
device up to `q` times, with early stopping padded cleanly without free calls) embeds into
`Indefinite.QueryProcess (Fin d) O (Fin q)` with the **exact same physical call cap `q`**. -/
def adaptive_tree_to_queryProcess {d q : ℕ} [NeZero d] {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) :
    Indefinite.QueryProcess (Fin d) O (Fin q) :=
  blockSwitchTree_to_queryProcess (BlockSwitchTree.ofBudgetQueryTree tree)

theorem adaptive_tree_to_queryProcess_out_channel {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (A : Channel (Fin d) (Fin d)) :
    (adaptive_tree_to_queryProcess tree).out (fun _ => A.map) =
      (tree.channel (A.prod (Channel.idChannel M)) (A.prod (Channel.idChannel M))).map 1 := by
  unfold adaptive_tree_to_queryProcess
  rw [blockSwitchTree_to_queryProcess_out, BlockSwitchTree.ofBudgetQueryTree_channel]

theorem adaptive_tree_to_queryProcess_out_kraus {d q : ℕ} [NeZero d] {M O I : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (adaptive_tree_to_queryProcess tree).out (fun _ => MatrixMap.ofKraus K) =
      circuitState tree K K hK hK := by
  let A : Channel (Fin d) (Fin d) := ICO.EmbeddingChannels.krausChannel K hK
  have hA : A.prod (Channel.idChannel M) = ICO.AllChannelDilation.oracleChannel (M := M) K hK :=
    TC.channel_ext (TC.prod_id_map_ofKraus M (TC.krausChannel_map K hK))
  have h1 := adaptive_tree_to_queryProcess_out_channel tree A
  simpa only [A, TC.krausChannel_map, hA, circuitState] using h1

/-- Binary acceptance effect `|true⟩⟨true|` on `Bool`. -/
def trueEffect : Matrix Bool Bool ℂ := Matrix.single true true 1

theorem trueEffect_nonneg : (0 : Matrix Bool Bool ℂ) ≤ trueEffect := by
  rw [Matrix.nonneg_iff_posSemidef]
  have h : trueEffect = trueEffectᴴ * trueEffect := by
    ext a b
    cases a <;> cases b <;> simp [trueEffect, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trueEffect_le_one : trueEffect ≤ (1 : Matrix Bool Bool ℂ) := by
  rw [Matrix.le_iff]
  have h : (1 : Matrix Bool Bool ℂ) - trueEffect =
      (Matrix.single false false (1 : ℂ))ᴴ * Matrix.single false false (1 : ℂ) := by
    ext a b
    cases a <;> cases b <;> simp [trueEffect, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trace_mul_trueEffect_re (ρ : Matrix Bool Bool ℂ) :
    (ρ * trueEffect).trace.re = (ρ true true).re := by
  have h : (ρ * trueEffect).trace = ρ true true := by
    simp [trueEffect, Matrix.trace, Matrix.mul_apply]
  rw [h]

theorem adaptive_tree_to_queryProcess_acceptProbability {d q : ℕ} [NeZero d] {M I : Type}
    [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit)
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ((adaptive_tree_to_queryProcess tree).out (fun _ => MatrixMap.ofKraus K) * trueEffect).trace.re =
      acceptProbability tree K K hK hK := by
  rw [adaptive_tree_to_queryProcess_out_kraus, trace_mul_trueEffect_re]
  rfl

/-! ### Inherited `Ω(1/p)` lower bounds for adaptive trees and adaptive block-switch protocols -/

/-- Every adaptive query tree `ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit` distinguishing
fixed-basis dephasing from depolarizing noise with success `≥ 2/3` satisfies `1 / (3 * p) ≤ q`
(inherited directly from `Indefinite.switch_lower_bound` via `adaptive_tree_to_queryProcess`). -/
theorem adaptive_tree_switch_lower_bound {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (hdeph : 2 / 3 ≤ acceptProbability tree
      (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U)
      (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U))
    (hdepol : acceptProbability tree
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete ⟨hp0.le, hp1⟩)
      (promiseDepolarizingKraus_complete ⟨hp0.le, hp1⟩) ≤ 1 / 3) :
    1 / (3 * p) ≤ (q : ℝ) := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  have h1 : 2 / 3 ≤ ((adaptive_tree_to_queryProcess tree).out
      (fun _ => promiseDephasing p (U : CMatrix (Fin d))) * trueEffect).trace.re := by
    rw [← ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)),
      adaptive_tree_to_queryProcess_acceptProbability]
    exact hdeph
  have h2 : ((adaptive_tree_to_queryProcess tree).out
      (fun _ => promiseDepolarizing p) * trueEffect).trace.re ≤ 1 / 3 := by
    rw [← ofKraus_promiseDepolarizingKraus hp, adaptive_tree_to_queryProcess_acceptProbability]
    exact hdepol
  have hlb := switch_lower_bound (adaptive_tree_to_queryProcess tree) trueEffect
    trueEffect_nonneg trueEffect_le_one hp0 hp1 U h1 h2
  simpa only [Fintype.card_fin] using hlb

/-- Same `1 / (3 * p) ≤ q` lower bound for adaptive query trees against the fresh-basis average
`freshOutput (adaptive_tree_to_queryProcess tree) p`. -/
theorem adaptive_tree_switch_lower_bound_fresh {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (hdeph : 2 / 3 ≤ acceptProbability tree
      (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U)
      (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U))
    (hfresh : (freshOutput (adaptive_tree_to_queryProcess tree) p * trueEffect).trace.re ≤ 1 / 3) :
    1 / (3 * p) ≤ (q : ℝ) := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  have h1 : 2 / 3 ≤ ((adaptive_tree_to_queryProcess tree).out
      (fun _ => promiseDephasing p (U : CMatrix (Fin d))) * trueEffect).trace.re := by
    rw [← ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)),
      adaptive_tree_to_queryProcess_acceptProbability]
    exact hdeph
  have hlb := switch_lower_bound_fresh (adaptive_tree_to_queryProcess tree) trueEffect
    trueEffect_nonneg trueEffect_le_one hp0 hp1 U h1 hfresh
  simpa only [Fintype.card_fin] using hlb

/-- Every adaptive block-switch protocol `BlockSwitchTree d M Bool q PUnit` distinguishing
fixed-basis dephasing from depolarizing noise with success `≥ 2/3` requires `1 / (3 * p) ≤ q`
physical device calls. -/
theorem blockSwitchTree_switch_lower_bound {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    {M : Type} [Fintype M] [DecidableEq M]
    (tree : BlockSwitchTree d M Bool q PUnit)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (hdeph : 2 / 3 ≤ (((tree.channel
      (ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U))).map 1) true true).re)
    (hdepol : (((tree.channel
      (ICO.EmbeddingChannels.krausChannel (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDepolarizingKraus_complete ⟨hp0.le, hp1⟩))).map 1) true true).re ≤ 1 / 3) :
    1 / (3 * p) ≤ (q : ℝ) := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  let AU := ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
    (promiseDephasingKraus_complete hp U)
  let AM := ICO.EmbeddingChannels.krausChannel (promiseDepolarizingKraus (n := Fin d) p)
    (promiseDepolarizingKraus_complete hp)
  have h1 : 2 / 3 ≤ ((blockSwitchTree_to_queryProcess tree).out
      (fun _ => promiseDephasing p (U : CMatrix (Fin d))) * trueEffect).trace.re := by
    rw [← ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)),
      ← TC.krausChannel_map _ (promiseDephasingKraus_complete hp U)]
    change 2 / 3 ≤ ((blockSwitchTree_to_queryProcess tree).out (fun _ => AU.map) * trueEffect).trace.re
    rw [blockSwitchTree_to_queryProcess_out, trace_mul_trueEffect_re]
    exact hdeph
  have h2 : ((blockSwitchTree_to_queryProcess tree).out
      (fun _ => promiseDepolarizing p) * trueEffect).trace.re ≤ 1 / 3 := by
    rw [← ofKraus_promiseDepolarizingKraus hp,
      ← TC.krausChannel_map _ (promiseDepolarizingKraus_complete hp)]
    change ((blockSwitchTree_to_queryProcess tree).out (fun _ => AM.map) * trueEffect).trace.re ≤ 1 / 3
    rw [blockSwitchTree_to_queryProcess_out, trace_mul_trueEffect_re]
    exact hdepol
  have hlb := switch_lower_bound (blockSwitchTree_to_queryProcess tree) trueEffect
    trueEffect_nonneg trueEffect_le_one hp0 hp1 U h1 h2
  simpa only [Fintype.card_fin] using hlb

/-- Fresh-basis variant of `blockSwitchTree_switch_lower_bound`. -/
theorem blockSwitchTree_switch_lower_bound_fresh {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    {M : Type} [Fintype M] [DecidableEq M]
    (tree : BlockSwitchTree d M Bool q PUnit)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (hdeph : 2 / 3 ≤ (((tree.channel
      (ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U))).map 1) true true).re)
    (hfresh : (freshOutput (blockSwitchTree_to_queryProcess tree) p * trueEffect).trace.re ≤ 1 / 3) :
    1 / (3 * p) ≤ (q : ℝ) := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  let AU := ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
    (promiseDephasingKraus_complete hp U)
  have h1 : 2 / 3 ≤ ((blockSwitchTree_to_queryProcess tree).out
      (fun _ => promiseDephasing p (U : CMatrix (Fin d))) * trueEffect).trace.re := by
    rw [← ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)),
      ← TC.krausChannel_map _ (promiseDephasingKraus_complete hp U)]
    change 2 / 3 ≤ ((blockSwitchTree_to_queryProcess tree).out (fun _ => AU.map) * trueEffect).trace.re
    rw [blockSwitchTree_to_queryProcess_out, trace_mul_trueEffect_re]
    exact hdeph
  have hlb := switch_lower_bound_fresh (blockSwitchTree_to_queryProcess tree) trueEffect
    trueEffect_nonneg trueEffect_le_one hp0 hp1 U h1 hfresh
  simpa only [Fintype.card_fin] using hlb

/-! ### Explicit block-switch upper witness and `2m` per-trial physical call accounting -/

/-- **v2 Theorem 4 upper witness (`block_switch_query_cost`)**:
Explicitly records that:
1. One block-switch trial switching two `m`-query blocks (`blockTrialProcess m`) uses `2m`
   physical device-call slots (`Fintype.card (Fin m ⊕ Fin m) = 2 * m`).
2. `r` independent trials (`switch_test_is_process m r`) use `r * (2 * m)` physical calls and
   reproduce `allPlusProbability K hK m r` via an explicit effect `0 ≤ E ≤ 1`.
3. For `d ≥ 2` and `0 < p ≤ 1`, the 12-trial block-switch protocol with block length
   `m = blockLength p = ⌈1/p⌉` uses `12 * (2 * m) = 24 * ⌈1/p⌉ ≤ 48 / p` physical calls,
   accepts every fixed-basis dephasing channel `E_{p,U}` with probability `1`, and accepts both
   `promiseDepolarizing p` and the fresh-basis average `freshOutput P p` with probability `< 1/3`. -/
theorem block_switch_query_cost {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ m : ℕ, Fintype.card (Fin m ⊕ Fin m) = 2 * m) ∧
    (∀ m r : ℕ, Fintype.card (Fin r × (Fin m ⊕ Fin m)) = r * (2 * m)) ∧
    ∃ (P : QueryProcess (Fin d) (Fin 12 → Fin d ⊕ Fin d)
        (Fin 12 × (Fin (blockLength p) ⊕ Fin (blockLength p))))
      (E : Matrix (Fin 12 → Fin d ⊕ Fin d) (Fin 12 → Fin d ⊕ Fin d) ℂ),
      0 ≤ E ∧ E ≤ 1 ∧
      Fintype.card (Fin 12 × (Fin (blockLength p) ⊕ Fin (blockLength p))) =
        12 * (2 * blockLength p) ∧
      ((12 * (2 * blockLength p) : ℕ) : ℝ) ≤ 48 / p ∧
      (∀ {ι : Type} [Fintype ι] (K : ι → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1),
        allPlusProbability K hK (blockLength p) 12 =
          ((P.out fun _ => MatrixMap.ofKraus K) * E).trace.re) ∧
      (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((P.out fun _ => promiseDephasing p (U : CMatrix (Fin d))) * E).trace.re = 1) ∧
      ((P.out fun _ => promiseDepolarizing p) * E).trace.re < 1 / 3 ∧
      (freshOutput P p * E).trace.re < 1 / 3 := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  refine ⟨fun m => by simp [two_mul], fun m r => card_trial_slots m r, ?_⟩
  obtain ⟨P, E, hE0, hE1, hPE⟩ := switch_test_is_process (n := Fin d) (blockLength p) 12
  obtain ⟨hdeph, hdepol, hcount⟩ := switch_test (n := Fin d) hp0 hp1
  have hfreshEq : freshOutput P p = P.out fun _ => promiseDepolarizing p := by
    ext a b
    rw [freshOutput, Matrix.of_apply]
    exact process_fresh_basis P p a b
  have hM : ((P.out fun _ => promiseDepolarizing p) * E).trace.re < 1 / 3 := by
    have h1 := hPE (promiseDepolarizingKraus (n := Fin d) p) (promiseDepolarizingKraus_complete hp)
    rw [ofKraus_promiseDepolarizingKraus hp] at h1
    rw [← h1]
    exact hdepol _ _ _ (ofKraus_promiseDepolarizingKraus hp)
  refine ⟨P, E, hE0, hE1, card_trial_slots (blockLength p) 12, hcount, hPE, ?_, hM, ?_⟩
  · intro U
    have h1 := hPE (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U)
    rw [ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d))] at h1
    rw [← h1]
    exact hdeph U _ _ _ (ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)))
  · rw [hfreshEq]
    exact hM

/-- **v2 Theorem 4 bundled statement**: combines the explicit `O(1/p)` block-switch upper witness
(`2m` physical calls per `m`-query block switch), the `1 / (3 * p)` lower bound for every adaptive
block-switch protocol (`BlockSwitchTree`) via exact-cap `QueryProcess` embedding, and the
`Ω(√d / p)` lower bound for every ordinary adaptive query tree (`ICO.BudgetQueryTree.Tree`). -/
theorem theorem4_v2 :
    (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
      ∃ (P : QueryProcess (Fin d) (Fin 12 → Fin d ⊕ Fin d)
          (Fin 12 × (Fin (blockLength p) ⊕ Fin (blockLength p))))
        (E : Matrix (Fin 12 → Fin d ⊕ Fin d) (Fin 12 → Fin d ⊕ Fin d) ℂ),
        0 ≤ E ∧ E ≤ 1 ∧
        (Fintype.card (Fin 12 × (Fin (blockLength p) ⊕ Fin (blockLength p))) : ℝ) ≤ 48 / p ∧
        (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((P.out fun _ => promiseDephasing p (U : CMatrix (Fin d))) * E).trace.re = 1) ∧
        (freshOutput P p * E).trace.re < 1 / 3) ∧
    (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1),
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : BlockSwitchTree d M Bool q PUnit) (U : Matrix.unitaryGroup (Fin d) ℂ),
        2 / 3 ≤ (((tree.channel
          (ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U))).map 1) true true).re →
        (freshOutput (blockSwitchTree_to_queryProcess tree) p * trueEffect).trace.re ≤ 1 / 3 →
        1 / (3 * p) ≤ (q : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
          (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
            2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U)) →
          acceptProbability tree (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) ≤ 1 / 3 →
          c * Real.sqrt d / p ≤ q) := by
  refine ⟨?_, ?_, ordinary_lower_bound⟩
  · intro d _ hd p hp0 hp1
    obtain ⟨_, _, P, E, hE0, hE1, hcard, hcost, _, hdeph, _, hfresh⟩ :=
      block_switch_query_cost (d := d) hd hp0 hp1
    refine ⟨P, E, hE0, hE1, ?_, hdeph, hfresh⟩
    rw [hcard]
    exact hcost
  · intro d _ hd p hp0 hp1 q M _ _ tree U hdeph hfresh
    exact blockSwitchTree_switch_lower_bound_fresh hd tree hp0 hp1 U hdeph hfresh

end SlotEmbeddings

end

end Indefinite.V2
