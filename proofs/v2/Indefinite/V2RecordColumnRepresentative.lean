import Indefinite.V2QualifiedHM

/-!
# Dependence on selected columns for the Haar projection

Invariance in the full Haar space is equivalent to having a strongly
measurable representative that is constant on each fibre of the column map.
The subgroup average selects one representative for the whole fibre.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000
open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal NNReal

namespace Indefinite.V2
noncomputable section

namespace ColumnFibre

/- The elementary block identities below are the local ingredients of
   V2QualifiedHM, now used for an arbitrary measurable representative. -/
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
variable [NeZero d]
private theorem embU_mul_aux (T : Finset (Fin d))
    (W W' : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    HMChanceAux.embU T (W * W') = HMChanceAux.embU T W * HMChanceAux.embU T W' :=
  Subtype.ext (embC_mul_aux T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) W')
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

end ColumnFibre

open scoped Indefinite.HMChanceAux
variable {d : ℕ} [NeZero d] {M : Type} [Fintype M]

/-- Invariant classes admit representatives depending pointwise only on the
selected columns, even though the null set in each right translation may vary. -/
theorem mem_dependsOnL2_iff_exists_representative (T : Finset (Fin d)) (f : HaarL2 d M) :
    f ∈ dependsOnL2 T ↔
    ∃ g : HM.UG d → HM.Vis d M, StronglyMeasurable g ∧ HM.DependsOn T g ∧
      (f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] g := by
  classical
  constructor
  · intro hf
    by_cases hT : Nonempty {l // l ∉ T}
    · letI : Nonempty {l // l ∉ T} := hT
      let G := Matrix.unitaryGroup {l // l ∉ T} ℂ
      let ν : Measure G := unitaryHaarMeasure (a := {l // l ∉ T})
      let act : HM.UG d × G → HM.UG d := fun x => x.1 * HMChanceAux.embU T x.2
      have ha : Continuous act :=
        continuous_fst.mul ((HMChanceAux.continuous_embU T).comp continuous_snd)
      have hF : StronglyMeasurable (fun x : HM.UG d × G => f (act x)) :=
        (Lp.stronglyMeasurable f).comp_measurable ha.measurable
      have hm : MeasurableSet {x : HM.UG d × G | f x.1 = f (act x)} :=
        measurableSet_eq_fun ((Lp.stronglyMeasurable f).measurable.comp measurable_fst) hF.measurable
      have hfix : ∀ᵐ U ∂HM.haar d, ∀ᵐ W ∂ν, f U = f (U * HMChanceAux.embU T W) := by
        refine (Measure.ae_ae_comm (p := fun U W => f U = f (U * HMChanceAux.embU T W)) hm).mpr ?_
        refine Filter.Eventually.of_forall fun W => ?_
        have h := rightMulL2_coeFn_ae (HMChanceAux.embU T W) f
        rw [(mem_dependsOnL2_iff T f).mp hf W] at h
        exact h
      refine ⟨fun U => ∫ W, f (U * HMChanceAux.embU T W) ∂ν,
        hF.integral_prod_right', ?_, ?_⟩
      · intro U V hUV
        obtain ⟨W₀, rfl⟩ := ColumnFibre.exists_embU_aux T U V hUV
        simp only [mul_assoc, ← ColumnFibre.embU_mul_aux]
        exact (integral_mul_left_eq_self (fun W => f (U * HMChanceAux.embU T W)) W₀).symm
      · filter_upwards [hfix] with U hU
        rw [integral_congr_ae (show (fun W => f (U * HMChanceAux.embU T W)) =ᵐ[ν]
          (fun _ => f U) from hU.mono fun _ h => h.symm)]
        simp [ν]
    · refine ⟨f, (Lp.stronglyMeasurable f), ?_, Filter.EventuallyEq.rfl⟩
      intro U V hUV
      have h : U = V := by
        apply Subtype.ext
        ext a l
        exact hUV l (by by_contra hl; exact hT ⟨⟨l, hl⟩⟩) a
      exact congrArg (fun W => f W) h
  · rintro ⟨g, _, hg, hfg⟩
    exact mem_dependsOnL2_of_ae_dependsOn T hfg hg

/-- Exact converse to the representative-to-invariance implication. -/
theorem mem_dependsOnL2_iff_ae_dependsOn (T : Finset (Fin d)) (f : HaarL2 d M) :
    f ∈ dependsOnL2 T ↔
    ∃ g : HM.UG d → HM.Vis d M,
      (f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] g ∧ HM.DependsOn T g := by
  constructor
  · intro hf
    obtain ⟨g, _, h, hfg⟩ := (mem_dependsOnL2_iff_exists_representative T f).mp hf
    exact ⟨g, hfg, h⟩
  · rintro ⟨g, hfg, h⟩
    exact mem_dependsOnL2_of_ae_dependsOn T hfg h

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal

private theorem haar_sum_representative {ι : Type} (s : Finset ι)
    (F : ι → HaarL2 d M) (g : ι → HM.UG d → HM.Vis d M)
    (hg : ∀ i, (F i : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] g i) :
    ((∑ i ∈ s, F i : HaarL2 d M) : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d]
      fun U => ∑ i ∈ s, g i U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero (HM.Vis d M) 2 (HM.haar d)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [hg i, ih] with U h₁ h₂
    exact congrArg₂ (· + ·) h₁ h₂

variable [DecidableEq M]

omit [DecidableEq M] in
private theorem affine_representative (i : Fin d) (z : HaarL2 d M)
    (Z : Fin d → Fin d → HaarL2 d M) (v : HM.UG d → HM.Vis d M)
    (V : Fin d → Fin d → HM.UG d → HM.Vis d M)
    (hz : (z : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] v)
    (hZ : ∀ a b, (Z a b : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d] V a b) :
    ((z + ∑ a : Fin d, ∑ b : Fin d, mulEntryL2 i a b (Z a b) : HaarL2 d M) :
      HM.UG d → HM.Vis d M) =ᵐ[HM.haar d]
        fun U => v U + ∑ a : Fin d, ∑ b : Fin d,
          ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) i a b • V a b U := by
  refine (Lp.coeFn_add _ _).trans (hz.add ?_)
  refine haar_sum_representative Finset.univ _
    (fun a U => ∑ b : Fin d,
      ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) i a b • V a b U) ?_
  intro a
  refine haar_sum_representative Finset.univ _
    (fun b U => ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) i a b • V a b U) ?_
  intro b
  refine (mulEntryL2_coeFn_ae i a b (Z a b)).trans ?_
  filter_upwards [hZ a b] with U hU
  exact congrArg (fun x => ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) i a b • x) hU

/-- The Haar projector of the recorded-measurement lemma fixes exactly the
affine functions whose square-integrable coefficients are pointwise functions
of the other seen columns. The equality defining the full class is almost sure. -/
theorem linProjL2_eq_self_iff_column_representatives (S : Finset (Fin d)) (i : Fin d)
    (f : HaarL2 d M) :
    linProjL2 S i f = f ↔
    ∃ (z : HM.UG d → HM.Vis d M) (Z : Fin d → Fin d → HM.UG d → HM.Vis d M),
      MemLp z 2 (HM.haar d) ∧ HM.DependsOn (S.erase i) z ∧
      (∀ a b, MemLp (Z a b) 2 (HM.haar d) ∧ HM.DependsOn (S.erase i) (Z a b)) ∧
      (f : HM.UG d → HM.Vis d M) =ᵐ[HM.haar d]
        fun U => z U + ∑ a : Fin d, ∑ b : Fin d,
          ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) i a b • Z a b U := by
  classical
  rw [← mem_condAffineSubspace_iff]
  constructor
  · rintro ⟨z, Z, hz, hZ, rfl⟩
    obtain ⟨v, hv, hdv⟩ := (mem_dependsOnL2_iff_ae_dependsOn _ z).mp hz
    choose V hV hdV using fun a b =>
      (mem_dependsOnL2_iff_ae_dependsOn _ (Z a b)).mp (hZ a b)
    exact ⟨v, V, MemLp.ae_eq hv (Lp.memLp z), hdv,
      fun a b => ⟨MemLp.ae_eq (hV a b) (Lp.memLp _), hdV a b⟩,
      affine_representative i z Z v V hv hV⟩
  · rintro ⟨z, Z, hz, hdz, hZ, hf⟩
    refine ⟨hz.toLp z, fun a b => (hZ a b).1.toLp (Z a b),
      mem_dependsOnL2_of_ae_dependsOn _ hz.coeFn_toLp hdz,
      fun a b => mem_dependsOnL2_of_ae_dependsOn _ (hZ a b).1.coeFn_toLp (hZ a b).2, ?_⟩
    apply Lp.ext
    exact hf.trans (affine_representative i _ _ z Z hz.coeFn_toLp
      (fun a b => (hZ a b).1.coeFn_toLp)).symm

end
end Indefinite.V2
