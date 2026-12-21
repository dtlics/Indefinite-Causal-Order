import Indefinite.HMGamma

/-!
# Lemma 7 blueprint: the projector `L_{S,i}` onto functions linear in `P_i`

Appendix H (`sec:errcall`): "Let `L_i = L_{S,i}` be the `L²` projector onto functions
`z + Σ_{a,b} (P_i)_{ab} Z_{ab}` whose coefficients depend only on the other seen columns."

Given the columns in `T = S \ {i}`, the column `u_i` is uniform on the unit sphere of the
`n`-dimensional complement, `n = d - |T|`, and the reproducing kernel of the span of
`{1, u_a conj(u_b)}` on that sphere is `K(u, v) = n(n+1)|⟨u, v⟩|² - n`.  Resampling the columns
outside `T` by right multiplication with a Haar unitary of the complement gives the concrete
formula `linProj`, which is the orthogonal projection (`linProj_selfAdjoint`, `linProj_idem`)
onto that space (`linProj_fix_affine`, `linProj_range`).
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- Block embedding: identity on the labels in `T`, the matrix `W` on the others. -/
def embC (T : Finset (Fin d)) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if ha : a ∈ T then (if a = b then 1 else 0)
    else if hb : b ∈ T then 0 else W ⟨a, ha⟩ ⟨b, hb⟩

/-- Extension by zero of a function on `U(d)` to all matrices. -/
def extU {X : Type} [Zero X] (f : UG d → X) (A : Matrix (Fin d) (Fin d) ℂ) : X := by
  classical
  exact if h : A ∈ Matrix.unitaryGroup (Fin d) ℂ then f ⟨A, h⟩ else 0

/-- The reproducing kernel `n(n+1)|⟨u, v⟩|² - n`. -/
def kerK (n : ℕ) (u v : Fin d → ℂ) : ℝ :=
  (n : ℝ) * (n + 1) * ‖∑ a, star (u a) * v a‖ ^ 2 - n

/-- The projector `L_{S,i}` onto functions affine in `P_i` with coefficients depending only on
the columns in `S \ {i}`. -/
def linProj (S : Finset (Fin d)) (i : Fin d) (f : UG d → Vis d M) (U : UG d) : Vis d M :=
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  ∫ W : Matrix.unitaryGroup {l // l ∉ S.erase i} ℂ,
    ((kerK (d - (S.erase i).card) (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a i)
        (fun a => ((U : Matrix (Fin d) (Fin d) ℂ) *
          embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ)) a i) : ℝ) : ℂ) •
      extU f ((U : Matrix (Fin d) (Fin d) ℂ) *
        embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ))
    ∂unitaryHaarMeasure (a := {l // l ∉ S.erase i})

/-! ### Block embedding algebra -/

section EmbC

variable (T : Finset (Fin d))

private theorem embC_left {W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ} {a : Fin d} (b : Fin d)
    (ha : a ∈ T) : embC T W a b = if a = b then 1 else 0 := by
  simp [embC, ha]

private theorem embC_right {W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ} (a : Fin d) {b : Fin d}
    (hb : b ∈ T) : embC T W a b = if a = b then 1 else 0 := by
  by_cases ha : a ∈ T
  · simp [embC, ha]
  · have hab : a ≠ b := fun h => ha (h ▸ hb)
    simp [embC, ha, hb, hab]

private theorem embC_out {W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ} {a b : Fin d}
    (ha : a ∉ T) (hb : b ∉ T) : embC T W a b = W ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [embC, ha, hb]

private theorem sum_split (f : Fin d → ℂ) :
    ∑ k, f k = ∑ k : {k // k ∈ T}, f k + ∑ k : {k // k ∉ T}, f k := by
  convert (Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ T) f).symm

private theorem embC_mul (A B : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) :
    embC T (A * B) = embC T A * embC T B := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha : a ∈ T
  · rw [embC_left T b ha]
    simp_rw [embC_left T _ ha (W := A)]
    simp [ite_mul, Finset.sum_ite_eq, embC_left T b ha]
  · by_cases hb : b ∈ T
    · rw [embC_right T a hb]
      simp_rw [embC_right T _ hb (W := B)]
      simp [mul_ite, Finset.sum_ite_eq', embC_right T a hb]
    · rw [embC_out T ha hb, Matrix.mul_apply, sum_split T]
      have h1 : ∑ k : {k // k ∈ T}, embC T A a k * embC T B k b = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [embC_right T a k.2]
        have hak : a ≠ k := fun h => ha (h ▸ k.2)
        simp [hak]
      rw [h1, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      rw [embC_out T ha k.2, embC_out T k.2 hb]

private theorem embC_one :
    embC T (1 : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) = 1 := by
  ext a b
  by_cases ha : a ∈ T
  · rw [embC_left T b ha, Matrix.one_apply]
  · by_cases hb : b ∈ T
    · rw [embC_right T a hb, Matrix.one_apply]
    · rw [embC_out T ha hb, Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.mk.injEq]

private theorem embC_star (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) :
    star (embC T W) = embC T (star W) := by
  ext a b
  rw [Matrix.star_apply]
  by_cases ha : a ∈ T
  · rw [embC_right T b ha, embC_left T b ha]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · by_cases hb : b ∈ T
    · rw [embC_left T a hb, embC_right T a hb]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · rw [embC_out T hb ha, embC_out T ha hb, Matrix.star_apply]

private theorem embC_mem (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', embC_star, ← embC_mul, Matrix.UnitaryGroup.star_mul_self,
    embC_one]

private theorem embC_cont :
    Continuous (fun A : Matrix {l // l ∉ T} {l // l ∉ T} ℂ => embC T A) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  by_cases ha : a ∈ T
  · have e : (fun A : Matrix {l // l ∉ T} {l // l ∉ T} ℂ => embC T A a b) =
        fun _ => if a = b then 1 else 0 := by
      funext A; exact embC_left T b ha
    rw [e]; exact continuous_const
  · by_cases hb : b ∈ T
    · have e : (fun A : Matrix {l // l ∉ T} {l // l ∉ T} ℂ => embC T A a b) =
          fun _ => if a = b then 1 else 0 := by
        funext A; exact embC_right T a hb
      rw [e]; exact continuous_const
    · have e : (fun A : Matrix {l // l ∉ T} {l // l ∉ T} ℂ => embC T A a b) =
          fun A => A ⟨a, ha⟩ ⟨b, hb⟩ := by
        funext A; exact embC_out T ha hb
      rw [e]; exact continuous_id.matrix_elem _ _

end EmbC

/-! ### Haar measure: right and inverse invariance -/

private theorem haar_rinv {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Measure.IsMulRightInvariant (unitaryHaarMeasure (a := ι)) := by
  refine ⟨fun g => ?_⟩
  let K0 : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) := ⊤
  have hmass : (Measure.map (fun U : Matrix.unitaryGroup ι ℂ => U * g)
        (unitaryHaarMeasure (a := ι))) K0 = 1 := by
    rw [Measure.map_apply]
    · change (unitaryHaarMeasure (a := ι)) Set.univ = 1
      exact unitaryHaarMeasure_univ (a := ι)
    · exact (continuous_mul_const g).measurable
    · exact K0.isCompact.measurableSet
  have hhaar := (Measure.haarMeasure_eq_iff K0
    (Measure.map (fun U : Matrix.unitaryGroup ι ℂ => U * g)
      (unitaryHaarMeasure (a := ι)))).2 hmass
  simpa [unitaryHaarMeasure, K0] using hhaar.symm

attribute [local instance] haar_rinv

private theorem haar_iinv {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Measure.IsInvInvariant (unitaryHaarMeasure (a := ι)) := by
  refine ⟨?_⟩
  let K0 : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) := ⊤
  have hmass : (unitaryHaarMeasure (a := ι)).inv K0 = 1 := by
    rw [Measure.inv_def, Measure.map_apply]
    · change (unitaryHaarMeasure (a := ι)) Set.univ = 1
      exact unitaryHaarMeasure_univ (a := ι)
    · exact measurable_inv
    · exact K0.isCompact.measurableSet
  have hhaar := (Measure.haarMeasure_eq_iff K0 (unitaryHaarMeasure (a := ι)).inv).2 hmass
  simpa [unitaryHaarMeasure, K0] using hhaar.symm

attribute [local instance] haar_iinv

private theorem integ_c {X E : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → E} (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem cont_param {X Y E : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : X × Y → E) (hF : Continuous F) :
    Continuous (fun x => ∫ y, F (x, y) ∂μ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) (f := fun x y => F (x, y)) hF
      isCompact_univ

/-! ### Moments of a column of a Haar unitary -/

section Moments

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem cont_ent (a b : ι) :
    Continuous fun W : Matrix.unitaryGroup ι ℂ => (W : Matrix ι ι ℂ) a b :=
  continuous_subtype_val.matrix_elem a b

attribute [local fun_prop] cont_ent

private def diagU (φ : ι → ℂ) (hφ : ∀ c, star (φ c) * φ c = 1) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal φ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have e : (fun i => (star φ) i * φ i) = fun _ => (1 : ℂ) := funext fun i => hφ i
    rw [e, Matrix.diagonal_one]⟩

private theorem inv_diag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i0 : ι)
    (φ : ι → ℂ) (hφ : ∀ c, star (φ c) * φ c = 1) (F : (ι → ℂ) → E) :
    ∫ W, F (fun c => φ c * (W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) =
      ∫ W, F (fun c => (W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) := by
  calc _ = ∫ W, F (fun c => ((diagU φ hφ * W : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) c i0)
        ∂unitaryHaarMeasure (a := ι) := by
          congr 1; funext W; congr 1; funext c
          rw [Matrix.UnitaryGroup.mul_apply]
          exact (Matrix.diagonal_mul φ _ c i0).symm
    _ = _ := integral_mul_left_eq_self
          (fun W : Matrix.unitaryGroup ι ℂ => F (fun c => (W : Matrix ι ι ℂ) c i0)) (diagU φ hφ)

private def permU (σ : Equiv.Perm ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun a b => if σ a = b then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
    · by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h, σ.injective.eq_iff]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem inv_perm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i0 : ι)
    (σ : Equiv.Perm ι) (F : (ι → ℂ) → E) :
    ∫ W, F (fun c => (W : Matrix ι ι ℂ) (σ c) i0) ∂unitaryHaarMeasure (a := ι) =
      ∫ W, F (fun c => (W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) := by
  calc _ = ∫ W, F (fun c => ((permU σ * W : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) c i0)
        ∂unitaryHaarMeasure (a := ι) := by
          congr 1; funext W; congr 1; funext c
          rw [Matrix.UnitaryGroup.mul_apply, Matrix.mul_apply]
          simp [permU]
    _ = _ := integral_mul_left_eq_self
          (fun W : Matrix.unitaryGroup ι ℂ => F (fun c => (W : Matrix ι ι ℂ) c i0)) (permU σ)

private theorem star_I : star Complex.I = -Complex.I := Complex.conj_I

private def rr : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem star_rr : star rr = rr := by
  show (starRingEnd ℂ) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  rw [map_inv₀, Complex.conj_ofReal]

private theorem rr_mul : rr * rr = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  simp only [rr]
  rw [← mul_inv, h]; norm_num

private def hadU (e c : ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨rr • (1 + Complex.I • ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)), by
    have hPs : star ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by
      ext a b
      simp only [permU, Matrix.star_apply, Matrix.of_apply]
      by_cases h : Equiv.swap e c b = a
      · have h' : Equiv.swap e c a = b := by rw [← h, Equiv.swap_apply_self]
        simp [h, h']
      · have h' : Equiv.swap e c a ≠ b := fun h'' => h (by rw [← h'', Equiv.swap_apply_self])
        simp [h, h']
    have hPP : ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
        ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 := by
      have h1 := Matrix.mem_unitaryGroup_iff.mp (permU (Equiv.swap e c)).2
      rwa [hPs] at h1
    set P := ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) with hP
    have hII : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hsq : (1 + Complex.I • P) * (1 + (-Complex.I) • P) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hPP, hII,
        Complex.I_mul_I, one_smul, neg_smul, two_smul, mul_neg, neg_mul, neg_neg]
      abel
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_add, star_one, star_smul, hPs, star_rr,
      star_I, smul_mul_smul_comm, rr_mul, hsq, smul_smul]
    norm_num⟩

private theorem hadU_mul_apply (e c i0 : ι) (W : Matrix.unitaryGroup ι ℂ) :
    ((hadU e c * W : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) e i0 =
      rr * ((W : Matrix ι ι ℂ) e i0 + Complex.I * (W : Matrix ι ι ℂ) c i0) := by
  rw [Matrix.UnitaryGroup.mul_apply]
  show ((rr • (1 + Complex.I • ((permU (Equiv.swap e c) : Matrix.unitaryGroup ι ℂ) :
    Matrix ι ι ℂ))) * (W : Matrix ι ι ℂ)) e i0 = _
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp [permU, smul_eq_mul]

private theorem inv_had {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i0 e c : ι)
    (F : ℂ → E) :
    ∫ W, F (rr * ((W : Matrix ι ι ℂ) e i0 + Complex.I * (W : Matrix ι ι ℂ) c i0))
        ∂unitaryHaarMeasure (a := ι) =
      ∫ W, F ((W : Matrix ι ι ℂ) e i0) ∂unitaryHaarMeasure (a := ι) := by
  calc _ = ∫ W, F (((hadU e c * W : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) e i0)
        ∂unitaryHaarMeasure (a := ι) := by
          congr 1; funext W; rw [hadU_mul_apply]
    _ = _ := integral_mul_left_eq_self
          (fun W : Matrix.unitaryGroup ι ℂ => F ((W : Matrix ι ι ℂ) e i0)) (hadU e c)

private theorem int_zero_phase (i0 : ι) (φ : ι → ℂ) (hφ : ∀ c, star (φ c) * φ c = 1)
    (F : (ι → ℂ) → ℂ) (ω : ℂ) (hω : ω ≠ 1)
    (hF : ∀ v, F (fun c => φ c * v c) = ω * F v) :
    ∫ W, F (fun c => (W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) = 0 := by
  have h := inv_diag i0 φ hφ F
  simp only [hF] at h
  rw [integral_const_mul] at h
  have h2 : (ω - 1) * ∫ W, F (fun c => (W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hω)

private theorem sgn_phase (c : ι) :
    ∀ k, star ((fun k => if k = c then (-1 : ℂ) else 1) k) *
      (fun k => if k = c then (-1 : ℂ) else 1) k = 1 := by
  intro k; simp only; split_ifs <;> simp

private theorem i_phase (c : ι) :
    ∀ k, star ((fun k => if k = c then Complex.I else 1) k) *
      (fun k => if k = c then Complex.I else 1) k = 1 := by
  intro k; simp only; split_ifs
  · rw [star_I, neg_mul, Complex.I_mul_I, neg_neg]
  · simp

private theorem col_norm (i0 : ι) (W : Matrix.unitaryGroup ι ℂ) :
    ∑ c, (W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0) = 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self W) i0) i0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.star_apply, mul_comm]

private theorem mom2_off (i0 c c' : ι) (h : c ≠ c') :
    ∫ W, (W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c' i0) ∂unitaryHaarMeasure (a := ι)
      = 0 :=
  int_zero_phase i0 (fun k => if k = c then -1 else 1) (sgn_phase c)
    (fun v => v c * star (v c')) (-1) (by norm_num)
    (by intro v; simp only [↓reduceIte, if_neg h.symm, one_mul, neg_one_mul, star_neg, star_one]
        ring)

private theorem mom2_eq (i0 c c' : ι) :
    ∫ W, (W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) =
      ∫ W, (W : Matrix ι ι ℂ) c' i0 * star ((W : Matrix ι ι ℂ) c' i0)
        ∂unitaryHaarMeasure (a := ι) := by
  have h := inv_perm i0 (Equiv.swap c c') (fun v => v c * star (v c))
  simp only [Equiv.swap_apply_left] at h
  exact h.symm

private theorem mom2_diag (i0 c : ι) :
    ∫ W, (W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0) ∂unitaryHaarMeasure (a := ι) =
      1 / (Fintype.card ι : ℂ) := by
  have hint : ∀ c', Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
      (W : Matrix ι ι ℂ) c' i0 * star ((W : Matrix ι ι ℂ) c' i0)) (unitaryHaarMeasure (a := ι)) :=
    fun c' => integ_c ((cont_ent c' i0).mul (cont_ent c' i0).star)
  have hsum := integral_finsetSum (μ := unitaryHaarMeasure (a := ι)) Finset.univ
    (fun c' _ => hint c')
  simp only [col_norm] at hsum
  rw [integral_const, probReal_univ, one_smul] at hsum
  rw [Finset.sum_congr rfl (fun c' _ => mom2_eq i0 c' c)] at hsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hn]
  linear_combination -hsum

private theorem mom4_off (i0 c c' : ι) (h : c ≠ c') :
    ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
      ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c' i0)) ∂unitaryHaarMeasure (a := ι)
      = 0 := by
  by_cases hc : c = i0
  · subst hc
    exact int_zero_phase c (fun k => if k = c' then -1 else 1) (sgn_phase c')
      (fun v => (v c * star (v c)) * (v c * star (v c'))) (-1) (by norm_num)
      (by intro v; simp only [↓reduceIte, if_neg h, one_mul, neg_one_mul, star_neg, star_one]; ring)
  · exact int_zero_phase i0 (fun k => if k = c then -1 else 1) (sgn_phase c)
      (fun v => (v i0 * star (v i0)) * (v c * star (v c'))) (-1) (by norm_num)
      (by intro v; simp only [↓reduceIte, if_neg (Ne.symm hc), if_neg h.symm, one_mul,
            neg_one_mul, star_neg, star_one]; ring)

private theorem had_expand (x y : ℂ) :
    (rr * (x + Complex.I * y) * star (rr * (x + Complex.I * y))) *
      (rr * (x + Complex.I * y) * star (rr * (x + Complex.I * y))) =
      (1 / 4) * (((x * star x) * (x * star x) + (y * star y) * (y * star y) +
          4 * ((x * star x) * (y * star y))) +
        (2 * Complex.I * ((x * star x + y * star y) * (y * star x - x * star y)) -
          ((y * star x) * (y * star x) + (x * star y) * (x * star y)))) := by
  have hs : star (rr * (x + Complex.I * y)) = rr * (star x - Complex.I * star y) := by
    rw [star_mul', star_rr, star_add, star_mul', star_I]
    ring
  have h1 : (x + Complex.I * y) * (star x - Complex.I * star y) =
      (x * star x + y * star y) + Complex.I * (y * star x - x * star y) := by
    linear_combination (-(y * star y)) * Complex.I_sq
  have h2 : ∀ P Q : ℂ, (P + Complex.I * Q) * (P + Complex.I * Q) =
      P * P - Q * Q + 2 * Complex.I * (P * Q) := by
    intro P Q; linear_combination Q * Q * Complex.I_sq
  rw [hs]
  calc _ = (rr * rr) * (rr * rr) * (((x + Complex.I * y) * (star x - Complex.I * star y)) *
        ((x + Complex.I * y) * (star x - Complex.I * star y))) := by ring
    _ = _ := by rw [rr_mul, h1, h2]; ring

private theorem mom4_pair (i0 c : ι) (hc : c ≠ i0) :
    ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) ∂unitaryHaarMeasure (a := ι) =
      2 * ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) ∂unitaryHaarMeasure (a := ι) := by
  have hx := cont_ent (ι := ι) i0 i0
  have hy := cont_ent (ι := ι) c i0
  have hsw : ∫ W, ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) ∂unitaryHaarMeasure (a := ι) =
      ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) ∂unitaryHaarMeasure (a := ι) := by
    have h := inv_perm i0 (Equiv.swap i0 c) (fun v => (v i0 * star (v i0)) * (v i0 * star (v i0)))
    simp only [Equiv.swap_apply_left] at h
    exact h
  have zPQ : ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0) +
        (W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) i0 i0) -
          (W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) c i0)) ∂unitaryHaarMeasure (a := ι)
        = 0 :=
    int_zero_phase i0 (fun k => if k = c then -1 else 1) (sgn_phase c)
      (fun v => (v i0 * star (v i0) + v c * star (v c)) * (v c * star (v i0) - v i0 * star (v c)))
      (-1) (by norm_num)
      (by intro v; simp only [↓reduceIte, if_neg (Ne.symm hc), one_mul, neg_one_mul, star_neg,
            star_one]; ring)
  have zG : ∫ W, (((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) i0 i0)) +
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) c i0)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) c i0))) ∂unitaryHaarMeasure (a := ι)
        = 0 :=
    int_zero_phase i0 (fun k => if k = c then Complex.I else 1) (i_phase c)
      (fun v => (v c * star (v i0)) * (v c * star (v i0)) + (v i0 * star (v c)) * (v i0 * star (v c)))
      (-1) (by norm_num)
      (by
        intro v
        simp only [↓reduceIte, if_neg (Ne.symm hc), one_mul, star_one, star_mul', star_I]
        linear_combination ((v c * star (v i0)) * (v c * star (v i0)) +
          (v i0 * star (v c)) * (v i0 * star (v c))) * Complex.I_sq)
  have hh := inv_had i0 i0 c (fun z => (z * star z) * (z * star z))
  simp only [had_expand] at hh
  have cA : Continuous fun W : Matrix.unitaryGroup ι ℂ =>
      (W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0) := hx.mul hx.star
  have cB : Continuous fun W : Matrix.unitaryGroup ι ℂ =>
      (W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0) := hy.mul hy.star
  simp (disch := exact integ_c (by fun_prop)) only [integral_add, integral_sub,
    integral_const_mul] at hh zG
  linear_combination (-2 : ℂ) * hh + (1 / 2 : ℂ) * hsw + Complex.I * zPQ - (1 / 2 : ℂ) * zG

end Moments

/-! ### Kernel moments -/

section Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

attribute [local fun_prop] cont_ent

/-- The kernel `n(n+1)|W_{i0 i0}|² - n` as a function of the resampling unitary. -/
private def kapG (i0 : ι) (W : Matrix.unitaryGroup ι ℂ) : ℝ :=
  (Fintype.card ι : ℝ) * (Fintype.card ι + 1) * ‖(W : Matrix ι ι ℂ) i0 i0‖ ^ 2 - Fintype.card ι

private theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]

private theorem kapG_cast (i0 : ι) (W : Matrix.unitaryGroup ι ℂ) :
    ((kapG i0 W : ℝ) : ℂ) = (Fintype.card ι : ℂ) * (Fintype.card ι + 1) *
      ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) - Fintype.card ι := by
  simp only [kapG, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, ofReal_norm_sq]

private theorem kapG_cont (i0 : ι) : Continuous fun W : Matrix.unitaryGroup ι ℂ => kapG i0 W := by
  unfold kapG
  fun_prop

private theorem kapG_inv (i0 : ι) (W : Matrix.unitaryGroup ι ℂ) : kapG i0 W⁻¹ = kapG i0 W := by
  simp only [kapG, Matrix.UnitaryGroup.inv_val, Matrix.star_apply, norm_star]

private theorem mom4_vals (i0 : ι) :
    ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) ∂unitaryHaarMeasure (a := ι) =
      2 / ((Fintype.card ι : ℂ) * (Fintype.card ι + 1)) ∧
    ∀ c, c ≠ i0 → ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) ∂unitaryHaarMeasure (a := ι) =
      1 / ((Fintype.card ι : ℂ) * (Fintype.card ι + 1)) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hint : ∀ c, Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
      ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0))) (unitaryHaarMeasure (a := ι)) :=
    fun c => integ_c (by fun_prop)
  have h2 : ∫ W, (W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)
      ∂unitaryHaarMeasure (a := ι) =
      ∑ c, ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) ∂unitaryHaarMeasure (a := ι) := by
    rw [← integral_finsetSum _ (fun c _ => hint c)]
    congr 1; funext W; rw [← Finset.mul_sum, col_norm, mul_one]
  rw [mom2_diag, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h2
  have h3 : ∀ c ∈ Finset.univ.erase i0,
      ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c i0)) ∂unitaryHaarMeasure (a := ι) =
      (1 / 2) * ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) ∂unitaryHaarMeasure (a := ι) := by
    intro c hc
    rw [mom4_pair i0 c (Finset.ne_of_mem_erase hc)]; ring
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h2
  have h2' := congrArg (fun t => (Fintype.card ι : ℂ) * t) h2
  simp only [mul_one_div_cancel hn] at h2'
  have hm4 : ∫ W, ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) ∂unitaryHaarMeasure (a := ι) =
      2 / ((Fintype.card ι : ℂ) * (Fintype.card ι + 1)) := by
    rw [eq_div_iff (mul_ne_zero hn hn1)]
    linear_combination (-2 : ℂ) * h2'
  refine ⟨hm4, fun c hc => ?_⟩
  rw [h3 c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩), hm4]
  ring

private theorem kern_mom (i0 c c' : ι) :
    ∫ W, ((kapG i0 W : ℝ) : ℂ) * ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c' i0))
      ∂unitaryHaarMeasure (a := ι) = if c = i0 ∧ c' = i0 then 1 else 0 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have e1 := mul_inv_cancel₀ (mul_ne_zero hn hn1)
  have e2 := mul_inv_cancel₀ hn
  have e : (fun W : Matrix.unitaryGroup ι ℂ => ((kapG i0 W : ℝ) : ℂ) *
      ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c' i0))) =
      fun W : Matrix.unitaryGroup ι ℂ => ((Fintype.card ι : ℂ) * (Fintype.card ι + 1)) *
        (((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) *
          ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c' i0))) -
      (Fintype.card ι : ℂ) * ((W : Matrix ι ι ℂ) c i0 * star ((W : Matrix ι ι ℂ) c' i0)) := by
    funext W; rw [kapG_cast]; ring
  rw [e]
  simp (disch := exact integ_c (by fun_prop)) only [integral_sub, integral_const_mul]
  by_cases h : c = c'
  · subst h
    by_cases hc : c = i0
    · subst hc
      rw [(mom4_vals _).1, mom2_diag, if_pos ⟨rfl, rfl⟩]
      linear_combination 2 * e1 - e2
    · rw [(mom4_vals _).2 _ hc, mom2_diag, if_neg (fun h => hc h.1)]
      linear_combination e1 - e2
  · rw [mom4_off i0 c c' h, mom2_off i0 c c' h, if_neg (fun h' => h (h'.1.trans h'.2.symm))]
    ring

private theorem kern_mass (i0 : ι) :
    ∫ W, ((kapG i0 W : ℝ) : ℂ) ∂unitaryHaarMeasure (a := ι) = 1 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e2 := mul_inv_cancel₀ hn
  have e : (fun W : Matrix.unitaryGroup ι ℂ => ((kapG i0 W : ℝ) : ℂ)) =
      fun W : Matrix.unitaryGroup ι ℂ => ((Fintype.card ι : ℂ) * (Fintype.card ι + 1)) *
        ((W : Matrix ι ι ℂ) i0 i0 * star ((W : Matrix ι ι ℂ) i0 i0)) - (Fintype.card ι : ℂ) := by
    funext W; rw [kapG_cast]
  rw [e, integral_sub (integ_c (by fun_prop)) (integrable_const _), integral_const_mul, mom2_diag,
    integral_const, probReal_univ, one_smul]
  linear_combination ((Fintype.card ι : ℂ) + 1) * e2

end Kernel

/-! ### Block unitaries -/

section Blk

variable (T : Finset (Fin d))

private def blk (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) : UG d :=
  ⟨embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ), embC_mem T W⟩

private theorem blk_mul (W W' : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    blk T (W * W') = blk T W * blk T W' :=
  Subtype.ext (embC_mul T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) W')

private theorem blk_one : blk T (1 : Matrix.unitaryGroup {l // l ∉ T} ℂ) = (1 : UG d) :=
  Subtype.ext (embC_one T)

private theorem blk_inv (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    blk T W⁻¹ = (blk T W)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← blk_mul, inv_mul_cancel, blk_one]

private theorem blk_cont :
    Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ => blk (d := d) T W :=
  ((embC_cont T).comp continuous_subtype_val).subtype_mk _

private theorem col_in (U : Matrix (Fin d) (Fin d) ℂ) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)
    {l : Fin d} (hl : l ∈ T) (a : Fin d) : (U * embC T W) a l = U a l := by
  rw [Matrix.mul_apply]
  simp_rw [embC_right T _ hl (W := W)]
  simp [mul_ite, Finset.sum_ite_eq']

private theorem col_out (U : Matrix (Fin d) (Fin d) ℂ) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)
    (k : {l // l ∉ T}) (a : Fin d) :
    (U * embC T W) a k = ∑ c : {l // l ∉ T}, U a c * W c k := by
  rw [Matrix.mul_apply, sum_split T]
  have h1 : ∑ j : {j // j ∈ T}, U a j * embC T W j k = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [embC_left T (k : Fin d) j.2]
    have hjk : (j : Fin d) ≠ k := fun h => k.2 (h ▸ j.2)
    simp [hjk]
  rw [h1, zero_add]
  apply Finset.sum_congr rfl
  intro c _
  rw [embC_out T c.2 k.2]

private theorem colB_in (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) {l : Fin d}
    (hl : l ∈ T) (a : Fin d) :
    ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a l = (U : Matrix (Fin d) (Fin d) ℂ) a l :=
  col_in T (U : Matrix (Fin d) (Fin d) ℂ) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) hl a

private theorem colB (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (k : {l // l ∉ T})
    (a : Fin d) :
    ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k =
      ∑ c : {l // l ∉ T}, (U : Matrix (Fin d) (Fin d) ℂ) a c *
        (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) c k :=
  col_out T (U : Matrix (Fin d) (Fin d) ℂ) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) k a

private theorem inner_col (U : UG d) (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) (k : {l // l ∉ T}) :
    ∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * embC T W) a k = W k k := by
  have hU : ∀ c : {l // l ∉ T}, ∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
      (U : Matrix (Fin d) (Fin d) ℂ) a c = if (k : Fin d) = c then 1 else 0 := by
    intro c
    have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) k) c
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro a _; rw [Matrix.star_apply]
  calc ∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * embC T W) a k
      = ∑ a, ∑ c : {l // l ∉ T}, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
          ((U : Matrix (Fin d) (Fin d) ℂ) a c * W c k) := by
        apply Finset.sum_congr rfl; intro a _; rw [col_out T _ W k, Finset.mul_sum]
    _ = ∑ c : {l // l ∉ T}, (∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
          (U : Matrix (Fin d) (Fin d) ℂ) a c) * W c k := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ c : {l // l ∉ T}, (if (k : Fin d) = c then 1 else 0) * W c k := by
        apply Finset.sum_congr rfl; intro c _; rw [hU c]
    _ = W k k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro c _ hc
          have : (k : Fin d) ≠ c := fun h => hc (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h

private theorem innerB (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (k : {l // l ∉ T}) :
    ∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
        ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k =
      (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) k k :=
  inner_col T U (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) k

private theorem card_compl : Fintype.card {l // l ∉ T} = d - T.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private theorem exists_blk (U V : UG d)
    (h : ∀ l ∈ T, ∀ a, (U : Matrix (Fin d) (Fin d) ℂ) a l = (V : Matrix (Fin d) (Fin d) ℂ) a l) :
    ∃ W0 : Matrix.unitaryGroup {l // l ∉ T} ℂ, V = U * blk T W0 := by
  obtain ⟨Mx, hMx⟩ : ∃ Mx : Matrix (Fin d) (Fin d) ℂ,
      Mx = star (U : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ) := ⟨_, rfl⟩
  have hUU : (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hMu : star Mx * Mx = 1 := by
    rw [hMx, star_mul, star_star, mul_assoc, ← mul_assoc (U : Matrix (Fin d) (Fin d) ℂ), hUU,
      one_mul]
    exact Matrix.UnitaryGroup.star_mul_self V
  have hcol : ∀ c l, l ∈ T → Mx c l = (1 : Matrix (Fin d) (Fin d) ℂ) c l := by
    intro c l hl
    rw [hMx, Matrix.mul_apply, ← Matrix.UnitaryGroup.star_mul_self U, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro a _; rw [h l hl a]
  have hrow : ∀ l c, l ∈ T → Mx l c = (1 : Matrix (Fin d) (Fin d) ℂ) l c := by
    intro l c hl
    rw [hMx, Matrix.mul_apply, ← Matrix.UnitaryGroup.star_mul_self V, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro a _; rw [Matrix.star_apply, Matrix.star_apply, h l hl a]
  let W0m : Matrix {l // l ∉ T} {l // l ∉ T} ℂ := Mx.submatrix Subtype.val Subtype.val
  have hemb : embC T W0m = Mx := by
    ext a b
    by_cases ha : a ∈ T
    · rw [embC_left T b ha, hrow a b ha, Matrix.one_apply]
    · by_cases hb : b ∈ T
      · rw [embC_right T a hb, hcol a b hb, Matrix.one_apply]
      · exact (embC_out T ha hb).trans rfl
  have hW0 : W0m ∈ Matrix.unitaryGroup {l // l ∉ T} ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : embC T (star W0m * W0m) = embC T 1 := by
      rw [embC_mul, ← embC_star, hemb, embC_one, hMu]
    ext a b
    have h2 := congrFun (congrFun h1 a) b
    rwa [embC_out T a.2 b.2, embC_out T a.2 b.2] at h2
  refine ⟨⟨W0m, hW0⟩, Subtype.ext ?_⟩
  show (V : Matrix (Fin d) (Fin d) ℂ) = (U : Matrix (Fin d) (Fin d) ℂ) * embC T W0m
  rw [hemb, hMx, ← mul_assoc, hUU, one_mul]

end Blk

/-- Entries of a continuous family of unitaries are continuous. -/
private theorem cont_entF {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : X → Matrix.unitaryGroup ι ℂ} (hF : Continuous F) (a b : ι) :
    Continuous fun x => ((F x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) a b :=
  (continuous_subtype_val.comp hF).matrix_elem a b

private theorem extU_eq {X : Type} [Zero X] (f : UG d → X) (T : Finset (Fin d)) (U : UG d)
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    extU f ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) =
      f (U * blk T W) := by
  unfold extU
  exact dif_pos (U * blk T W).2

private theorem kerK_eq (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (U : UG d)
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (k : {l // l ∉ T}) :
    kerK (d - T.card) (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a k)
      (fun a => ((U : Matrix (Fin d) (Fin d) ℂ) *
        embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a k) = kapG k W := by
  simp only [kerK, kapG, inner_col T U (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) k, card_compl]

/-! ### The resampling operator -/

/-- The resampling form of `L_{S,i}`, for the label `k` outside `T`. -/
private def Rk (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (k : {l // l ∉ T})
    (f : UG d → Vis d M) (U : UG d) : Vis d M :=
  ∫ W, ((kapG k W : ℝ) : ℂ) • f (U * blk T W) ∂unitaryHaarMeasure (a := {l // l ∉ T})

private theorem linProj_eq (S : Finset (Fin d)) (i : Fin d) [Nonempty {l // l ∉ S.erase i}]
    (f : UG d → Vis d M) :
    linProj S i f = Rk (S.erase i) ⟨i, Finset.notMem_erase i S⟩ f := by
  funext U
  show ∫ W, _ ∂_ = ∫ W, _ ∂_
  congr 1
  funext W
  rw [kerK_eq (S.erase i) U W ⟨i, Finset.notMem_erase i S⟩, extU_eq]

section Resample

variable (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (k : {l // l ∉ T})

private theorem cont_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : UG d → E)
    (hf : Continuous f) (U : UG d) :
    Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((kapG k W : ℝ) : ℂ) • f (U * blk T W) :=
  (Complex.continuous_ofReal.comp (kapG_cont k)).smul (hf.comp (continuous_const.mul (blk_cont T)))

private theorem contY :
    Continuous fun p : UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ => p.1 * blk T p.2 :=
  continuous_fst.mul ((blk_cont T).comp continuous_snd)

private theorem Rk_cont (f : UG d → Vis d M) (hf : Continuous f) : Continuous (Rk T k f) := by
  have h := cont_param (unitaryHaarMeasure (a := {l // l ∉ T}))
    (fun p : UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((kapG k p.2 : ℝ) : ℂ) • f (p.1 * blk T p.2))
    ((Complex.continuous_ofReal.comp ((kapG_cont k).comp continuous_snd)).smul (hf.comp (contY T)))
  exact h

private theorem Rk_sub (f g : UG d → Vis d M) (hf : Continuous f) (hg : Continuous g)
    (U : UG d) : Rk T k (fun V => f V - g V) U = Rk T k f U - Rk T k g U := by
  simp only [Rk]
  rw [← integral_sub (integ_c (cont_int T k f hf U)) (integ_c (cont_int T k g hg U))]
  congr 1; funext W; rw [smul_sub]

private theorem inner_integral_left {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : X → Vis d M) (hF : Integrable F μ) (v : Vis d M) :
    inner ℂ (∫ x, F x ∂μ) v = ∫ x, inner ℂ (F x) v ∂μ := by
  rw [← inner_conj_symm (𝕜 := ℂ), ← integral_inner (𝕜 := ℂ) hF v, ← integral_conj]
  congr 1; funext x; rw [inner_conj_symm]

private theorem Rk_selfAdj (f g : UG d → Vis d M) (hf : Continuous f) (hg : Continuous g) :
    l2inner (Rk T k f) g = l2inner f (Rk T k g) := by
  have s1 : ∀ U, inner ℂ (Rk T k f U) (g U) = ∫ W, ((kapG k W : ℝ) : ℂ) *
      inner ℂ (f (U * blk T W)) (g U) ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
    intro U
    rw [Rk, inner_integral_left _ (integ_c (cont_int T k f hf U))]
    congr 1; funext W
    rw [inner_smul_left, Complex.conj_ofReal]
  have s6 : ∀ V, inner ℂ (f V) (Rk T k g V) = ∫ W, ((kapG k W : ℝ) : ℂ) *
      inner ℂ (f V) (g (V * blk T W)) ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
    intro V
    rw [Rk, ← integral_inner (𝕜 := ℂ) (integ_c (cont_int T k g hg V))]
    congr 1; funext W
    rw [inner_smul_right]
  have hκ : Continuous fun p : UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((kapG k p.2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((kapG_cont k).comp continuous_snd)
  have hc1 : Continuous (Function.uncurry fun (U : UG d)
      (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) =>
      ((kapG k W : ℝ) : ℂ) * inner ℂ (f (U * blk T W)) (g U)) :=
    hκ.mul ((hf.comp (contY T)).inner (hg.comp continuous_fst))
  have hc2 : Continuous (Function.uncurry fun (V : UG d)
      (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) =>
      ((kapG k W : ℝ) : ℂ) * inner ℂ (f V) (g (V * blk T W))) :=
    hκ.mul ((hf.comp continuous_fst).inner (hg.comp (contY T)))
  have hb : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ∫ U, ((kapG k W : ℝ) : ℂ) * inner ℂ (f (U * blk T W)) (g U) ∂haar d =
        ((kapG k W : ℝ) : ℂ) * ∫ V, inner ℂ (f V) (g (V * (blk T W)⁻¹)) ∂haar d := by
    intro W
    rw [integral_const_mul]
    congr 1
    have := integral_mul_right_eq_self (μ := haar d)
      (fun U => inner ℂ (f (U * blk T W)) (g U)) (blk T W)⁻¹
    simp only [inv_mul_cancel_right] at this
    exact this.symm
  have hd : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ∫ V, ((kapG k W : ℝ) : ℂ) * inner ℂ (f V) (g (V * blk T W)) ∂haar d =
        ((kapG k W : ℝ) : ℂ) * ∫ V, inner ℂ (f V) (g (V * blk T W)) ∂haar d :=
    fun W => integral_const_mul _ _
  have h5 := integral_inv_eq_self (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
    ((kapG k W : ℝ) : ℂ) * ∫ V, inner ℂ (f V) (g (V * blk T W)) ∂haar d)
    (unitaryHaarMeasure (a := {l // l ∉ T}))
  simp only [kapG_inv, blk_inv] at h5
  unfold l2inner
  simp_rw [s1, s6]
  rw [integral_integral_swap (integ_c hc1), integral_integral_swap (integ_c hc2)]
  simp_rw [hb, hd]
  exact h5

private theorem kern_col (U : UG d) (a b : Fin d) :
    ∫ W, ((kapG k W : ℝ) : ℂ) * (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k *
        star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k))
      ∂unitaryHaarMeasure (a := {l // l ∉ T}) =
      (U : Matrix (Fin d) (Fin d) ℂ) a k * star ((U : Matrix (Fin d) (Fin d) ℂ) b k) := by
  have e : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ((kapG k W : ℝ) : ℂ) * (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k *
        star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k)) =
      ∑ c : {l // l ∉ T}, ∑ c' : {l // l ∉ T},
        ((U : Matrix (Fin d) (Fin d) ℂ) a c * star ((U : Matrix (Fin d) (Fin d) ℂ) b c')) *
        (((kapG k W : ℝ) : ℂ) * ((W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) c k *
          star ((W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) c' k))) := by
    intro W
    rw [colB T U W k a, colB T U W k b, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c' _
    rw [star_mul']; ring
  have hint : ∀ c c' : {l // l ∉ T}, Integrable (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((U : Matrix (Fin d) (Fin d) ℂ) a c * star ((U : Matrix (Fin d) (Fin d) ℂ) b c')) *
        (((kapG k W : ℝ) : ℂ) * ((W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) c k *
          star ((W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) c' k))))
      (unitaryHaarMeasure (a := {l // l ∉ T})) :=
    fun c c' => integ_c (continuous_const.mul ((Complex.continuous_ofReal.comp (kapG_cont k)).mul
      ((cont_ent c k).mul (cont_ent c' k).star)))
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun c' _ => hint c c'))]
  rw [Finset.sum_eq_single k]
  · rw [integral_finsetSum _ (fun c' _ => hint k c'), Finset.sum_eq_single k]
    · rw [integral_const_mul, kern_mom, if_pos ⟨rfl, rfl⟩, mul_one]
    · intro c' _ hc'
      rw [integral_const_mul, kern_mom, if_neg (fun h => hc' h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [integral_finsetSum _ (fun c' _ => hint c c')]
    apply Finset.sum_eq_zero; intro c' _
    rw [integral_const_mul, kern_mom, if_neg (fun h => hc h.1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem resample_dep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UG d → E) :
    DependsOn T (fun U => ∫ W, F (U * blk T W) ∂unitaryHaarMeasure (a := {l // l ∉ T})) := by
  intro U V hUV
  obtain ⟨W0, rfl⟩ := exists_blk T U V hUV
  simp only [mul_assoc, ← blk_mul]
  exact (integral_mul_left_eq_self (fun W => F (U * blk T W)) W0).symm

private theorem Rk_affine (z : UG d → Vis d M) (Z : Fin d → Fin d → UG d → Vis d M)
    (hz : Continuous z) (hZ : ∀ a b, Continuous (Z a b))
    (hzd : DependsOn T z) (hZd : ∀ a b, DependsOn T (Z a b)) :
    Rk T k (fun U => z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a k *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) • Z a b U) =
      fun U => z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a k *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) • Z a b U := by
  funext U
  have hag : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, ∀ l ∈ T, ∀ a,
      ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a l =
        (U : Matrix (Fin d) (Fin d) ℂ) a l :=
    fun W l hl a => colB_in T U W hl a
  have e : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ((kapG k W : ℝ) : ℂ) • (z (U * blk T W) + ∑ a, ∑ b,
        (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k *
          star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k)) • Z a b (U * blk T W)) =
      ((kapG k W : ℝ) : ℂ) • z U + ∑ a, ∑ b, (((kapG k W : ℝ) : ℂ) *
        (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k *
          star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k))) • Z a b U := by
    intro W
    rw [hzd (U * blk T W) U (hag W)]
    simp only [hZd _ _ (U * blk T W) U (hag W), smul_add, Finset.smul_sum, smul_smul]
  have hκ : Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ => ((kapG k W : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (kapG_cont k)
  have hY : Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ => U * blk T W :=
    continuous_const.mul (blk_cont T)
  have hcab : ∀ a b, Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((kapG k W : ℝ) : ℂ) * (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k *
          star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k)) :=
    fun a b => hκ.mul ((cont_entF hY a k).mul (cont_entF hY b k).star)
  rw [Rk, integral_congr_ae (ae_of_all _ e),
    integral_add (integ_c (hκ.smul continuous_const))
      (integ_c (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (hcab a b).smul continuous_const)),
    integral_smul_const, kern_mass, one_smul]
  congr 1
  rw [integral_finsetSum _ (fun a _ => integ_c (continuous_finsetSum _ fun b _ =>
    (hcab a b).smul continuous_const))]
  apply Finset.sum_congr rfl; intro a _
  rw [integral_finsetSum _ (fun b _ => integ_c ((hcab a b).smul continuous_const))]
  apply Finset.sum_congr rfl; intro b _
  rw [integral_smul_const, kern_col]

private theorem Rk_range (f : UG d → Vis d M) (hf : Continuous f) :
    ∃ (z : UG d → Vis d M) (Z : Fin d → Fin d → UG d → Vis d M),
      Continuous z ∧ (∀ a b, Continuous (Z a b)) ∧ DependsOn T z ∧
      (∀ a b, DependsOn T (Z a b)) ∧
      Rk T k f = fun U => z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a k *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) • Z a b U := by
  have hYp := contY T
  refine ⟨fun U => -((Fintype.card {l // l ∉ T} : ℂ) •
      ∫ W, f (U * blk T W) ∂unitaryHaarMeasure (a := {l // l ∉ T})),
    fun a b U => ((Fintype.card {l // l ∉ T} : ℂ) * (Fintype.card {l // l ∉ T} + 1)) •
      ∫ W, ((((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k *
        star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k)) • f (U * blk T W))
        ∂unitaryHaarMeasure (a := {l // l ∉ T}), ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.smul (cont_param (unitaryHaarMeasure (a := {l // l ∉ T}))
      (fun p : UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ => f (p.1 * blk T p.2))
      (hf.comp hYp))).neg
  · intro a b
    exact continuous_const.smul (cont_param (unitaryHaarMeasure (a := {l // l ∉ T}))
      (fun p : UG d × Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        ((((p.1 * blk T p.2 : UG d) : Matrix (Fin d) (Fin d) ℂ) b k *
          star (((p.1 * blk T p.2 : UG d) : Matrix (Fin d) (Fin d) ℂ) a k)) •
            f (p.1 * blk T p.2)))
      (((cont_entF hYp b k).mul (cont_entF hYp a k).star).smul (hf.comp hYp)))
  · intro U V hUV
    exact congrArg (fun v => -((Fintype.card {l // l ∉ T} : ℂ) • v))
      (resample_dep T f U V hUV)
  · intro a b U V hUV
    exact congrArg (fun v => ((Fintype.card {l // l ∉ T} : ℂ) *
      (Fintype.card {l // l ∉ T} + 1)) • v)
      (resample_dep T (fun Y : UG d => (((Y : Matrix (Fin d) (Fin d) ℂ) b k *
        star ((Y : Matrix (Fin d) (Fin d) ℂ) a k)) • f Y)) U V hUV)
  · funext U
    have hsq : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
        (∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
            ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k) *
          star (∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
            ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k) =
        ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a k *
            star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) *
          (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k *
            star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k)) := by
      intro W
      calc _ = ∑ a, ∑ b, (star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
              ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k) *
            star (star ((U : Matrix (Fin d) (Fin d) ℂ) b k) *
              ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k) := by
            rw [star_sum, Finset.sum_mul_sum]
        _ = ∑ b, ∑ a, (star ((U : Matrix (Fin d) (Fin d) ℂ) a k) *
              ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k) *
            star (star ((U : Matrix (Fin d) (Fin d) ℂ) b k) *
              ((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k) := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
            rw [star_mul', star_star]; ring
    have hκ : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ, ((kapG k W : ℝ) : ℂ) =
        ((Fintype.card {l // l ∉ T} : ℂ) * (Fintype.card {l // l ∉ T} + 1)) *
          (∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a k *
            star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) *
          (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k *
            star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k))) -
          (Fintype.card {l // l ∉ T} : ℂ) := by
      intro W
      rw [kapG_cast, ← innerB T U W k, hsq W]
    have e : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
        ((kapG k W : ℝ) : ℂ) • f (U * blk T W) =
        -((Fintype.card {l // l ∉ T} : ℂ) • f (U * blk T W)) + ∑ a, ∑ b,
          ((U : Matrix (Fin d) (Fin d) ℂ) a k * star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) •
          (((Fintype.card {l // l ∉ T} : ℂ) * (Fintype.card {l // l ∉ T} + 1)) •
            ((((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k *
              star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k)) •
                f (U * blk T W))) := by
      intro W
      rw [hκ W, sub_smul, Finset.mul_sum, Finset.sum_smul, sub_eq_neg_add]
      congr 1
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro b _
      rw [smul_smul, smul_smul]; congr 1; ring
    have hY : Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ => U * blk T W :=
      continuous_const.mul (blk_cont T)
    have hfY : Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ => f (U * blk T W) :=
      hf.comp hY
    have hab : ∀ a b, Continuous fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
        ((U : Matrix (Fin d) (Fin d) ℂ) a k * star ((U : Matrix (Fin d) (Fin d) ℂ) b k)) •
          (((Fintype.card {l // l ∉ T} : ℂ) * (Fintype.card {l // l ∉ T} + 1)) •
            ((((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b k *
              star (((U * blk T W : UG d) : Matrix (Fin d) (Fin d) ℂ) a k)) •
                f (U * blk T W))) :=
      fun a b => continuous_const.smul (continuous_const.smul
        (((cont_entF hY b k).mul (cont_entF hY a k).star).smul hfY))
    rw [Rk, integral_congr_ae (ae_of_all _ e),
      integral_add (integ_c (continuous_const.smul hfY).neg)
        (integ_c (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hab a b)),
      integral_neg, integral_smul]
    congr 1
    rw [integral_finsetSum _ (fun a _ => integ_c (continuous_finsetSum _ fun b _ => hab a b))]
    apply Finset.sum_congr rfl; intro a _
    rw [integral_finsetSum _ (fun b _ => integ_c (hab a b))]
    apply Finset.sum_congr rfl; intro b _
    rw [integral_smul, integral_smul]

private theorem Rk_idem_pythag (f : UG d → Vis d M) (hf : Continuous f) :
    Rk T k (Rk T k f) = Rk T k f ∧
      l2sq f = l2sq (Rk T k f) + l2sq (fun U => f U - Rk T k f U) := by
  have hidem : Rk T k (Rk T k f) = Rk T k f := by
    obtain ⟨z, Z, hz, hZ, hzd, hZd, hR⟩ := Rk_range T k f hf
    rw [hR]
    exact Rk_affine T k z Z hz hZ hzd hZd
  refine ⟨hidem, ?_⟩
  have hLc : Continuous (Rk T k f) := Rk_cont T k f hf
  have hdc : Continuous (fun U => f U - Rk T k f U) := hf.sub hLc
  have hzero : Rk T k (fun U => f U - Rk T k f U) = fun _ => 0 := by
    funext U
    rw [Rk_sub T k f (Rk T k f) hf hLc U, hidem, sub_self]
  have h0 : l2inner (Rk T k f) (fun U => f U - Rk T k f U) = 0 := by
    rw [Rk_selfAdj T k f _ hf hdc, hzero]
    simp [l2inner]
  have e : ∀ U, ‖f U‖ ^ 2 = ‖Rk T k f U‖ ^ 2 +
      2 * RCLike.re (inner ℂ (Rk T k f U) (f U - Rk T k f U)) + ‖f U - Rk T k f U‖ ^ 2 := by
    intro U
    have h1 : f U = Rk T k f U + (f U - Rk T k f U) := by abel
    conv_lhs => rw [h1]
    exact norm_add_sq (𝕜 := ℂ) _ _
  unfold l2sq
  simp_rw [e]
  have hA : Continuous fun U => ‖Rk T k f U‖ ^ 2 := hLc.norm.pow 2
  have hB : Continuous fun U => 2 * RCLike.re (inner ℂ (Rk T k f U) (f U - Rk T k f U)) :=
    continuous_const.mul (RCLike.continuous_re.comp (hLc.inner hdc))
  have hC : Continuous fun U => ‖f U - Rk T k f U‖ ^ 2 := hdc.norm.pow 2
  have hAB : Continuous fun U => ‖Rk T k f U‖ ^ 2 +
      2 * RCLike.re (inner ℂ (Rk T k f U) (f U - Rk T k f U)) := hA.add hB
  rw [integral_add (integ_c hAB) (integ_c hC), integral_add (integ_c hA) (integ_c hB),
    integral_const_mul, integral_re (integ_c (hLc.inner hdc))]
  unfold l2inner at h0
  rw [h0]
  simp

private theorem Rk_mact {M' : Type} [Fintype M'] [DecidableEq M']
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (f : UG d → Vis d M) (hf : Continuous f) :
    Rk T k (fun U => mact V (f U)) = fun U => mact V (Rk T k f U) := by
  funext U
  have h := ContinuousLinearMap.integral_comp_comm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V))
    (integ_c (μ := unitaryHaarMeasure (a := {l // l ∉ T})) (cont_int T k f hf U))
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  have hm : ∀ v : Vis d M, mact V v = Matrix.toEuclideanLin V v :=
    fun v => (Matrix.toEuclideanLin_apply V v).symm
  simp only [Rk, hm]
  rw [← h]
  congr 1; funext W; rw [map_smul]

end Resample

/-! ### Column projectors -/

private theorem mact_eq_lin {m n : Type} [Fintype n] [DecidableEq n] (A : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : mact A v = Matrix.toEuclideanLin A v :=
  (Matrix.toEuclideanLin_apply A v).symm

private theorem mact_cont {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : Continuous fun v : EuclideanSpace ℂ n => mact A v := by
  simp only [mact_eq_lin]
  exact LinearMap.continuous_of_finiteDimensional _

private theorem bp_apply (U : Matrix (Fin d) (Fin d) ℂ) (j p q : Fin d) :
    ICO.SwitchObservable.basisProjection U j p q = U p j * star (U q j) := by
  simp [ICO.SwitchObservable.basisProjection, Matrix.mul_apply, Matrix.single,
    Matrix.conjTranspose_apply, ite_and]

private theorem colProj_expand (U : UG d) (j : Fin d) :
    colProj (M := M) U j = ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a j *
      star ((U : Matrix (Fin d) (Fin d) ℂ) b j)) •
      Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : Matrix M M ℂ) := by
  ext x y
  simp only [colProj, Matrix.kronecker, Matrix.kroneckerMap_apply, bp_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single x.1, Finset.sum_eq_single y.1]
  · simp
  · intro b _ hb; simp [hb, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha, Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pj_expand (U : UG d) (j : Fin d) (v : Vis d M) :
    pj U j v = ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a j *
      star ((U : Matrix (Fin d) (Fin d) ℂ) b j)) •
      mact (Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : Matrix M M ℂ)) v := by
  simp only [pj, mact_eq_lin, colProj_expand, map_sum, map_smul, LinearMap.coeFn_sum,
    Finset.sum_apply, LinearMap.smul_apply]

private theorem pj_cont {X : Type} [TopologicalSpace X] {F : X → UG d} {g : X → Vis d M}
    (hF : Continuous F) (hg : Continuous g) (j : Fin d) :
    Continuous fun x => pj (F x) j (g x) := by
  simp only [pj_expand]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    ((cont_entF hF a j).mul (cont_entF hF b j).star).smul ((mact_cont _).comp hg)

private theorem pj_col (U V : UG d) (j : Fin d)
    (h : ∀ a, (U : Matrix (Fin d) (Fin d) ℂ) a j = (V : Matrix (Fin d) (Fin d) ℂ) a j)
    (v : Vis d M) : pj U j v = pj V j v := by
  simp only [pj_expand, h]

private theorem pj_affine (U : UG d) (j i : Fin d) (z : Vis d M)
    (Z : Fin d → Fin d → Vis d M) :
    pj U j (z + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • Z a b) =
      pj U j z + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • pj U j (Z a b) := by
  simp only [pj, mact_eq_lin, map_add, map_sum, map_smul]

/-! ### The expansion of `Γ_S` in the column `i` -/

private def Zg (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) (U : UG d) :
    Vis d M :=
  WithLp.toLp 2 (fun c => (d : ℂ) ^ S.card * ∑ z : Hid d,
    (if z.1 i = a ∧ z.2 i = b then w (z, c) *
      ∏ l ∈ S.erase i, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l)) else 0))

private theorem gam_expand (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (hi : i ∈ S)
    (U : UG d) :
    gam S w U = ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
      star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • Zg S i w a b U := by
  simp only [gam, Zg, ← WithLp.toLp_smul, ← WithLp.toLp_sum]
  congr 1
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∀ z : Hid d, w (z, c) * ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
      star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l)) =
      ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) *
        (if z.1 i = a ∧ z.2 i = b then w (z, c) *
          ∏ l ∈ S.erase i, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
            star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l)) else 0) := by
    intro z
    rw [Finset.sum_eq_single (z.1 i), Finset.sum_eq_single (z.2 i), if_pos ⟨rfl, rfl⟩,
      ← Finset.mul_prod_erase S (fun l => (U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l)) hi]
    · ring
    · intro b _ hb; rw [if_neg (fun h => hb h.2.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      rw [if_neg (fun h => ha h.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun z _ => key z)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro z _
  ring

private theorem Zg_cont (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) :
    Continuous (Zg S i w a b) := by
  have hU : ∀ a b : Fin d, Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) a b :=
    fun a b => continuous_subtype_val.matrix_elem a b
  unfold Zg
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  refine continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)
  exact continuous_if_const _ (fun _ => continuous_const.mul
    (continuous_finsetProd _ fun l _ => (hU _ _).mul (hU _ _).star)) (fun _ => continuous_const)

private theorem Zg_dep (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) :
    DependsOn (S.erase i) (Zg S i w a b) := by
  intro U V hUV
  unfold Zg
  congr 1; funext c; congr 1
  apply Finset.sum_congr rfl; intro z _
  congr 1
  congr 1
  apply Finset.prod_congr rfl; intro l hl
  rw [hUV l hl (z.1 l), hUV l hl (z.2 l)]

/-- The block embedding of a unitary is unitary. -/
theorem mul_embC_mem (T : Finset (Fin d)) (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) ∈
      Matrix.unitaryGroup (Fin d) ℂ := by
  exact Submonoid.mul_mem _ U.2 (embC_mem T W)

theorem linProj_continuous (S : Finset (Fin d)) (i : Fin d) (f : UG d → Vis d M)
    (hf : Continuous f) : Continuous (linProj S i f) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  rw [linProj_eq]
  exact Rk_cont _ _ f hf

/-- `L_{S,i}` is self-adjoint on continuous functions. -/
theorem linProj_selfAdjoint (S : Finset (Fin d)) (i : Fin d) (f g : UG d → Vis d M)
    (hf : Continuous f) (hg : Continuous g) :
    l2inner (linProj S i f) g = l2inner f (linProj S i g) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  rw [linProj_eq, linProj_eq]
  exact Rk_selfAdj _ _ f g hf hg

/-- `L_{S,i}` fixes the functions affine in `P_i` with coefficients depending on `S \ {i}`. -/
theorem linProj_fix_affine (S : Finset (Fin d)) (i : Fin d) (z : UG d → Vis d M)
    (Z : Fin d → Fin d → UG d → Vis d M) (hz : Continuous z) (hZ : ∀ a b, Continuous (Z a b))
    (hzd : DependsOn (S.erase i) z) (hZd : ∀ a b, DependsOn (S.erase i) (Z a b)) :
    linProj S i (fun U => z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • Z a b U) =
      fun U => z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • Z a b U := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  rw [linProj_eq]
  exact Rk_affine (S.erase i) ⟨i, Finset.notMem_erase i S⟩ z Z hz hZ hzd hZd

/-- The range of `L_{S,i}` consists of such affine functions. -/
theorem linProj_range (S : Finset (Fin d)) (i : Fin d) (f : UG d → Vis d M) (hf : Continuous f) :
    ∃ (z : UG d → Vis d M) (Z : Fin d → Fin d → UG d → Vis d M),
      Continuous z ∧ (∀ a b, Continuous (Z a b)) ∧ DependsOn (S.erase i) z ∧
      (∀ a b, DependsOn (S.erase i) (Z a b)) ∧
      linProj S i f = fun U => z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • Z a b U := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  rw [linProj_eq]
  exact Rk_range (S.erase i) ⟨i, Finset.notMem_erase i S⟩ f hf

/-- `L_{S,i}` is idempotent; with self-adjointness it is the orthogonal projection, so
`‖f‖² = ‖L f‖² + ‖f - L f‖²`. -/
theorem linProj_idem_pythag (S : Finset (Fin d)) (i : Fin d) (f : UG d → Vis d M)
    (hf : Continuous f) :
    linProj S i (linProj S i f) = linProj S i f ∧
      l2sq f = l2sq (linProj S i f) + l2sq (fun U => f U - linProj S i f U) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  rw [linProj_eq S i f, linProj_eq S i]
  exact Rk_idem_pythag _ _ f hf

/-- Circuit operations act only on the coefficients. -/
theorem linProj_mact {M' : Type} [Fintype M'] [DecidableEq M'] (S : Finset (Fin d)) (i : Fin d)
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (f : UG d → Vis d M) (hf : Continuous f) :
    linProj S i (fun U => mact V (f U)) = fun U => mact V (linProj S i f U) := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  rw [linProj_eq, linProj_eq]
  exact Rk_mact _ _ V f hf

/-- Range facts used in the accumulation: `Γ_S w` is linear in `P_i`; multiplication by `P_j`,
`j ≠ i`, maps the range of `L_{S,i}` into that of `L_{S ∪ {j}, i}`; and a new label starts with
zero residual. -/
theorem linProj_range_facts (S : Finset (Fin d)) (i : Fin d) :
    (i ∈ S → ∀ w : Ten d M, w ∈ suppSub (M := M) S → linProj S i (gam S w) = gam S w) ∧
    (∀ j : Fin d, j ≠ i → ∀ f : UG d → Vis d M, Continuous f →
      linProj (insert j S) i (fun U => pj U j (linProj S i f U)) =
        fun U => pj U j (linProj S i f U)) ∧
    (i ∉ S → ∀ f : UG d → Vis d M, Continuous f → DependsOn S f →
      linProj (insert i S) i (fun U => pj U i (f U)) = fun U => pj U i (f U)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi w _
    have hgam : gam S w = fun U : UG d => (fun _ => (0 : Vis d M)) U + ∑ a, ∑ b,
        ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) •
          Zg S i w a b U := by
      funext U; rw [zero_add]; exact gam_expand S i w hi U
    rw [hgam]
    exact linProj_fix_affine S i (fun _ => 0) (Zg S i w) continuous_const (Zg_cont S i w)
      (fun _ _ _ => rfl) (Zg_dep S i w)
  · intro j hji f hf
    obtain ⟨z, Z, hz, hZ, hzd, hZd, hR⟩ := linProj_range S i f hf
    have hT : (insert j S).erase i = insert j (S.erase i) := Finset.erase_insert_of_ne hji
    have hlin : ∀ U, pj U j (linProj S i f U) = pj U j (z U) + ∑ a, ∑ b,
        ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) •
          pj U j (Z a b U) := by
      intro U; rw [hR]; exact pj_affine U j i (z U) (fun a b => Z a b U)
    simp_rw [hlin]
    refine linProj_fix_affine (insert j S) i (fun U => pj U j (z U))
      (fun a b U => pj U j (Z a b U)) (pj_cont continuous_id hz j)
      (fun a b => pj_cont continuous_id (hZ a b) j) ?_ ?_
    · rw [hT]; intro U V hUV
      have h1 : z U = z V := hzd U V (fun l hl a => hUV l (Finset.mem_insert_of_mem hl) a)
      show pj U j (z U) = pj V j (z V)
      rw [h1]; exact pj_col U V j (hUV j (Finset.mem_insert_self j _)) _
    · intro a b
      rw [hT]; intro U V hUV
      have h1 : Z a b U = Z a b V :=
        hZd a b U V (fun l hl a => hUV l (Finset.mem_insert_of_mem hl) a)
      show pj U j (Z a b U) = pj V j (Z a b V)
      rw [h1]; exact pj_col U V j (hUV j (Finset.mem_insert_self j _)) _
  · intro hi f hf hfd
    have hT : (insert i S).erase i = S := Finset.erase_insert hi
    have hexp : (fun U => pj U i (f U)) = fun U : UG d => (fun _ => (0 : Vis d M)) U + ∑ a, ∑ b,
        ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) •
          (fun a b U => mact (Matrix.kronecker (Matrix.single a b (1 : ℂ))
            (1 : Matrix M M ℂ)) (f U)) a b U := by
      funext U; rw [zero_add]; exact pj_expand U i (f U)
    rw [hexp]
    refine linProj_fix_affine (insert i S) i (fun _ => 0)
      (fun a b U => mact (Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : Matrix M M ℂ)) (f U))
      continuous_const (fun a b => (mact_cont _).comp hf) (fun _ _ _ => rfl) ?_
    intro a b
    rw [hT]; intro U V hUV
    show mact _ (f U) = mact _ (f V)
    rw [hfd U V hUV]

end

end Indefinite.HM
