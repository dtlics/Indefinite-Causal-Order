import Indefinite.HMSplit
import Indefinite.HMChance

/-!
# Lemma 7 blueprint: one recorded measurement (Lemma 12 of the paper)

The decomposition (eq. `noise-step`) with `e_j = P_j Γ_S w₀` for old labels and `e_j = 0` for
new labels.  The remainder collects (paper, end of `sec:errproof`):
replacing `Γ_S W v` by `Γ_S A v` (`gam_bigW_sub_bigA`), the exact returns `Γ_S A_j v_j`
(`pj_gam_ins`), the exact new outcomes `P_j Γ_S w₀ = d^{-1/2} Γ_{S ∪ {j}} A_j T_j w₀`
(`pj_gam_new`), replacing each `A_j` by `V_j` after encoding (`gam_blkV_sub_ins`) and the
normalization change `d^{-1/2}` versus `(d - k)^{-1/2}`.

`one_recorded_measurement` is the statement of Lemma 12 (`lem:noise-step`).
-/

open Matrix QIT MeasureTheory

/-! ### Auxiliary lemmas: linearity, continuity, `L²` bookkeeping, the two exact decompositions
of the remainder (old and new labels) and the normalization constant. -/

namespace Indefinite.HMOneStepAux

open Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-! #### Linearity of `mact`, `pj` and `gam` -/

theorem mact_add {m n : Type} [Fintype n] (A : Matrix m n ℂ) (x y : EuclideanSpace ℂ n) :
    mact A (x + y) = mact A x + mact A y := by
  ext i
  simp [mact, Matrix.mulVec_add]

theorem mact_smul {m n : Type} [Fintype n] (A : Matrix m n ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ n) : mact A (c • x) = c • mact A x := by
  ext i
  simp [mact, Matrix.mulVec_smul]

/-- `mact A` as a linear map. -/
def mactL {m n : Type} [Fintype n] (A : Matrix m n ℂ) :
    EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m where
  toFun := mact A
  map_add' := mact_add A
  map_smul' := mact_smul A

theorem mact_sum {m n ι : Type} [Fintype n] (A : Matrix m n ℂ) (s : Finset ι)
    (f : ι → EuclideanSpace ℂ n) : mact A (∑ i ∈ s, f i) = ∑ i ∈ s, mact A (f i) :=
  map_sum (mactL A) f s

theorem mact_mul {l m n : Type} [Fintype m] [Fintype n] (A : Matrix l m ℂ) (B : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) : mact (A * B) x = mact A (mact B x) := by
  simp [mact, Matrix.mulVec_mulVec]

omit [NeZero d] in
theorem pj_add (U : UG d) (j : Fin d) (x y : Vis d M) :
    pj U j (x + y) = pj U j x + pj U j y :=
  mact_add _ x y

omit [NeZero d] in
theorem pj_sum {ι : Type} (U : UG d) (j : Fin d) (s : Finset ι) (f : ι → Vis d M) :
    pj U j (∑ i ∈ s, f i) = ∑ i ∈ s, pj U j (f i) :=
  mact_sum _ s f

theorem gam_zero (S : Finset (Fin d)) (U : UG d) : gam S (0 : Ten d M) U = 0 := by
  simpa using gam_add_smul S (1 : ℂ) (0 : Ten d M) 0 U

/-- `w ↦ (Γ_S w)(U)` as a linear map. -/
def gamL (S : Finset (Fin d)) (U : UG d) : Ten d M →ₗ[ℂ] Vis d M where
  toFun w := gam S w U
  map_add' x y := by simpa using gam_add_smul S (1 : ℂ) x y U
  map_smul' c x := by simpa [gam_zero] using gam_add_smul S c x 0 U

theorem gam_add (S : Finset (Fin d)) (x y : Ten d M) (U : UG d) :
    gam S (x + y) U = gam S x U + gam S y U :=
  map_add (gamL S U) x y

theorem gam_sub (S : Finset (Fin d)) (x y : Ten d M) (U : UG d) :
    gam S (x - y) U = gam S x U - gam S y U :=
  map_sub (gamL S U) x y

theorem gam_smul (S : Finset (Fin d)) (c : ℂ) (x : Ten d M) (U : UG d) :
    gam S (c • x) U = c • gam S x U :=
  map_smul (gamL S U) c x

theorem gam_sum {ι : Type} (S : Finset (Fin d)) (s : Finset ι) (f : ι → Ten d M) (U : UG d) :
    gam S (∑ i ∈ s, f i) U = ∑ i ∈ s, gam S (f i) U :=
  map_sum (gamL S U) f s

/-! #### Continuity and integrability -/

omit [NeZero d] [Fintype M] in
theorem colProj_continuous (j : Fin d) :
    Continuous (fun U : UG d => colProj (M := M) U j) := by
  have h1 : Continuous (fun U : UG d =>
      ICO.SwitchObservable.basisProjection (U : Matrix (Fin d) (Fin d) ℂ) j) := by
    unfold ICO.SwitchObservable.basisProjection
    exact (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose
  refine continuous_matrix fun a b => ?_
  simp only [colProj, Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact (h1.matrix_elem a.1 b.1).mul continuous_const

omit [NeZero d] in
theorem pj_continuous (j : Fin d) {g : UG d → Vis d M} (hg : Continuous g) :
    Continuous (fun U => pj U j (g U)) := by
  unfold pj mact
  exact (PiLp.continuous_toLp 2 _).comp
    ((colProj_continuous (M := M) j).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hg))

theorem integrable_of_cont {f : UG d → ℝ} (hf : Continuous f) : Integrable f (haar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! #### `L²` facts -/

theorem l2sq_nonneg {E : Type} [NormedAddCommGroup E] (f : UG d → E) : 0 ≤ l2sq f :=
  integral_nonneg fun _ => sq_nonneg _

theorem l2sq_le_of_l2_le {E : Type} [NormedAddCommGroup E] {f : UG d → E} {B : ℝ}
    (h : l2 f ≤ B) : l2sq f ≤ B ^ 2 := by
  have h0 := l2sq_nonneg f
  have h1 : l2 f ^ 2 = l2sq f := Real.sq_sqrt h0
  have h2 : 0 ≤ l2 f := Real.sqrt_nonneg _
  nlinarith

omit [DecidableEq M] in
theorem l2sq_smul (c : ℂ) (f : UG d → Vis d M) :
    l2sq (fun U => c • f U) = ‖c‖ ^ 2 * l2sq f := by
  simp only [l2sq]
  rw [← integral_const_mul]
  congr 1
  funext U
  rw [norm_smul, mul_pow]

omit [DecidableEq M] in
theorem l2sq_neg (f : UG d → Vis d M) : l2sq (fun U => -f U) = l2sq f := by
  simp only [l2sq, norm_neg]

theorem sum_l2sq_pj {g : UG d → Vis d M} (hg : Continuous g) :
    ∑ j : Fin d, l2sq (fun U => pj U j (g U)) = l2sq g := by
  simp only [l2sq]
  rw [← integral_finsetSum]
  · congr 1
    funext U
    exact sum_norm_pj_sq U (g U)
  · intro j _
    exact integrable_of_cont ((pj_continuous j hg).norm.pow 2)

omit [DecidableEq M] in
theorem l2sq_add_le {f g : UG d → Vis d M} (hf : Continuous f) (hg : Continuous g) :
    l2sq (fun U => f U + g U) ≤ 2 * (l2sq f + l2sq g) := by
  have hif := integrable_of_cont (hf.norm.pow 2)
  have hig := integrable_of_cont (hg.norm.pow 2)
  have hifg : Integrable (fun U => ‖f U‖ ^ 2 + ‖g U‖ ^ 2) (haar d) := hif.add hig
  simp only [l2sq]
  calc ∫ U, ‖f U + g U‖ ^ 2 ∂haar d ≤ ∫ U, 2 * (‖f U‖ ^ 2 + ‖g U‖ ^ 2) ∂haar d := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun U => sq_nonneg _)
          (hifg.const_mul 2) (Filter.Eventually.of_forall fun U => ?_)
        have h1 : ‖f U + g U‖ ≤ ‖f U‖ + ‖g U‖ := norm_add_le _ _
        have h3 : ‖f U + g U‖ ^ 2 ≤ (‖f U‖ + ‖g U‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        show ‖f U + g U‖ ^ 2 ≤ 2 * (‖f U‖ ^ 2 + ‖g U‖ ^ 2)
        nlinarith [sq_nonneg (‖f U‖ - ‖g U‖)]
    _ = 2 * (∫ U, ‖f U‖ ^ 2 ∂haar d + ∫ U, ‖g U‖ ^ 2 ∂haar d) := by
        rw [integral_const_mul, integral_add hif hig]

omit [DecidableEq M] in
theorem l2sq_add3_le {f g h : UG d → Vis d M} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) :
    l2sq (fun U => f U + g U + h U) ≤ 3 * (l2sq f + l2sq g + l2sq h) := by
  have hif := integrable_of_cont (hf.norm.pow 2)
  have hig := integrable_of_cont (hg.norm.pow 2)
  have hih := integrable_of_cont (hh.norm.pow 2)
  have hifg : Integrable (fun U => ‖f U‖ ^ 2 + ‖g U‖ ^ 2) (haar d) := hif.add hig
  have hifgh : Integrable (fun U => ‖f U‖ ^ 2 + ‖g U‖ ^ 2 + ‖h U‖ ^ 2) (haar d) :=
    hifg.add hih
  simp only [l2sq]
  calc ∫ U, ‖f U + g U + h U‖ ^ 2 ∂haar d
      ≤ ∫ U, 3 * (‖f U‖ ^ 2 + ‖g U‖ ^ 2 + ‖h U‖ ^ 2) ∂haar d := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun U => sq_nonneg _)
          (hifgh.const_mul 3) (Filter.Eventually.of_forall fun U => ?_)
        have h1 : ‖f U + g U + h U‖ ≤ ‖f U‖ + ‖g U‖ + ‖h U‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have h3 : ‖f U + g U + h U‖ ^ 2 ≤ (‖f U‖ + ‖g U‖ + ‖h U‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        show ‖f U + g U + h U‖ ^ 2 ≤ 3 * (‖f U‖ ^ 2 + ‖g U‖ ^ 2 + ‖h U‖ ^ 2)
        nlinarith [sq_nonneg (‖f U‖ - ‖g U‖), sq_nonneg (‖g U‖ - ‖h U‖),
          sq_nonneg (‖f U‖ - ‖h U‖)]
    _ = 3 * (∫ U, ‖f U‖ ^ 2 ∂haar d + ∫ U, ‖g U‖ ^ 2 ∂haar d + ∫ U, ‖h U‖ ^ 2 ∂haar d) := by
        rw [integral_const_mul, integral_add hifg hih, integral_add hif hig]

/-! #### The direct sum of return domains -/

omit [NeZero d] in
theorem slice_apply (u : BigT d M) (j : Fin d) (z : Idx d M) : slice u j z = u (j, z) := by
  simp [slice, mact, PiLp.toLp_apply, sliceMat, Matrix.mulVec, dotProduct]

theorem slice_mem (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (j : Fin d) : slice u j ∈ (if j ∈ S then retDom (M := M) S j else ⊥) := by
  have h := (Submodule.mem_iInf _).mp hu j
  exact Submodule.mem_comap.mp h

theorem slice_mem_retDom (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (j : Fin d) (hj : j ∈ S) : slice u j ∈ retDom (M := M) S j := by
  have h := slice_mem S u hu j
  rwa [if_pos hj] at h

omit [NeZero d] in
theorem norm_sq_slice (u : BigT d M) : ∑ j : Fin d, ‖slice u j‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq u, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [slice_apply]

theorem mact_projMat_of_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (hv : v ∈ K) :
    mact (projMat K) v = v := by
  have h : mact (projMat K) v = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (projMat K) v := rfl
  rw [h, projMat, StarAlgEquiv.apply_symm_apply]
  exact Submodule.starProjection_eq_self_iff.mpr hv

/-- On the direct sum of return domains, `A v = Σ_{i ∈ S} A_i v_i`. -/
theorem mact_bigA (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S) :
    mact (bigA S) u = ∑ i ∈ S, mact (insMat i) (slice u i) := by
  have h1 : mact (bigA S) u =
      ∑ i ∈ S, mact (insMat (M := M) i * projMat (retDom (M := M) S i)) (slice u i) := by
    ext z
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [mact, PiLp.toLp_apply, Matrix.mulVec, dotProduct, slice_apply]
    rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [bigA, if_pos hi]
    · intro i _ hi
      simp only [bigA, if_neg hi, zero_mul, Finset.sum_const_zero]
  rw [h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mact_mul, mact_projMat_of_mem _ _ (slice_mem_retDom S u hu i hi)]

/-- The exact returns (`noise-return`) summed over the direct sum. -/
theorem pj_gam_bigA (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (j : Fin d) (U : UG d) :
    pj U j (gam S (mact (bigA S) u) U) =
      if j ∈ S then gam S (mact (insMat j) (slice u j)) U else 0 := by
  rw [mact_bigA S u hu, gam_sum, pj_sum,
    Finset.sum_congr rfl (fun i hi => pj_gam_ins S i j hi (slice u i) U)]
  exact Finset.sum_ite_eq S j (fun i => gam S (mact (insMat i) (slice u i)) U)

omit [DecidableEq M] in
theorem mem_suppSub_of_QTL (S : Finset (Fin d)) (w : Ten d M) (h : IsQTL S w) :
    w ∈ suppSub (M := M) S :=
  (Submodule.mem_inf.mp h.1).1

theorem small_facts {d k : ℕ} (h : Small d k) :
    400 * k ^ 2 ≤ d ∧ 400 * (k + 1) ^ 2 ≤ d ∧ 16 * (k + 1) ^ 2 ≤ d ∧ 16 * k ^ 2 ≤ d := by
  have h' : 10000 * (k + 1) ^ 2 ≤ d := h
  have hk : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (Nat.mul_le_mul (by norm_num) hk) h'
  · exact le_trans (Nat.mul_le_mul (by norm_num) le_rfl) h'
  · exact le_trans (Nat.mul_le_mul (by norm_num) le_rfl) h'
  · exact le_trans (Nat.mul_le_mul (by norm_num) hk) h'

omit [NeZero d] in
theorem sq_div_sqrt_mul (a x : ℝ) : (a / Real.sqrt d * x) ^ 2 = a ^ 2 * (x ^ 2 / d) := by
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

/-! #### The exact decompositions of the remainder -/

/-- Old label: `R_j = P_j Γ_S (W - A) v - Γ_S (V_j - A_j) v_j`. -/
theorem errR_old_eq (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (j : Fin d) (hj : j ∈ S) (U : UG d) :
    errR S w j U =
      pj U j (gam S (mact (bigW S) (retPart S w) - mact (bigA S) (retPart S w)) U) +
        -(gam S (mact (blkV S j) (slice (retPart S w) j) -
          mact (insMat j) (slice (retPart S w) j)) U) := by
  have hv : retPart S w ∈ bigDom (M := M) S := ((bigW_props S hS).2 w).1
  have hw_eq : mact (bigW S) (retPart S w) + restPart S w = w := by
    unfold restPart
    abel
  have hgw : gam S w U = gam S (mact (bigW S) (retPart S w)) U + gam S (restPart S w) U := by
    rw [← gam_add, hw_eq]
  have hgW : gam S (mact (bigW S) (retPart S w)) U =
      gam S (mact (bigW S) (retPart S w) - mact (bigA S) (retPart S w)) U +
        gam S (mact (bigA S) (retPart S w)) U := by
    rw [← gam_add, sub_add_cancel]
  have hA := pj_gam_bigA S (retPart S w) hv j U
  rw [if_pos hj] at hA
  have hins : insert j S = S := Finset.insert_eq_of_mem hj
  simp only [errR, errE, Indefinite.HM.split, if_pos hj, hins]
  rw [hgw, pj_add, hgW, pj_add, hA,
    gam_sub S (mact (blkV S j) (slice (retPart S w) j)) (mact (insMat j) (slice (retPart S w) j)) U]
  abel

/-- New label: `R_j = P_j Γ_S (W - A) v - d^{-1/2} Γ (V_j - A_j) T_j w₀
+ (d^{-1/2} - (d-k)^{-1/2}) Γ V_j T_j w₀`. -/
theorem errR_new_eq (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) (j : Fin d) (hj : j ∉ S) (U : UG d) :
    errR S w j U =
      pj U j (gam S (mact (bigW S) (retPart S w) - mact (bigA S) (retPart S w)) U) +
        -((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • gam (insert j S)
          (mact (blkV (insert j S) j) (mact (moveQMat j) (restPart S w)) -
            mact (insMat j) (mact (moveQMat j) (restPart S w))) U) +
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) -
            (((Real.sqrt ((d - S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
          gam (insert j S) (mact (blkV (insert j S) j) (mact (moveQMat j) (restPart S w))) U := by
  have hv : retPart S w ∈ bigDom (M := M) S := ((bigW_props S hS).2 w).1
  have hsupp := mem_suppSub_of_QTL S _ (restPart_QTL S hS w hw)
  have hw_eq : mact (bigW S) (retPart S w) + restPart S w = w := by
    unfold restPart
    abel
  have hgw : gam S w U = gam S (mact (bigW S) (retPart S w)) U + gam S (restPart S w) U := by
    rw [← gam_add, hw_eq]
  have hgW : gam S (mact (bigW S) (retPart S w)) U =
      gam S (mact (bigW S) (retPart S w) - mact (bigA S) (retPart S w)) U +
        gam S (mact (bigA S) (retPart S w)) U := by
    rw [← gam_add, sub_add_cancel]
  have hA := pj_gam_bigA S (retPart S w) hv j U
  rw [if_neg hj] at hA
  have hN := pj_gam_new S j hj (restPart S w) hsupp U
  simp only [errR, errE, Indefinite.HM.split, if_neg hj]
  rw [hgw, pj_add, hgW, pj_add, hA, hN, gam_smul,
    gam_sub (insert j S) (mact (blkV (insert j S) j) (mact (moveQMat j) (restPart S w)))
      (mact (insMat j) (mact (moveQMat j) (restPart S w))) U]
  simp only [smul_sub, sub_smul]
  abel

/-- The normalization change: `|d^{-1/2} - (d-k)^{-1/2}|² ≤ 1/d²`. -/
theorem coef_sq_le (k : ℕ) (hk : 10000 * (k + 1) ^ 2 ≤ d) :
    ‖(((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) - (((Real.sqrt ((d - k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 ≤
      1 / (d : ℝ) ^ 2 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hkd : k ≤ d := by nlinarith
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hk' : (10000 : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ d := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcast : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := Nat.cast_sub hkd
  rw [hcast]
  have hpos : (0 : ℝ) < (d : ℝ) - k := by nlinarith
  have hb2 : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hD.le
  have ha2 : Real.sqrt ((d : ℝ) - k) ^ 2 = (d : ℝ) - k := Real.sq_sqrt hpos.le
  have hb : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hD
  have ha : 0 < Real.sqrt ((d : ℝ) - k) := Real.sqrt_pos.mpr hpos
  have hab : Real.sqrt ((d : ℝ) - k) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
  generalize Real.sqrt (d : ℝ) = b at hb2 hb hab ⊢
  generalize Real.sqrt ((d : ℝ) - k) = a at ha2 ha hab ⊢
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have h1 : b⁻¹ - a⁻¹ = -((b - a) / (a * b)) := by
    rw [inv_sub_inv hb' ha']
    ring
  have h2 : (b - a) * (b + a) = k := by nlinarith
  have h3 : 0 ≤ b - a := by linarith
  have h4 : (b - a) * b ≤ k := by nlinarith [mul_nonneg h3 ha.le]
  have h5 : ((b - a) * b) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg h3 hb.le) h4 2
  have h6 : (b - a) ^ 2 * d ≤ (k : ℝ) ^ 2 := by
    rw [← hb2]
    nlinarith
  have h7 : (k : ℝ) ^ 2 ≤ (d : ℝ) - k := by nlinarith
  rw [h1, neg_sq, div_pow, div_le_div_iff₀ (pow_pos (mul_pos ha hb) 2) (pow_pos hD 2), mul_pow,
    ha2, hb2]
  nlinarith [mul_le_mul_of_nonneg_right h6 hD.le, mul_le_mul_of_nonneg_right h7 hD.le]

/-! #### Per-label bounds -/

theorem errR_old_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (j : Fin d) (hj : j ∈ S) :
    l2sq (errR S w j) ≤
      2 * l2sq (fun U => pj U j (gam S (mact (bigW S) (retPart S w) -
          mact (bigA S) (retPart S w)) U)) +
        162 * (‖slice (retPart S w) j‖ ^ 2 / d) := by
  have hv : retPart S w ∈ bigDom (M := M) S := ((bigW_props S hS).2 w).1
  have hY := l2sq_le_of_l2_le
    (gam_blkV_sub_ins S hS j hj (slice (retPart S w) j) (slice_mem_retDom S _ hv j hj))
  rw [sq_div_sqrt_mul, show (9 : ℝ) ^ 2 = 81 by norm_num] at hY
  rw [funext (errR_old_eq S hS w j hj)]
  refine (l2sq_add_le (pj_continuous j (gam_continuous _ _)) (gam_continuous _ _).neg).trans ?_
  rw [l2sq_neg]
  linarith

/-- Arithmetic for a new label. -/
theorem new_arith {LX LY LZ c2 cd2 b D : ℝ} (hD : 0 < D) (hY : LY ≤ 81 * (b / D))
    (hZ : LZ ≤ 2 * b) (hZ0 : 0 ≤ LZ) (hc : c2 ≤ 1 / D ^ 2)
    (hcd : cd2 = 1 / D) :
    3 * (LX + cd2 * LY + c2 * LZ) ≤ 3 * LX + 249 * (b / D ^ 2) := by
  subst hcd
  have e1 : 1 / D * LY ≤ 81 * (b / D ^ 2) := by
    calc 1 / D * LY ≤ 1 / D * (81 * (b / D)) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ = 81 * (b / D ^ 2) := by ring
  have e2 : c2 * LZ ≤ 2 * (b / D ^ 2) := by
    calc c2 * LZ ≤ 1 / D ^ 2 * (2 * b) := mul_le_mul hc hZ hZ0 (by positivity)
      _ = 2 * (b / D ^ 2) := by ring
  linarith

theorem errR_new_le (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M) (hw : IsTL S w)
    (j : Fin d) (hj : j ∉ S) :
    l2sq (errR S w j) ≤
      3 * l2sq (fun U => pj U j (gam S (mact (bigW S) (retPart S w) -
          mact (bigA S) (retPart S w)) U)) +
        249 * (‖restPart S w‖ ^ 2 / (d : ℝ) ^ 2) := by
  obtain ⟨h400, h400', h16', -⟩ := small_facts hS
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hcard : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hj
  have h400i : 400 * (insert j S).card ^ 2 ≤ d := by rw [hcard]; exact h400'
  have h16i : 16 * (insert j S).card ^ 2 ≤ d := by rw [hcard]; exact h16'
  have hQ := restPart_QTL S h400 w hw
  have hsupp := mem_suppSub_of_QTL S _ hQ
  obtain ⟨hTn, -, hTret⟩ := moveQ_props S j hj (restPart S w) hsupp
  have hret := hTret hQ
  have hmem : j ∈ insert j S := Finset.mem_insert_self j S
  obtain ⟨hVn, hVtl, -⟩ := blkV_props (insert j S) h400i j hmem _ hret
  have hY := l2sq_le_of_l2_le (gam_blkV_sub_ins (insert j S) h400i j hmem _ hret)
  rw [sq_div_sqrt_mul, hTn, show (9 : ℝ) ^ 2 = 81 by norm_num] at hY
  have hZ := l2sq_gam_le (insert j S) h16i _ hVtl
  rw [hVn, hTn] at hZ
  have hc := coef_sq_le S.card hS
  have hcd : ‖((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ))‖ ^ 2 = 1 / (d : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hD.le, one_div]
  rw [funext (errR_new_eq S h400 w hw j hj)]
  refine (l2sq_add3_le (pj_continuous j (gam_continuous _ _))
    ((gam_continuous _ _).const_smul _).neg ((gam_continuous _ _).const_smul _)).trans ?_
  rw [l2sq_neg, l2sq_smul, l2sq_smul]
  exact new_arith hD hY hZ (l2sq_nonneg _) hc hcd

/-- Final arithmetic for the remainder bound. -/
theorem final_arith {R X T K a b c D : ℝ} (hD : 0 < D) (hR : R ≤ 3 * X + 162 * T + K)
    (hK : K = D * (249 * (b / D ^ 2))) (hX : X ≤ 256 * (a / D)) (hT : T = a / D)
    (habc : a + b = c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    R ≤ 64 ^ 2 * (c / D) := by
  have e1 : D * (249 * (b / D ^ 2)) = 249 * (b / D) := by
    rw [show D * (249 * (b / D ^ 2)) = 249 * (D * b / (D * D)) by ring,
      mul_div_mul_left b D hD.ne']
  have e2 : c / D = a / D + b / D := by rw [← habc, add_div]
  have h1 : 0 ≤ a / D := div_nonneg ha hD.le
  have h2 : 0 ≤ b / D := div_nonneg hb hD.le
  rw [hK, e1, hT] at hR
  rw [e2]
  nlinarith

/-- `sp w = (w'_j)_j` as a linear map. -/
def splitL (S : Finset (Fin d)) : Ten d M →ₗ[ℂ] (Fin d → Ten d M) where
  toFun w j := Indefinite.HM.split S w j
  map_add' x y := by
    funext j
    simpa using split_add_smul S (1 : ℂ) x y j
  map_smul' c x := by
    funext j
    have h0 : Indefinite.HM.split S (0 : Ten d M) j = 0 := by
      simpa using split_add_smul S (1 : ℂ) (0 : Ten d M) 0 j
    simpa [h0] using split_add_smul S c x 0 j

end

end Indefinite.HMOneStepAux

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- The decomposition (eq. `noise-step`), by definition of `errR`. -/
theorem step_decomp (S : Finset (Fin d)) (w : Ten d M) (j : Fin d) (U : UG d) :
    pj U j (gam S w U) - gam (insert j S) (split S w j) U = errE S w j U + errR S w j U := by
  unfold errR
  abel

theorem err_continuous (S : Finset (Fin d)) (w : Ten d M) (j : Fin d) :
    Continuous (errE S w j) ∧ Continuous (errR S w j) := by
  have hE : Continuous (errE S w j) := by
    by_cases hj : j ∈ S
    · have h : errE S w j = fun U => pj U j (gam S (restPart S w) U) := by
        funext U
        simp only [errE, if_pos hj]
      rw [h]
      exact HMOneStepAux.pj_continuous j (gam_continuous _ _)
    · have h : errE S w j = fun _ => 0 := by
        funext U
        simp only [errE, if_neg hj]
      rw [h]
      exact continuous_const
  refine ⟨hE, ?_⟩
  have h : errR S w j = fun U =>
      pj U j (gam S w U) - gam (insert j S) (split S w j) U - errE S w j U := by
    funext U
    rfl
  rw [h]
  exact ((HMOneStepAux.pj_continuous j (gam_continuous S w)).sub (gam_continuous _ _)).sub hE

/-- `‖R‖_{L²} ≤ 64 δ ‖w‖`. -/
theorem errR_bound (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M) (hw : IsTL S w) :
    Real.sqrt (∑ j : Fin d, l2sq (errR S w j)) ≤ 64 / Real.sqrt d * ‖w‖ := by
  obtain ⟨h400, -, -, -⟩ := HMOneStepAux.small_facts hS
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨hv, hnorm⟩ := (bigW_props S h400).2 w
  have key : ∀ j : Fin d, l2sq (errR S w j) ≤
      3 * l2sq (fun U => pj U j (gam S (mact (bigW S) (retPart S w) -
          mact (bigA S) (retPart S w)) U)) +
        162 * (‖slice (retPart S w) j‖ ^ 2 / d) +
        249 * (‖restPart S w‖ ^ 2 / (d : ℝ) ^ 2) := by
    intro j
    by_cases hj : j ∈ S
    · have h1 := HMOneStepAux.errR_old_le S h400 w j hj
      have h2 := HMOneStepAux.l2sq_nonneg (fun U => pj U j (gam S (mact (bigW S) (retPart S w) -
          mact (bigA S) (retPart S w)) U))
      have h3 : 0 ≤ ‖restPart S w‖ ^ 2 / (d : ℝ) ^ 2 := by positivity
      linarith
    · have h1 := HMOneStepAux.errR_new_le S hS w hw j hj
      have h3 : 0 ≤ ‖slice (retPart S w) j‖ ^ 2 / (d : ℝ) := by positivity
      linarith
  have hX : ∑ j : Fin d, l2sq (fun U => pj U j (gam S (mact (bigW S) (retPart S w) -
      mact (bigA S) (retPart S w)) U)) ≤ 256 * (‖retPart S w‖ ^ 2 / d) := by
    rw [HMOneStepAux.sum_l2sq_pj (gam_continuous _ _)]
    have h := HMOneStepAux.l2sq_le_of_l2_le (gam_bigW_sub_bigA S h400 (retPart S w) hv)
    rw [HMOneStepAux.sq_div_sqrt_mul, show (16 : ℝ) ^ 2 = 256 by norm_num] at h
    exact h
  have hT : ∑ j : Fin d, ‖slice (retPart S w) j‖ ^ 2 / (d : ℝ) = ‖retPart S w‖ ^ 2 / d := by
    rw [← Finset.sum_div, HMOneStepAux.norm_sq_slice]
  have hK : ∑ _j : Fin d, 249 * (‖restPart S w‖ ^ 2 / (d : ℝ) ^ 2) =
      (d : ℝ) * (249 * (‖restPart S w‖ ^ 2 / (d : ℝ) ^ 2)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ j : Fin d, l2sq (errR S w j) ≤
      3 * ∑ j : Fin d, l2sq (fun U => pj U j (gam S (mact (bigW S) (retPart S w) -
          mact (bigA S) (retPart S w)) U)) +
        162 * ∑ j : Fin d, ‖slice (retPart S w) j‖ ^ 2 / (d : ℝ) +
        ∑ _j : Fin d, 249 * (‖restPart S w‖ ^ 2 / (d : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hfin := HMOneStepAux.final_arith hD hsum hK hX hT hnorm (sq_nonneg _) (sq_nonneg _)
  calc Real.sqrt (∑ j : Fin d, l2sq (errR S w j))
      ≤ Real.sqrt ((64 / Real.sqrt d * ‖w‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [HMOneStepAux.sq_div_sqrt_mul]
        exact hfin
    _ = 64 / Real.sqrt d * ‖w‖ := Real.sqrt_sq (by positivity)

/-- Properties of the errors on old labels (eq. `noise-conditional`). -/
theorem errE_props (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M) (hw : IsTL S w) :
    (∀ j : Fin d, j ∉ S → errE S w j = 0) ∧
    ∀ i ∈ S, (∀ U, pj U i (errE S w i U) = errE S w i U) ∧
      l2 (errE S w i) ≤ 4 / Real.sqrt d * ‖w‖ ∧
      l2 (linProj S i (errE S w i)) ≤ 8 / d * ‖w‖ := by
  obtain ⟨h400, -, -, -⟩ := HMOneStepAux.small_facts hS
  have hQ := restPart_QTL S h400 w hw
  have hn : ‖restPart S w‖ ≤ ‖w‖ := by
    have h := ((bigW_props S h400).2 w).2
    nlinarith [norm_nonneg (restPart S w), norm_nonneg w, sq_nonneg ‖retPart S w‖]
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · funext U
    simp only [errE, if_neg hj, Pi.zero_apply]
  · have he : errE S w i = fun U => pj U i (gam S (restPart S w) U) := by
      funext U
      simp only [errE, if_pos hi]
    rw [he]
    refine ⟨fun U => ?_, ?_, ?_⟩
    · show pj U i (pj U i (gam S (restPart S w) U)) = pj U i (gam S (restPart S w) U)
      rw [pj_pj, if_pos rfl]
    · calc l2 (fun U => pj U i (gam S (restPart S w) U))
          ≤ 4 / Real.sqrt d * ‖restPart S w‖ := err_l2_le S h400 i hi _ hQ
        _ ≤ 4 / Real.sqrt d * ‖w‖ := mul_le_mul_of_nonneg_left hn (by positivity)
    · calc l2 (linProj S i (fun U => pj U i (gam S (restPart S w) U)))
          ≤ 8 / d * ‖restPart S w‖ := err_lin_le S h400 i hi _ hQ
        _ ≤ 8 / d * ‖w‖ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- **Lemma 12 (One recorded measurement).**
"Suppose `q²/d` is sufficiently small. On traceless tensors with `k ≤ q`, `Γ_S` preserves squared
norms up to a factor `1+O(k²/d)`. For `k<q` there is an isometry `w ↦ (w'_j)_{j=1}^d` on the query
and the traceless hidden space, with `w'_j` traceless on the pairs for `S ∪ {j}`. Its reduced
state on the circuit differs from applying `Ω` to the query by at most `C(k+1)‖w‖²/d` in trace
norm. In `L²` the difference from the actual measurement satisfies
`(P_j Γ_S w)_j - (Γ_{S∪{j}} w'_j)_j = (e_j)_j + R`, `‖R‖_{L²} ≤ Cδ‖w‖`.
Here `e_j = 0` for new labels. For each `i ∈ S`, `P_i e_i = e_i` and
`‖(I-L_i)P_iL_i‖ ≤ Cδ`, `‖e_i‖_{L²} ≤ Cδ‖w‖`, `‖L_i e_i‖_{L²} ≤ Cδ²‖w‖`."

Here `δ = d^{-1/2}`, `k = |S|`, traceless means `IsTL S`, the reduced state of `w'` is
`Σ_j Tr_hid |w'_j⟩⟨w'_j|` and `Ω` acts on the query register (`omegaQ`); `L_i = linProj S i`,
and its operator bound is stated on continuous functions. -/
theorem one_recorded_measurement :
    ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ} [NeZero d] {q : ℕ} {M : Type} [Fintype M] [DecidableEq M],
        (q : ℝ) ^ 2 / d ≤ c₀ → ∀ S : Finset (Fin d), S.card ≤ q →
          (∀ w : Ten d M, IsTL S w →
            |l2sq (gam S w) - ‖w‖ ^ 2| ≤ C * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2) ∧
          (S.card < q → ∃ sp : Ten d M →ₗ[ℂ] (Fin d → Ten d M),
            (∀ w : Ten d M, IsTL S w → ∑ j : Fin d, ‖sp w j‖ ^ 2 = ‖w‖ ^ 2) ∧
            (∀ w : Ten d M, IsTL S w → ∀ j : Fin d, IsTL (insert j S) (sp w j)) ∧
            (∀ w : Ten d M, IsTL S w →
              traceNorm (∑ j : Fin d, hidTrace (sp w j) - omegaQ (hidTrace w)) ≤
                C * ((S.card : ℝ) + 1) * ‖w‖ ^ 2 / d) ∧
            (∀ w : Ten d M, IsTL S w → ∃ e R : Fin d → UG d → Vis d M,
              (∀ j U, pj U j (gam S w U) - gam (insert j S) (sp w j) U = e j U + R j U) ∧
              Real.sqrt (∑ j : Fin d, l2sq (R j)) ≤ C / Real.sqrt d * ‖w‖ ∧
              (∀ j : Fin d, j ∉ S → e j = 0) ∧
              ∀ i ∈ S, (∀ U, pj U i (e i U) = e i U) ∧
                l2 (e i) ≤ C / Real.sqrt d * ‖w‖ ∧
                l2 (linProj S i (e i)) ≤ C / d * ‖w‖) ∧
            ∀ i ∈ S, ∀ f : UG d → Vis d M, Continuous f →
              l2 (fun U => pj U i (linProj S i f U) -
                linProj S i (fun U => pj U i (linProj S i f U)) U) ≤
                C / Real.sqrt d * l2 f) := by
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
  · calc |l2sq (gam S w) - ‖w‖ ^ 2| ≤ 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 :=
          l2sq_gam_sub S hk16 w hw
      _ ≤ 64 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _))
            (sq_nonneg _)
  · have hSm : Small d S.card := by
      show 10000 * (S.card + 1) ^ 2 ≤ d
      exact le_trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2)) hq'
    obtain ⟨h400, -, -, -⟩ := HMOneStepAux.small_facts hSm
    refine ⟨HMOneStepAux.splitL S, fun w hw => split_norm S hSm w hw,
      fun w hw j => split_tl S hSm w hw j, fun w hw => ?_, fun w hw => ?_,
      fun i hi f hf => ?_⟩
    · calc traceNorm (∑ j : Fin d, hidTrace (HMOneStepAux.splitL S w j) - omegaQ (hidTrace w))
          ≤ 16 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 := split_state S hSm w hw
        _ ≤ 64 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (Nat.cast_nonneg _))
            (sq_nonneg _)
        _ = 64 * ((S.card : ℝ) + 1) * ‖w‖ ^ 2 / d := by ring
    · obtain ⟨hE0, hEi⟩ := errE_props S hSm w hw
      refine ⟨errE S w, errR S w, fun j U => step_decomp S w j U, errR_bound S hSm w hw, hE0,
        fun i hi => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hEi i hi
      refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (norm_nonneg _)
    · calc l2 (fun U => pj U i (linProj S i f U) -
            linProj S i (fun U => pj U i (linProj S i f U)) U)
          ≤ 2 / Real.sqrt d * l2 f := l6_bound S h400 i hi f hf
        _ ≤ 64 / Real.sqrt d * l2 f := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end

end Indefinite.HM
