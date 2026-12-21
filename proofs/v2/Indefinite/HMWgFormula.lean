import Indefinite.HMSchurB
import Indefinite.HMWgBound

/-!
# Lemma 7 blueprint, Haar engine 4: the unitary integration formula

The formula of Collins and Śniady [collins2006, Corollary 2.4] used in Appendix H:
`∫ Π_s U_{i_s j_s} conj(U_{i'_s j'_s}) dU = Σ_{σ,τ} [i = i' ∘ σ] [j = j' ∘ τ] Wg(σ⁻¹ τ)`.

Proof route: the Haar twirl `Φ(X) = ∫ U^{⊗N} X U^{†⊗N}` commutes with every `V^{⊗N}` (invariance
of the Haar measure), so by Schur–Weyl duality it is a combination `Σ_τ c_τ P_τ`.  Since every
`P_σ` commutes with `U^{⊗N}`, `Tr(P_σ† Φ(X)) = Tr(P_σ† X)`, and the coefficients are obtained by
inverting the Gram matrix `Tr(P_σ† P_τ) = G(σ⁻¹τ)`.  Matrix-valued integrals are taken
entrywise.
-/

open Matrix QIT MeasureTheory

/-! ### Auxiliary lemmas: entrywise Haar integrals, tensor powers, permutation operators -/

namespace Indefinite.HMWgFormulaAux

open Indefinite.HM

noncomputable section

/-- Entrywise Haar integral of a matrix-valued function. -/
def wfIntM {d : ℕ} [NeZero d] {m n : Type} (F : UG d → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun x y => ∫ U, F U x y ∂haar d

theorem wf_entry_cont {d : ℕ} (a b : Fin d) :
    Continuous (fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) a b) :=
  continuous_subtype_val.matrix_elem a b

theorem wf_tpow_cont {d : ℕ} (N : ℕ) :
    Continuous (fun U : UG d => tpow N (U : Matrix (Fin d) (Fin d) ℂ)) := by
  apply continuous_matrix
  intro a b
  show Continuous (fun U : UG d => ∏ s, (U : Matrix (Fin d) (Fin d) ℂ) (a s) (b s))
  exact continuous_finsetProd _ (fun s _ => wf_entry_cont (a s) (b s))

theorem wf_integrand_cont {d : ℕ} (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    Continuous (fun U : UG d => tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X *
      (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) :=
  ((wf_tpow_cont N).matrix_mul continuous_const).matrix_mul (wf_tpow_cont N).matrix_conjTranspose

theorem wf_integrable {d : ℕ} [NeZero d] {f : UG d → ℂ} (hf : Continuous f) :
    Integrable f (haar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Constant matrices can be pulled out of an entrywise integral. -/
theorem wfIntM_sandwich {d : ℕ} [NeZero d] {m n p q : Type} [Fintype n] [Fintype p]
    (F : UG d → Matrix n p ℂ) (hF : Continuous F) (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    wfIntM (fun U => A * F U * B) = A * wfIntM F * B := by
  ext a b
  have hint : ∀ y x, Integrable (fun U => A a x * F U x y * B y b) (haar d) := fun y x =>
    wf_integrable ((continuous_const.mul (hF.matrix_elem x y)).mul continuous_const)
  simp only [wfIntM, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hint y x))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [integral_finsetSum _ (fun x _ => hint y x)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [integral_mul_const, integral_const_mul]

/-- The trace commutes with the entrywise integral. -/
theorem wf_trace_intM {d : ℕ} [NeZero d] {n : Type} [Fintype n] (F : UG d → Matrix n n ℂ)
    (hF : Continuous F) : (wfIntM F).trace = ∫ U, (F U).trace ∂haar d := by
  simp only [wfIntM, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [integral_finsetSum _ (fun x _ => wf_integrable (hF.matrix_elem x x))]

/-- Left invariance of the Haar measure, entrywise. -/
theorem wfIntM_left_invariant {d : ℕ} [NeZero d] {m n : Type} (F : UG d → Matrix m n ℂ)
    (V : UG d) : wfIntM (fun U => F (V * U)) = wfIntM F := by
  ext a b
  simp only [wfIntM, Matrix.of_apply]
  exact integral_mul_left_eq_self (fun U => F U a b) V

theorem wf_tpow_conjTranspose {d : ℕ} (N : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (tpow N A)ᴴ = tpow N Aᴴ := by
  ext a b
  simp only [tpow, Matrix.conjTranspose_apply, star_prod]

theorem wf_tpow_one {d : ℕ} (N : ℕ) : tpow N (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext a b
  simp only [tpow, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

theorem wf_tpow_unitary {d : ℕ} (N : ℕ) (V : UG d) :
    (tpow N (V : Matrix (Fin d) (Fin d) ℂ))ᴴ * tpow N (V : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have hV : (V : Matrix (Fin d) (Fin d) ℂ)ᴴ * (V : Matrix (Fin d) (Fin d) ℂ) = 1 := V.2.1
  rw [wf_tpow_conjTranspose, ← tpow_mul, hV, wf_tpow_one]

theorem wf_comp_perm_iff {N : ℕ} {α : Type} (a b : Fin N → α) (σ : Equiv.Perm (Fin N)) :
    a = b ∘ ⇑σ ↔ b = a ∘ ⇑σ⁻¹ := by
  constructor
  · rintro rfl
    funext x
    simp
  · rintro rfl
    funext x
    simp

theorem wf_permOp_apply {d : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin N)) (a b : Fin N → Fin d) :
    permOp (d := d) N σ a b = if b = a ∘ ⇑σ then 1 else 0 := rfl

theorem wf_permOp_conjTranspose {d : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (permOp (d := d) N σ)ᴴ = permOp N σ⁻¹ := by
  ext a b
  rw [Matrix.conjTranspose_apply, wf_permOp_apply, wf_permOp_apply]
  by_cases h : a = b ∘ ⇑σ
  · rw [if_pos h, if_pos ((wf_comp_perm_iff a b σ).mp h), star_one]
  · have h' : ¬ (b = a ∘ ⇑σ⁻¹) := fun h'' => h ((wf_comp_perm_iff a b σ).mpr h'')
    rw [if_neg h, if_neg h', star_zero]

theorem wf_fixCount_inv (d N : ℕ) (ρ : Equiv.Perm (Fin N)) :
    fixCount d N ρ⁻¹ = fixCount d N ρ := by
  unfold fixCount
  congr 1
  apply Finset.filter_congr
  intro a _
  constructor
  · intro h
    calc a ∘ ⇑ρ = (a ∘ ⇑ρ⁻¹) ∘ ⇑ρ := by rw [h]
      _ = a := by funext x; simp
  · intro h
    calc a ∘ ⇑ρ⁻¹ = (a ∘ ⇑ρ) ∘ ⇑ρ⁻¹ := by rw [h]
      _ = a := by funext x; simp

theorem wf_gramMat_transpose (d N : ℕ) : (gramMat d N)ᵀ = gramMat d N := by
  ext σ τ
  simp only [Matrix.transpose_apply, gramMat]
  rw [← wf_fixCount_inv d N (σ⁻¹ * τ), _root_.mul_inv_rev, inv_inv]

theorem wf_wgMat_transpose (d N : ℕ) : (wgMat d N)ᵀ = wgMat d N := by
  unfold wgMat
  rw [Matrix.transpose_nonsing_inv, wf_gramMat_transpose]

theorem wf_wg_inv (d N : ℕ) (ρ : Equiv.Perm (Fin N)) : wg d N ρ⁻¹ = wg d N ρ := by
  have h : wgMat d N 1 ρ = wgMat d N ρ 1 := by
    rw [← Matrix.transpose_apply (wgMat d N) ρ 1, wf_wgMat_transpose]
  calc wg d N ρ⁻¹ = wg d N (ρ⁻¹ * 1) := by rw [mul_one]
    _ = wgMat d N ρ 1 := (wgMat_apply d N ρ 1).symm
    _ = wgMat d N 1 ρ := h.symm
    _ = wg d N ρ := rfl

theorem wf_wg_swap (d N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    wg d N (τ⁻¹⁻¹ * σ⁻¹) = wg d N (τ⁻¹ * σ) := by
  have h1 : wg d N (τ⁻¹⁻¹ * σ⁻¹) = wg d N (σ * τ⁻¹) := by
    rw [← wf_wg_inv d N (σ * τ⁻¹), _root_.mul_inv_rev]
  have h2 := wg_conj d N τ (τ⁻¹ * σ)
  rw [mul_inv_cancel_left] at h2
  rw [h1, h2]

/-- The matrix unit `|j⟩⟨j'|` on `(ℂ^d)^{⊗N}`. -/
def wfUnit {d N : ℕ} (j j' : Fin N → Fin d) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  fun b c => if b = j ∧ c = j' then 1 else 0

theorem wf_unit_entry {d : ℕ} (N : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (i j i' j' : Fin N → Fin d) :
    (tpow N U * wfUnit j j' * (tpow N U)ᴴ) i i' =
      ∏ s, (U (i s) (j s) * star (U (i' s) (j' s))) := by
  rw [Finset.prod_mul_distrib]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single j']
  · rw [Finset.sum_eq_single j]
    · simp [wfUnit, tpow]
    · intro b _ hb
      simp [wfUnit, hb]
    · simp
  · intro c _ hc
    simp [wfUnit, hc]
  · simp

theorem wf_trace_unit {d : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin N)) (j j' : Fin N → Fin d) :
    ((permOp (d := d) N σ)ᴴ * wfUnit j j').trace = if j' = j ∘ ⇑σ then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j']
  · rw [Finset.sum_eq_single j]
    · by_cases h : j' = j ∘ ⇑σ <;> simp [wfUnit, Matrix.conjTranspose_apply, wf_permOp_apply, h]
    · intro b _ hb
      simp [wfUnit, hb]
    · simp
  · intro a _ ha
    simp [wfUnit, ha]
  · simp

end

end Indefinite.HMWgFormulaAux

namespace Indefinite.HM

open Indefinite.HMWgFormulaAux

noncomputable section

variable {d : ℕ} [NeZero d]

/-- The Haar twirl `Φ_N(X) = ∫ U^{⊗N} X U^{†⊗N} dU`, entrywise. -/
def haarTwirlN (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun a b => ∫ U : UG d,
    (tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) a b
      ∂haar d

/-- The twirl commutes with every `V^{⊗N}`, `V` unitary (left invariance of Haar measure). -/
theorem haarTwirlN_commute (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (V : UG d) :
    Commute (haarTwirlN N X) (tpow N (V : Matrix (Fin d) (Fin d) ℂ)) := by
  have hF := wf_integrand_cont (d := d) N X
  have hT : haarTwirlN N X = wfIntM (fun U : UG d => tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X *
      (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) := rfl
  have hconj : tpow N (V : Matrix (Fin d) (Fin d) ℂ) * haarTwirlN N X *
      (tpow N (V : Matrix (Fin d) (Fin d) ℂ))ᴴ = haarTwirlN N X := by
    rw [hT, ← wfIntM_sandwich _ hF]
    conv_rhs => rw [← wfIntM_left_invariant _ V]
    refine congrArg wfIntM (funext fun U => ?_)
    simp only [Matrix.UnitaryGroup.mul_val, tpow_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  show haarTwirlN N X * tpow N (V : Matrix (Fin d) (Fin d) ℂ) =
    tpow N (V : Matrix (Fin d) (Fin d) ℂ) * haarTwirlN N X
  calc haarTwirlN N X * tpow N (V : Matrix (Fin d) (Fin d) ℂ)
      = tpow N (V : Matrix (Fin d) (Fin d) ℂ) * haarTwirlN N X *
          (tpow N (V : Matrix (Fin d) (Fin d) ℂ))ᴴ * tpow N (V : Matrix (Fin d) (Fin d) ℂ) := by
        rw [hconj]
    _ = tpow N (V : Matrix (Fin d) (Fin d) ℂ) * haarTwirlN N X *
          ((tpow N (V : Matrix (Fin d) (Fin d) ℂ))ᴴ * tpow N (V : Matrix (Fin d) (Fin d) ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = tpow N (V : Matrix (Fin d) (Fin d) ℂ) * haarTwirlN N X := by
        rw [wf_tpow_unitary, Matrix.mul_one]

/-- The twirl is a combination of permutation operators. -/
theorem haarTwirlN_mem_span (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    haarTwirlN N X ∈ Submodule.span ℂ (Set.range (permOp (d := d) N)) := by
  exact schur_weyl N (haarTwirlN N X) (fun U => haarTwirlN_commute N X U)

/-- The twirl preserves the overlaps with the permutation operators. -/
theorem trace_permOp_haarTwirlN (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (σ : Equiv.Perm (Fin N)) :
    ((permOp (d := d) N σ)ᴴ * haarTwirlN N X).trace = ((permOp (d := d) N σ)ᴴ * X).trace := by
  have hF := wf_integrand_cont (d := d) N X
  have hT : haarTwirlN N X = wfIntM (fun U : UG d => tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X *
      (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) := rfl
  have hF' : Continuous (fun U : UG d => (permOp (d := d) N σ)ᴴ *
      (tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) *
        (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)) :=
    (continuous_const.matrix_mul hF).matrix_mul continuous_const
  have h1 : (permOp (d := d) N σ)ᴴ * haarTwirlN N X =
      wfIntM (fun U : UG d => (permOp (d := d) N σ)ᴴ *
        (tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) *
          (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)) := by
    rw [hT, wfIntM_sandwich _ hF, Matrix.mul_one]
  have h2 : ∀ U : UG d, ((permOp (d := d) N σ)ᴴ *
      (tpow N (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow N (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) *
        (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)).trace =
      ((permOp (d := d) N σ)ᴴ * X).trace := by
    intro U
    have hc : (permOp (d := d) N σ)ᴴ * tpow N (U : Matrix (Fin d) (Fin d) ℂ) =
        tpow N (U : Matrix (Fin d) (Fin d) ℂ) * (permOp (d := d) N σ)ᴴ := by
      rw [wf_permOp_conjTranspose]
      exact (permOp_commute_tpow N σ⁻¹ _).eq
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc,
      Matrix.mul_assoc (tpow N (U : Matrix (Fin d) (Fin d) ℂ)), Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, wf_tpow_unitary, Matrix.one_mul]
  rw [h1, wf_trace_intM _ hF']
  simp_rw [h2]
  rw [integral_const, probReal_univ, one_smul]

/-- The Gram matrix of the permutation operators. -/
theorem trace_permOp_mul (N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    ((permOp (d := d) N σ)ᴴ * permOp N τ).trace = ((gramMat d N σ τ : ℝ) : ℂ) := by
  rw [wf_permOp_conjTranspose, permOp_mul]
  simp only [gramMat, fixCount, Complex.ofReal_natCast]
  rw [Finset.natCast_card_filter]
  simp only [Matrix.trace, Matrix.diag_apply, wf_permOp_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : a = a ∘ ⇑(σ⁻¹ * τ)
  · rw [if_pos h, if_pos h.symm]
  · have h' : ¬ (a ∘ ⇑(σ⁻¹ * τ) = a) := fun h'' => h h''.symm
    rw [if_neg h, if_neg h']

/-- The twirl in the permutation basis. -/
theorem haarTwirlN_eq (N : ℕ) (hN : 4 * N ^ 2 ≤ d)
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    haarTwirlN N X = ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      (((wg d N (τ⁻¹ * σ) : ℝ) : ℂ) * ((permOp (d := d) N σ)ᴴ * X).trace) • permOp N τ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (haarTwirlN_mem_span N X)
  have hGc : (gramMat d N).map Complex.ofRealHom *ᵥ c =
      fun σ => ((permOp (d := d) N σ)ᴴ * X).trace := by
    funext σ
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    rw [← trace_permOp_haarTwirlN N X σ, ← hc, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_permOp_mul, smul_eq_mul, mul_comm]
  have hWG : (wgMat d N).map Complex.ofRealHom * (gramMat d N).map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul, (gramMat_mul_wgMat hN).2]
    exact Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)
  have hc' : c = (wgMat d N).map Complex.ofRealHom *ᵥ
      ((gramMat d N).map Complex.ofRealHom *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, hWG, Matrix.one_mulVec]
  rw [← hc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [← Finset.sum_smul]
  congr 1
  rw [hc', hGc]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, wgMat_apply]

/-- **Unitary integration formula** (Collins–Śniady). -/
theorem weingarten (N : ℕ) (hN : 4 * N ^ 2 ≤ d) (i j i' j' : Fin N → Fin d) :
    ∫ U : UG d, ∏ s, ((U : Matrix (Fin d) (Fin d) ℂ) (i s) (j s) *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (i' s) (j' s))) ∂haar d =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        if i = i' ∘ σ ∧ j = j' ∘ τ then ((wg d N (σ⁻¹ * τ) : ℝ) : ℂ) else 0 := by
  have hL : ∫ U : UG d, ∏ s, ((U : Matrix (Fin d) (Fin d) ℂ) (i s) (j s) *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (i' s) (j' s))) ∂haar d =
      haarTwirlN N (wfUnit j j') i i' := by
    simp only [haarTwirlN, Matrix.of_apply, wf_unit_entry]
  rw [hL, haarTwirlN_eq N hN]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wf_trace_unit]
  simp only [wf_permOp_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun σ => ?_)
  refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun τ => ?_)
  simp only [Equiv.inv_apply]
  rw [wf_wg_swap d N σ τ]
  have e1 : (i = i' ∘ ⇑τ⁻¹) ↔ (i' = i ∘ ⇑τ) := by
    have h := wf_comp_perm_iff i i' τ⁻¹
    rwa [inv_inv] at h
  have e2 : (j = j' ∘ ⇑σ⁻¹) ↔ (j' = j ∘ ⇑σ) := by
    have h := wf_comp_perm_iff j j' σ⁻¹
    rwa [inv_inv] at h
  by_cases h1 : i' = i ∘ ⇑τ
  · by_cases h2 : j' = j ∘ ⇑σ
    · rw [if_pos h2, if_pos h1, if_pos (And.intro (e1.mpr h1) (e2.mpr h2)), mul_one, mul_one]
    · have hn : ¬ ((i = i' ∘ ⇑τ⁻¹) ∧ (j = j' ∘ ⇑σ⁻¹)) := fun h => h2 (e2.mp h.2)
      rw [if_neg h2, if_neg hn, mul_zero, zero_mul]
  · have hn : ¬ ((i = i' ∘ ⇑τ⁻¹) ∧ (j = j' ∘ ⇑σ⁻¹)) := fun h => h1 (e1.mp h.1)
    rw [if_neg h1, if_neg hn, mul_zero]

end

end Indefinite.HM
