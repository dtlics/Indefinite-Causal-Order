import Indefinite.V2HaarLowFullDefs

/-!
# Correction on both returned controls in the low-budget regime

The derivative on either returned control block is the derivative of the
returning rotation. Ideal branch vectors always have the requested control,
so the extension of the correction leaves all ideal expectations unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ}

theorem lowGen_isHermitian (S : TC.Sectors k D) (H : LC.PIdx k) :
    (lowGen S H).IsHermitian := by
  have hsingle : ∀ {ι : Type} [DecidableEq ι] (c : ι),
      (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := by
    intro ι _ c
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  show (lowGen S H)ᴴ = lowGen S H
  simp only [lowGen, lowGenOut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    S.conjTranspose_coreOp, (LC.pauli_isHermitian H).eq, hsingle]

theorem lowGen_comm_Zh (S : TC.Sectors k D) (H : LC.PIdx k) :
    lowGen S H * LC.outZh S = LC.outZh S * lowGen S H := by
  simp only [lowGen, lowGenOut, LC.outZh, TC.Sectors.Zh, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, S.coreOp_mul_qubitOp, S.qubitOp_mul_coreOp]

/-- Evaluate the known derivative in the requested-control block, and
replicate that block on both returned control values. -/
theorem hasDerivAt_lowCorr_uFlowOf (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k)
    (θ : LC.Theta1 k (TC.Dat k)) (i j : (Fin 2 × Fin D) × LC.Ref k) :
    HasDerivAt (fun t : ℝ => lowCorr S π (TC.uFlowOf π H t θ) i j)
      ((lowCorr S π θ * (Complex.I • (LC.outZh S * lowGen S H))) i j) 0 := by
  rcases i with ⟨⟨c, x⟩, u⟩
  rcases j with ⟨⟨c', y⟩, v⟩
  simp only [lowCorr, lowCorrOut, lowGen, lowGenOut, LC.outZh, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  by_cases hc : c = c'
  · subst c'
    have hd := TC.hasDerivAt_lowCorr_uFlowOf S π H θ
      ((LC.orderCtrl π, x), u) ((LC.orderCtrl π, y), v)
    simp only [TC.lowCorr, TC.lowCorrOut, TC.lowGen, LC.outZh, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
      TC.TCInterfacesAAux.single_self_mul_self, TC.TCInterfacesAAux.one_sub_mul_single_self,
      Matrix.zero_kronecker, add_zero] at hd
    simpa [Matrix.kroneckerMap_apply] using hd
  · simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, hc] using
      (hasDerivAt_const (0 : ℝ) (0 : ℂ))

variable {LA LB : Type}
  {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}

/-- The ideal branch has no amplitude on the other control value. -/
theorem idealBranch_wrong (S : TC.Sectors k D) (π : Bool) (ab : LA × LB)
    {c : Fin 2} (hc : c ≠ LC.orderCtrl π) (d : Fin D) (r : LC.Ref k) :
    LC.idealBranch VA VB (LC.basisInput S π) ab ((c, d), r) = 0 := by
  simp only [LC.idealBranch, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun ⟨⟨c', d'⟩, r'⟩ _ => ?_
  by_cases hc' : c' = LC.orderCtrl π
  · subst c'
    simp [Matrix.kroneckerMap_apply, switchKrausFull, hc]
  · simp [LC.basisInput, hc']

variable [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]

/-- Corrections agreeing on the rows of the requested control give the
same corrected ideal expectations, for arbitrary branch isometries. -/
theorem ideal_expect_corr_congr (S : TC.Sectors k D) (π : Bool)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (C C' M : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (hc : ∀ d r j, C ((LC.orderCtrl π, d), r) j = C' ((LC.orderCtrl π, d), r) j) :
    (C * M * Cᴴ * LC.idealOut hA hB (LC.basisInput S π)).trace =
      (C' * M * C'ᴴ * LC.idealOut hA hB (LC.basisInput S π)).trace := by
  rw [LC.ideal_expect, LC.ideal_expect]
  refine Finset.sum_congr rfl fun ab _ => ?_
  let z := LC.idealBranch VA VB (LC.basisInput S π) ab
  have heq : Cᴴ *ᵥ z = C'ᴴ *ᵥ z := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun ⟨⟨c, d⟩, r⟩ _ => ?_
    by_cases h : c = LC.orderCtrl π
    · subst c
      rw [hc]
    · have hz : z ((c, d), r) = 0 := idealBranch_wrong S π ab h d r
      rw [hz, mul_zero, mul_zero]
  have hrewrite (T : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) :
      star z ⬝ᵥ ((T * M * Tᴴ) *ᵥ z) =
        star (Tᴴ *ᵥ z) ⬝ᵥ (M *ᵥ (Tᴴ *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  refine (hrewrite C).trans (Eq.trans ?_ (hrewrite C').symm)
  rw [heq]

/-- Extending the correction to both returned controls preserves the
zero-probability parity outcome in the ideal experiment. -/
theorem lowCorr_ideal_parity (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    (lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (lowCorr S π θ)ᴴ *
        LC.idealOut (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
          (LC.basisInput S π)).trace = 0 := by
  refine Eq.trans (ideal_expect_corr_congr S π _ _ _ (TC.lowCorr S π θ) _ ?_)
    (TC.lowCorr_ideal_parity S hpA hηA hpB hηB hr π θ)
  rintro d u ⟨⟨c, x⟩, v⟩
  by_cases h : LC.orderCtrl π = c
  · subst c
    simp [lowCorr, lowCorrOut, TC.lowCorr, TC.lowCorrOut]
  · simp [lowCorr, lowCorrOut, TC.lowCorr, TC.lowCorrOut, Matrix.one_apply, h]

end
end Indefinite.LApp.LowFull
