import Indefinite.V2HaarFullFacts
import Indefinite.LCBackwardA

/-!
The returning control convention of force.tex. The fixed order is the value
of the reference control c. Thus the XOR is the identity on the first branch
and X on the second branch. Both circuit outputs and their variations undergo
this same constant unitary before the path-only correction and tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Kronecker Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section

open LC

variable {k D : ℕ}
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- XOR the requested basis order into the physical control, leaving the
target, discarded system, references, and slot environments untouched. -/
def controlXor (k : ℕ) (π : Bool) : CMatrix (OmegaOut2 P k) :=
  if π then
    (((!![0, 1; 1, 0] : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
      (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (RefEnv2 P.L k))
  else 1

@[simp] theorem controlXor_false (k : ℕ) : controlXor P k false = 1 := rfl

theorem controlXor_true (k : ℕ) :
    controlXor P k true = outRefOp P (Lab2 k) (Lab2 k) (LCAlignmentAux.ctrlFlip k D) := by
  ext ω ω'
  simp only [controlXor, if_true, outRefOp_apply, LCAlignmentAux.ctrlFlip,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ω.1.2 = ω'.1.2 <;> by_cases h2 : ω.2.1 = ω'.2.1 <;>
    by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]

theorem controlXor_unitary (k : ℕ) (π : Bool) :
    (controlXor P k π)ᴴ * controlXor P k π = 1 := by
  have hX : (!![0, 1; 1, 0] : CMatrix (Fin 2))ᴴ * !![0, 1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases π <;> simp only [controlXor, if_true, Bool.false_eq_true, if_false,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hX, Matrix.one_kronecker_one]

theorem controlXor_commute_lift (π : Bool) (X : CMatrix (RefEnv2 P.L k)) :
    Commute (controlXor P k π) (lift P X) := by
  cases π
  · exact Commute.one_left _
  · change controlXor P k true * lift P X = lift P X * controlXor P k true
    simp only [controlXor, if_true, lift, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]

theorem controlXor_commute_target (k : ℕ) (π : Bool) (T : CMatrix (Fin D)) :
    Commute (controlXor P k π)
      (outRefOp P (Lab2 k) (Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ T) ⊗ₖ (1 : CMatrix (Ref k)))) := by
  cases π
  · exact Commute.one_left _
  · rw [controlXor_true]
    unfold Commute SemiconjBy
    simp only [outRefOp_mul, LCAlignmentAux.ctrlFlip, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

theorem controlXor_commute_corr_adj (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    Commute (controlXor P k π) (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ := by
  rw [outRefOp_conjTranspose]
  simp only [corr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact controlXor_commute_target P k π _

/-- Moving the XOR through an entrywise real derivative of a purified output. -/
theorem controlXor_hasDerivAt (π : Bool) {f : ℝ → OmegaOut2 P k → ℂ}
    {v : OmegaOut2 P k → ℂ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun x => f x i) (v i) t) (i : OmegaOut2 P k) :
    HasDerivAt (fun x => (controlXor P k π *ᵥ f x) i) ((controlXor P k π *ᵥ v) i) t :=
  LCBackwardAAux.hasDerivAt_mulVec_apply hf _ _

theorem controlXor_norm_sq (π : Bool) (v : OmegaOut2 P k → ℂ) :
    ∑ i, ‖(controlXor P k π *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [TC.sum_norm_sq_mulVec_eq, controlXor_unitary]
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec] using
    (TC.sum_norm_sq_mulVec_eq (1 : CMatrix (OmegaOut2 P k)) v).symm

theorem controlXor_L2 (π : Bool) (f : Theta2 k → OmegaOut2 P k → ℂ) :
    L2 (haar2 k) (fun θ => controlXor P k π *ᵥ f θ) = L2 (haar2 k) f := by
  simp only [L2, controlXor_norm_sq]

variable {P} (S : TC.Sectors k D) (p : ℝ)

/-- The branch v_π in the manuscript, before undoing the ideal rotation. -/
def xorFinal (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (π : Bool) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  controlXor P k π *ᵥ
    final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S π)

/-- The branch w_π, corrected after the XOR. -/
def xorCorrected (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (π : Bool) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ *ᵥ xorFinal S p P π θ

theorem xorCorrected_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (π : Bool) (θ : Theta2 k) :
    xorCorrected S p P π θ = controlXor P k π *ᵥ corrected S p P π θ := by
  unfold xorCorrected xorFinal corrected
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (controlXor_commute_corr_adj P S π θ).eq]

@[simp] theorem xorCorrected_first (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (θ : Theta2 k) : xorCorrected S p P false θ = corrected S p P false θ := by
  rw [xorCorrected_eq, controlXor_false, Matrix.one_mulVec]

/-- In the second order the U derivative is XORed before the environment tests. -/
def xorDU (x : Coeff k P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (x.BUsum H) *ᵥ
    (controlXor P k true *ᵥ
      derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_u S p H θ) 0 (basisInput S true))

theorem xorDU_eq (x : Coeff k P) (θ : Theta2 k) :
    xorDU S p x θ = controlXor P k true *ᵥ x.DU S p θ := by
  unfold xorDU Coeff.DU
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro H _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (controlXor_commute_lift P true (x.BUsum H)).eq]

/-- All remaining variations use the first order, whose XOR is the identity. -/
def xorNormW (x : Coeff k P) : ℝ :=
  L2 (haar2 k) (fun θ => x.MW *ᵥ xorCorrected S p P false θ) +
    L2 (haar2 k) (fun θ => controlXor P k false *ᵥ x.DW S p θ)

def xorNormFirst (x : Coeff k P) : ℝ :=
  L2 (haar2 k) (fun θ => x.Mfirst *ᵥ xorCorrected S p P false θ) +
    L2 (haar2 k) (fun θ => controlXor P k false *ᵥ x.DVG S p θ)

def xorNormSecond (x : Coeff k P) : ℝ :=
  L2 (haar2 k) (fun θ => x.Msecond *ᵥ xorCorrected S p P true θ) + L2 (haar2 k) (xorDU S p x)

def xorAStar (x : Coeff k P) : ℝ :=
  ∫ θ, (star (xorCorrected S p P false θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.MW) *ᵥ
      xorCorrected S p P false θ)).re ∂(haar2 k)

def XorGood (w u : ℝ) (x : Coeff k P) : Prop :=
  p / 2 ≤ xorAStar S p x ∧ xorNormW S p x ≤ w ∧
    xorNormSecond S p x ≤ u ∧ xorNormFirst S p x ≤ u

theorem xorAStar_eq (x : Coeff k P) : xorAStar S p x = aStar S p x := by
  simp only [xorAStar, aStar, xorCorrected_first]

theorem xorNormW_eq (x : Coeff k P) : xorNormW S p x = normW S p x := by
  simp only [xorNormW, normW, xorCorrected_first, controlXor_false, Matrix.one_mulVec]

theorem xorNormFirst_eq (x : Coeff k P) : xorNormFirst S p x = normFirst S p x := by
  simp only [xorNormFirst, normFirst, xorCorrected_first, controlXor_false, Matrix.one_mulVec]

theorem xorNormSecond_eq (x : Coeff k P) (h : Commute (controlXor P k true) x.Msecond) :
    xorNormSecond S p x = normSecond S p x := by
  have htest : (fun θ => x.Msecond *ᵥ xorCorrected S p P true θ) =
      (fun θ => controlXor P k true *ᵥ (x.Msecond *ᵥ corrected S p P true θ)) := by
    funext θ
    rw [xorCorrected_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.eq]
  unfold xorNormSecond normSecond
  rw [htest, funext (xorDU_eq S p x), controlXor_L2 P true (x.DU S p),
    controlXor_L2 P true (fun θ => x.Msecond *ᵥ corrected S p P true θ)]

theorem xorGood_iff (w u : ℝ) (x : Coeff k P) (h : Commute (controlXor P k true) x.Msecond) :
    XorGood S p w u x ↔ Good S p w u x := by
  rw [XorGood, Good, xorAStar_eq, xorNormW_eq, xorNormSecond_eq S p x h, xorNormFirst_eq]

end
end Indefinite.LApp.Haar.Full
