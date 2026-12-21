import Indefinite.V2HaarLowFullInstance
import Indefinite.V2RecordPathZeroCore

/-!
# The returned-control convention in the tagged-pair test

With the input order fixed, XOR by the reference control is either the
identity or Pauli X. The generator factors as the path-zero projector
times the data Pauli. The correction, the projector, the data Paulis
and the lifted coefficients commute with any returned-control unitary.
The derivative of the branch output transforms by the same unitary.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

open scoped Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ} {S : TC.Sectors k D}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
  {fam : LC.Family D} {𝒜 : Type} [Fintype 𝒜]

def targetOp (k : ℕ) (T : CMatrix (Fin D)) : CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ T) ⊗ₖ (1 : CMatrix (LC.Ref k))

theorem lowGen_eq_pathProj_mul_dataOp (S : TC.Sectors k D) (H : LC.PIdx k) :
    lowGen S H = targetOp k (S.pathProj .zero) * targetOp k (S.dataOp (LC.pauli H)) := by
  simp only [lowGen, lowGenOut, targetOp, TC.Sectors.pathProj, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, S.coreOp_mul_dataOp, Matrix.one_mul]

/-- The exact operator Π ∑ H_F B_H, including the derivative coefficients
of the original simulator with any ancillary registers. -/
theorem Mtest_eq_pathProj_mul_dataOp
    (B : LC.BackwardData S P π fam {H : LC.PIdx k // H ≠ 0})
    (hg : ∀ H, B.gen H = lowGen S H.1) (θ : fam.Θ) :
    B.Mtest θ = LC.outRefOp P fam.LA fam.LB (targetOp k (S.pathProj .zero)) *
      ∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.outRefOp P fam.LA fam.LB (targetOp k (S.dataOp (LC.pauli H.1))) *
          LC.lift P (B.Bcoeff H θ) := by
  apply B.toResponseSetting.Mtest_eq_proj_mul _ (fun H =>
    LC.outRefOp P fam.LA fam.LB (targetOp k (S.dataOp (LC.pauli H.1)))) _ θ
  intro H
  change LC.outRefOp P fam.LA fam.LB (B.gen H) = _
  rw [hg, lowGen_eq_pathProj_mul_dataOp, LC.outRefOp_mul]

/-- XOR by the requested basis order. -/
def xorGate (π : Bool) : CMatrix (Fin 2) := if π then !![0, 1; 1, 0] else 1

theorem xorGate_unitary (π : Bool) : (xorGate π)ᴴ * xorGate π = 1 := by
  cases π
  · simp [xorGate]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [xorGate, Matrix.mul_apply, Fin.sum_univ_two]

variable (B : LC.BackwardData S P π fam 𝒜) (U : CMatrix (Fin 2))

def controlOp (_ : LC.BackwardData S P π fam 𝒜) (U : CMatrix (Fin 2)) :
    CMatrix (LC.OmegaOut P (LC.Ref k) fam.LA fam.LB) :=
  LC.outRefOp P fam.LA fam.LB
    ((U ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (LC.Ref k)))

theorem controlOp_unitary (hu : Uᴴ * U = 1) : (controlOp B U)ᴴ * controlOp B U = 1 := by
  simp only [controlOp, LC.outRefOp_conjTranspose, LC.outRefOp_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hu, Matrix.one_kronecker_one, LC.LCErrorTestsAux.outRefOp_one]

theorem controlOp_commute_target (T : CMatrix (Fin D)) (Q : CMatrix (LC.Ref k)) :
    Commute (controlOp B U)
      (LC.outRefOp P fam.LA fam.LB (((1 : CMatrix (Fin 2)) ⊗ₖ T) ⊗ₖ Q)) := by
  unfold Commute SemiconjBy
  simp only [controlOp, LC.outRefOp_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem controlOp_commute_lift (α : 𝒜) (θ : fam.Θ) :
    Commute (controlOp B U) (LC.lift P (B.Bcoeff α θ)) :=
  LC.outRefOp_kron_one_mul_lift P (U ⊗ₖ (1 : CMatrix (Fin D))) (B.Bcoeff α θ)

theorem controlOp_commute_Mtest (hg : ∀ α, ∃ T, B.gen α = targetOp k T) (θ : fam.Θ) :
    Commute (controlOp B U) (B.Mtest θ) := by
  change Commute (controlOp B U)
    (∑ α, LC.outRefOp P fam.LA fam.LB (B.gen α) * LC.lift P (B.Bcoeff α θ))
  refine Commute.sum_right _ _ _ fun α _ => ?_
  obtain ⟨T, ht⟩ := hg α
  rw [ht]
  exact (controlOp_commute_target B U T 1).mul_right (controlOp_commute_lift B U α θ)

def outputWithControl (θ : fam.Θ) : LC.OmegaOut P (LC.Ref k) fam.LA fam.LB → ℂ :=
  controlOp B U *ᵥ B.v θ

def correctedWithControl (θ : fam.Θ) : LC.OmegaOut P (LC.Ref k) fam.LA fam.LB → ℂ :=
  (LC.outRefOp P fam.LA fam.LB (B.corr θ))ᴴ *ᵥ outputWithControl B U θ

theorem correctedWithControl_eq (hc : ∀ θ, ∃ T, B.corr θ = targetOp k T) (θ : fam.Θ) :
    correctedWithControl B U θ = controlOp B U *ᵥ B.w θ := by
  have he : Commute (controlOp B U) (LC.outRefOp P fam.LA fam.LB (B.corr θ))ᴴ := by
    obtain ⟨T, ht⟩ := hc θ
    simp only [ht, targetOp, LC.outRefOp_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
    exact controlOp_commute_target B U Tᴴ 1
  change (LC.outRefOp P fam.LA fam.LB (B.corr θ))ᴴ *ᵥ (controlOp B U *ᵥ B.v θ) =
    controlOp B U *ᵥ ((LC.outRefOp P fam.LA fam.LB (B.corr θ))ᴴ *ᵥ B.v θ)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he.eq]

theorem outputWithControl_hasDerivAt (α : 𝒜) (θ : fam.Θ) (i : LC.OmegaOut P (LC.Ref k) fam.LA fam.LB) :
    HasDerivAt (fun t => outputWithControl B U (B.flow α t θ) i)
      ((controlOp B U *ᵥ B.toResponseSetting.dv α θ) i) 0 :=
  LC.LCBackwardAAux.hasDerivAt_mulVec_apply (B.toResponseSetting.hasDerivAt_v α θ) _ _

def derivWithControl (θ : fam.Θ) : LC.OmegaOut P (LC.Ref k) fam.LA fam.LB → ℂ :=
  ∑ α, LC.lift P (B.Bcoeff α θ) *ᵥ (controlOp B U *ᵥ B.toResponseSetting.dv α θ)

theorem derivWithControl_eq (θ : fam.Θ) :
    derivWithControl B U θ = controlOp B U *ᵥ B.Dv θ := by
  change derivWithControl B U θ = controlOp B U *ᵥ
    ∑ α, LC.lift P (B.Bcoeff α θ) *ᵥ B.toResponseSetting.dv α θ
  rw [derivWithControl, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (controlOp_commute_lift B U α θ).eq]

theorem controlOp_L2 (hu : Uᴴ * U = 1)
    (f : fam.Θ → LC.OmegaOut P (LC.Ref k) fam.LA fam.LB → ℂ) :
    LC.L2 fam.μ (fun θ => controlOp B U *ᵥ f θ) = LC.L2 fam.μ f := by
  have hnorm (θ : fam.Θ) : ∑ i, ‖(controlOp B U *ᵥ f θ) i‖ ^ 2 = ∑ i, ‖f θ i‖ ^ 2 := by
    rw [TC.sum_norm_sq_mulVec_eq, controlOp_unitary B U hu]
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec] using
      (TC.sum_norm_sq_mulVec_eq (1 : CMatrix (LC.OmegaOut P (LC.Ref k) fam.LA fam.LB)) (f θ)).symm
  simp only [LC.L2, hnorm]

theorem normD_withControl_eq (hu : Uᴴ * U = 1) :
    LC.L2 fam.μ (derivWithControl B U) = LC.L2 fam.μ B.Dv := by
  rw [show derivWithControl B U = fun θ => controlOp B U *ᵥ B.Dv θ from
    funext (derivWithControl_eq B U)]
  exact controlOp_L2 B U hu B.Dv

theorem normM_withControl_eq (hu : Uᴴ * U = 1)
    (hg : ∀ α, ∃ T, B.gen α = targetOp k T) (hc : ∀ θ, ∃ T, B.corr θ = targetOp k T) :
    LC.L2 fam.μ (fun θ => B.Mtest θ *ᵥ correctedWithControl B U θ) =
    LC.L2 fam.μ (fun θ => B.Mtest θ *ᵥ B.w θ) := by
  refine Eq.trans ?_ (controlOp_L2 B U hu (fun θ => B.Mtest θ *ᵥ B.w θ))
  apply congrArg (LC.L2 fam.μ)
  funext θ
  rw [correctedWithControl_eq B U hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (controlOp_commute_Mtest B U hg θ).eq]

theorem controlOp_form (hu : Uᴴ * U = 1)
    (hc : ∀ θ, ∃ T, B.corr θ = targetOp k T) (θ : fam.Θ)
    (M : CMatrix (LC.OmegaOut P (LC.Ref k) fam.LA fam.LB))
    (hm : Commute (controlOp B U) M) :
    star (correctedWithControl B U θ) ⬝ᵥ (M *ᵥ correctedWithControl B U θ) =
      star (B.w θ) ⬝ᵥ (M *ᵥ B.w θ) := by
  have hvec : M *ᵥ (controlOp B U *ᵥ B.w θ) = controlOp B U *ᵥ (M *ᵥ B.w θ) := by
    rw [Matrix.mulVec_mulVec, ← hm.eq, ← Matrix.mulVec_mulVec]
  rw [correctedWithControl_eq B U hc, hvec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, controlOp_unitary B U hu, Matrix.one_mulVec]

theorem mean_withControl_eq (hu : Uᴴ * U = 1)
    (hg : ∀ α, ∃ T, B.gen α = targetOp k T) (hc : ∀ θ, ∃ T, B.corr θ = targetOp k T) :
    (∫ θ, (star (correctedWithControl B U θ) ⬝ᵥ
      (B.Mtest θ *ᵥ correctedWithControl B U θ)).re ∂fam.μ) = V2.pathUnsigned B :=
  integral_congr_ae (Filter.Eventually.of_forall fun θ => congrArg Complex.re
    (controlOp_form B U hu hc θ _ (controlOp_commute_Mtest B U hg θ)))

theorem signedMean_withControl_eq (hu : Uᴴ * U = 1)
    (hg : ∀ α, ∃ T, B.gen α = targetOp k T) (hc : ∀ θ, ∃ T, B.corr θ = targetOp k T) :
    (∫ θ, (star (correctedWithControl B U θ) ⬝ᵥ
      ((LC.outRefOp P fam.LA fam.LB (LC.parityZ S) * B.Mtest θ) *ᵥ
        correctedWithControl B U θ)).re ∂fam.μ) =
    ∫ θ, (star (B.w θ) ⬝ᵥ ((LC.outRefOp P fam.LA fam.LB (LC.parityZ S) * B.Mtest θ) *ᵥ
      B.w θ)).re ∂fam.μ :=
  integral_congr_ae (Filter.Eventually.of_forall fun θ => congrArg Complex.re
    (controlOp_form B U hu hc θ _ ((controlOp_commute_target B U S.Zh _).mul_right
      (controlOp_commute_Mtest B U hg θ))))

end
end Indefinite.LApp.LowFull
