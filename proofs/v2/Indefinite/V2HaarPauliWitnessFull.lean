import Indefinite.V2HaarPauliWitnessPull
import Indefinite.V2HaarLowFullRecover
import Indefinite.V2HaarLowFullInstance

/-!
# Pauli coordinates on the full purified output

The projector consists solely of the target path-zero sector, tensored
with the identities on both the returned control and the reference. All
the quantitative properties will be required for this same unconditioned
test. The control is retained even if it has changed during the simulation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


variable {k D : ℕ} {S : TC.Sectors k D} {P : Protocol D}

/-- Apply U_h on path zero and the identity elsewhere for either returned
control. No projection on an output control value is present. -/
def fullReturnRotation (S : TC.Sectors k D) (U : LC.Pair (TC.Dat k)) :
    CMatrix (ControlTarget D × LC.Ref k) :=
  let R : CMatrix (Fin D) :=
    (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (U.get h : CMatrix (TC.Dat k))) + (1 - S.pathProj .zero)
  ((1 : CMatrix (Fin 2)) ⊗ₖ R) ⊗ₖ (1 : CMatrix (LC.Ref k))

/-- Π H_F on the whole output and reference. -/
def fullReturnGenerator (S : TC.Sectors k D) (H : LC.PIdx k) :
    CMatrix (ControlTarget D × LC.Ref k) :=
  (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) *
    (((1 : CMatrix (Fin 2)) ⊗ₖ S.dataOp (LC.pauli H)) ⊗ₖ (1 : CMatrix (LC.Ref k)))

/-- The coefficients are independent of U and the nonidentity Pauli
generators use only the path projector. -/
def FullPauliWitness (I : TC.CenteredTestInstance S P) : Prop :=
  PauliCoordinates (fun _ => fullReturnRotation S) (fun _ => fullReturnGenerator S) I

theorem lowGen_eq_fullReturnGenerator (S : TC.Sectors k D) (H : LC.PIdx k) :
    LApp.LowFull.lowGen S H = fullReturnGenerator S H := by
  simp only [LApp.LowFull.lowGen, LApp.LowFull.lowGenOut, fullReturnGenerator,
    TC.Sectors.pathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    S.coreOp_mul_dataOp, Matrix.one_mul]

theorem low_full_pauli_witness {p η : ℝ} {π : Bool}
    (T : TC.LowTest S p η P π) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ H t (θ θ' : LC.Theta1 k (TC.Dat k)), θ.1 = θ'.1 →
      T.coeff H t θ = T.coeff H t θ') :
    FullPauliWitness (LApp.LowFull.toCenteredTestInstance T hp hη hp hη ⟨zero_le_one, le_rfl⟩) := by
  let μ := LC.haarPair (TC.Dat k)
  let ν := TC.haarTriple (TC.Dat k) (TC.Dat k)
  let R := LC.Pair (TC.Dat k)
  let Y := TC.HiddenTriple (TC.Dat k) (TC.Dat k)
  have hs : MeasurePreserving (@Prod.swap (R × R) Y) ((μ.prod μ).prod ν) (ν.prod (μ.prod μ)) :=
    Measure.measurePreserving_swap
  cases π
  · let e := (Equiv.prodComm (R × R) Y).trans
      (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodComm R R))
    have hswap : MeasurePreserving (@Prod.swap R R) (μ.prod μ) (μ.prod μ) :=
      Measure.measurePreserving_swap
    refine ⟨Equiv.refl _, R, Y, inferInstance, inferInstance, μ, ν, e,
      inferInstance, inferInstance, ((MeasurePreserving.id ν).prod hswap).comp hs, ?_,
      fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
    · exact fun H => lowGen_eq_fullReturnGenerator S H.1
    · exact fun H t _ _ _ _ => hc H t _ _ rfl
  · refine ⟨Equiv.refl _, R, Y, inferInstance, inferInstance, μ, ν, Equiv.prodComm (R × R) Y,
      inferInstance, inferInstance, hs, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
    · exact fun H => lowGen_eq_fullReturnGenerator S H.1
    · exact fun H t _ _ _ _ => hc H t _ _ rfl

/-- Pull back and rescale a tagged test whose coefficients depend only on
the hidden triple. This includes both choices of requested order. -/
theorem pullback_low_pauli_full {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Ckt : Protocol D) (π : Bool)
    (T_low : TC.LowTest S p η
      (postComposeProtocol
        (wrapProtocol (lowCoherentGadget S p hp) (lowCoherentGadget S p hp) Ckt)
        (recoverChKraus S) (recoverChKraus_complete S)) π)
    (hc : ∀ H t (θ θ' : LC.Theta1 k (TC.Dat k)), θ.1 = θ'.1 →
      T_low.coeff H t θ = T_low.coeff H t θ')
    (c : ℝ) :
    let GA := lowCoherentGadget S p hp
    let P_wrap := wrapProtocol GA GA Ckt
    let P'_low := postComposeProtocol P_wrap (recoverChKraus S) (recoverChKraus_complete S)
    let I' : TC.CenteredTestInstance S P'_low :=
      (LApp.LowFull.toCenteredTestInstance T_low hp hη hp hη ⟨zero_le_one, le_rfl⟩).smul c
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily GA GA (LC.fam1Eq S p η hp hη) ∧
      FullPauliWitness I ∧ I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
  intro GA P_wrap P'_low I'
  haveI : Nonempty P'_low.Mem := nonempty_mem_of_protocol P'_low
  let W_post := postIsoMat P_wrap (recoverChKraus S) (recoverChKraus_complete S)
    (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W_wrap := wrapIsoMat GA GA Ckt
    (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W := W_post * W_wrap
  have hW_iso : Wᴴ * W = 1 := by
    calc (W_post * W_wrap)ᴴ * (W_post * W_wrap)
        = W_wrapᴴ * (W_postᴴ * W_post) * W_wrap := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W_wrapᴴ * W_wrap := by rw [postIsoMat_iso, Matrix.mul_one]
      _ = 1 := wrapIsoMat_iso GA GA Ckt
  have hW_out : ∀ (T : CMatrix (ControlTarget D)) (Q : CMatrix (LC.Ref k)),
      (∀ a, T * recoverChKraus S a = recoverChKraus S a * T) →
      LC.outRefOp P'_low I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GA.Anc) (T ⊗ₖ Q) := by
    intro T Q hcomm
    calc LC.outRefOp P'_low I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * (W_post * W_wrap)
        = (LC.outRefOp P'_low I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * W_post) * W_wrap :=
            (Matrix.mul_assoc _ _ _).symm
      _ = W_post * (LC.outRefOp P_wrap I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * W_wrap) := by
          rw [postIsoMat_outRefOp_of_comm P_wrap (recoverChKraus S) (recoverChKraus_complete S)
            T Q hcomm, Matrix.mul_assoc]
      _ = (W_post * W_wrap) * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GA.Anc) (T ⊗ₖ Q) := by
          rw [wrapIsoMat_outRefOp GA GA Ckt, Matrix.mul_assoc]
  exact pullback_pauli_test_of_isometry GA GA Ckt P'_low rfl (fun _ => rfl) I'
    (PauliCoordinates.smul (low_full_pauli_witness T_low hp hη hc) c) W
    hW_iso
    (fun θ => by
      change (W_post * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_final GA GA Ckt, postIsoMat_final])
    (fun α θ => by
      change (W_post * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_derivFinal GA GA Ckt, postIsoMat_derivFinal])
    (fun α t θ => by
      calc (W_post * W_wrap)ᴴ * LC.lift P'_low (I'.back.coeff α t θ) * (W_post * W_wrap)
          = W_wrapᴴ * (W_postᴴ * LC.lift P'_low (I'.back.coeff α t θ) * W_post) * W_wrap := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W_wrapᴴ * LC.lift P_wrap (I'.back.coeff α t θ) * W_wrap := by rw [postIsoMat_lift]
        _ = LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GA.Anc) (I'.back.coeff α t θ)) :=
              wrapIsoMat_lift GA GA Ckt _)
    (fun θ => hW_out (LApp.LowFull.lowCorrOut S π θ) 1 (LApp.LowFull.recoverChKraus_comm_lowCorrOut S π θ))
    (fun H => hW_out _ 1 (LApp.LowFull.recoverChKraus_comm_lowGenOut S H.1))
    (hW_out ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (LC.refQubitOp k !![1, 0; 0, -1])
      (recoverChKraus_comm_outZh S))
    (fun θ => LApp.LowFull.idealOut_wrap_fam1Eq_parity S hp hη π θ)

end

end Indefinite.V2
