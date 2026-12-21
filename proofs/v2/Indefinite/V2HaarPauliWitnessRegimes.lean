import Indefinite.V2HaarPauliWitnessPull

/-!
# The two physical pullbacks of the backward test

The low-regime recovery preserves the sign observable and the path-zero
rotations. The high-regime bypass acts trivially on the initial Bell input.
In both cases the hidden parameters retain their product law.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


/-- Pull back and rescale a tagged test whose coefficients depend only on
the hidden triple. This includes both choices of requested order. -/
theorem pullback_low_pauli {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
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
      (T_low.toCenteredTestInstance hp hη hp hη ⟨zero_le_one, le_rfl⟩).smul c
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily GA GA (LC.fam1Eq S p η hp hη) ∧
      PauliWitness I ∧ I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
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
    ((low_pauli_witness T_low hp hη hc).smul c) W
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
    (fun θ => hW_out (TC.lowCorrOut S π θ) 1 (recoverChKraus_comm_lowCorrOut S π θ))
    (fun H => hW_out _ 1 (recoverChKraus_comm_lowGenOut S π H.1))
    (hW_out ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (LC.refQubitOp k !![1, 0; 0, -1])
      (recoverChKraus_comm_outZh S))
    (fun θ => idealOut_wrap_fam1Eq_parity S hp hη π θ)

/-- Pull back the physical marked family and retain the same terminal Haar
coordinates throughout the bypass. -/
theorem pullback_high_pauli {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    {rot : Bool → LC.Pair (TC.Dat k) → CMatrix (ControlTarget D × LC.Ref k)}
    {gen : Bool → LC.PIdx k → CMatrix (ControlTarget D × LC.Ref k)}
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (Ckt : Protocol D)
    (I' : TC.CenteredTestInstance S
      (bypassProtocol S (wrapProtocol (highCoherentGadget S) (CoherentGadget.id D) Ckt)))
    (hI : PauliCoordinates rot gen I')
    (hIfam : I'.fam = LC.fam2 S p τ H Y hp hτ) :
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily (highCoherentGadget S) (CoherentGadget.id D)
        (LC.fam2 S p τ H Y hp hτ) ∧
      PauliCoordinates rot gen I ∧ I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
  let GA := highCoherentGadget S
  let GB := CoherentGadget.id D
  let P_wrap := wrapProtocol GA GB Ckt
  let P'_high := bypassProtocol S P_wrap
  haveI : Nonempty P'_high.Mem := nonempty_mem_of_protocol P'_high
  let W_byp := bypassIsoMat S P_wrap (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W_wrap := wrapIsoMat GA GB Ckt (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W := W_byp * W_wrap
  have hW_iso : Wᴴ * W = 1 := by
    calc (W_byp * W_wrap)ᴴ * (W_byp * W_wrap)
        = W_wrapᴴ * (W_bypᴴ * W_byp) * W_wrap := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W_wrapᴴ * W_wrap := by rw [bypassIsoMat_iso, Matrix.mul_one]
      _ = 1 := wrapIsoMat_iso GA GB Ckt
  have hlive_ψ : ∀ (i : ControlTarget D) (r : LC.Ref k),
      ¬ (S.path i.2 = some .zero ∨ S.path i.2 = some .one) →
      LC.basisInput S I'.π (i, r) = 0 := fun i r h =>
    basisInput_eq_zero_of_ne_path_zero S I'.π i r (fun h0 => h (Or.inl h0))
  have hW_out : ∀ O : CMatrix (ControlTarget D × LC.Ref k),
      LC.outRefOp P'_high I'.fam.LA I'.fam.LB O * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) O := fun O => by
    calc LC.outRefOp P'_high I'.fam.LA I'.fam.LB O * (W_byp * W_wrap)
        = (LC.outRefOp P'_high I'.fam.LA I'.fam.LB O * W_byp) * W_wrap :=
            (Matrix.mul_assoc _ _ _).symm
      _ = W_byp * (LC.outRefOp P_wrap I'.fam.LA I'.fam.LB O * W_wrap) := by
          rw [bypassIsoMat_outRefOp S P_wrap O, Matrix.mul_assoc]
      _ = (W_byp * W_wrap) * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) O := by
          rw [wrapIsoMat_outRefOp GA GB Ckt O, Matrix.mul_assoc]
  obtain ⟨I, hfam, hpw, hmean, hD, hM⟩ := pullback_pauli_test_of_isometry GA GB Ckt P'_high
    rfl (fun _ => rfl) I' hI W hW_iso
    (fun θ => by
      change (W_byp * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_final GA GB Ckt,
        bypassIsoMat_final_of_live S P_wrap _ _ _ hlive_ψ])
    (fun α θ => by
      change (W_byp * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_derivFinal GA GB Ckt,
        bypassIsoMat_derivFinal_of_live S P_wrap _ _ _ _ _ hlive_ψ])
    (fun α t θ => by
      calc (W_byp * W_wrap)ᴴ * LC.lift P'_high (I'.back.coeff α t θ) * (W_byp * W_wrap)
          = W_wrapᴴ * (W_bypᴴ * LC.lift P'_high (I'.back.coeff α t θ) * W_byp) * W_wrap := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W_wrapᴴ * LC.lift P_wrap (I'.back.coeff α t θ) * W_wrap := by rw [bypassIsoMat_lift]
        _ = LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) (I'.back.coeff α t θ)) :=
              wrapIsoMat_lift GA GB Ckt _)
    (fun θ => hW_out (I'.back.corr θ))
    (fun α => hW_out (I'.back.gen α))
    (hW_out (LC.parityZ S))
    (fun θ => by
      rw [idealOut_wrap_fam2_eq_of_fam_eq S hp hp0 hτ H Y I'.π I'.fam hIfam θ]
      exact I'.back.ideal_parity θ)
  exact ⟨I, hfam.trans (congrArg (CoherentGadget.wrapFamily GA GB) hIfam), hpw, hmean, hD, hM⟩

end

end Indefinite.V2
