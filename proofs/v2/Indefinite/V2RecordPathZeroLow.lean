import Indefinite.V2RecordPathZeroCore

/-!
# The low-regime restriction on the exact 6n-sector space

This specializes the pointwise transport to the two identical coherent slot
wrappers and the final flag reset. The original schedule is unchanged.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section

/-- The wrapped record protocol that supplies path-zero accuracy. -/
def pathRecord {k D : ℕ} (S : TC.Sectors k D) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (Ckt : Protocol D) : Protocol D :=
  postComposeProtocol
    (wrapProtocol (lowCoherentGadget S p hp) (lowCoherentGadget S p hp) Ckt)
    (recoverChKraus S) (recoverChKraus_complete S)

/-- The test lives on the original scheduled simulator. The gadget's
ancillas are spectators in the coefficient, and the unsigned mean is
unchanged before any scaling or insertion of parity. -/
theorem pullback_low_unsigned {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Ckt : Protocol D) (π : Bool)
    (T_low : TC.LowTest S p η
      (postComposeProtocol
        (wrapProtocol (lowCoherentGadget S p hp) (lowCoherentGadget S p hp) Ckt)
        (recoverChKraus S) (recoverChKraus_complete S)) π) :
    let GA := lowCoherentGadget S p hp
    let P_wrap := wrapProtocol GA GA Ckt
    let P'_low := postComposeProtocol P_wrap (recoverChKraus S) (recoverChKraus_complete S)
    let I' : TC.CenteredTestInstance S P'_low :=
      T_low.toCenteredTestInstance hp hη hp hη ⟨zero_le_one, le_rfl⟩
    ∃ B : LC.BackwardData S Ckt π
        (CoherentGadget.wrapFamily GA GA (LC.fam1Eq S p η hp hη)) {H : LC.PIdx k // H ≠ 0},
      (∀ H (t : Fin Ckt.L) θ, B.coeff H t θ =
        pullbackTest (AncA := GA.Anc) (AncB := GA.Anc) (T_low.coeff H t θ)) ∧
      (∀ H, B.flow H = TC.uFlowOf π H.1) ∧
      (∀ H, B.gen H = TC.lowGen S π H.1) ∧ B.corr = TC.lowCorr S π ∧
      pathUnsigned B = T_low.mean ∧
      LC.L2 (LC.mu1 k (TC.Dat k)) B.Dv ≤ T_low.normD ∧
      LC.L2 (LC.mu1 k (TC.Dat k)) (fun θ => B.Mtest θ *ᵥ B.w θ) ≤ T_low.normM ∧
      ∃ W : Matrix (LC.OmegaOut P'_low (LC.Ref k) I'.fam.LA I'.fam.LB)
          (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GA.Anc)) ℂ,
        Wᴴ * W = 1 ∧
        (∀ θ, W *ᵥ B.w θ = T_low.w θ) ∧
        (∀ θ, B.Dv θ = Wᴴ *ᵥ T_low.Dv θ) ∧
        (∀ θ, B.Mtest θ = Wᴴ * I'.back.Mtest θ * W) := by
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
  obtain ⟨B, hb, hflow, hgen, hcorr, hw, hdv, hm, hmean, hnD, hnM⟩ :=
    pullback_explicit_test_of_isometry GA GA Ckt P'_low rfl (fun _ => rfl) I' W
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
      (fun θ => idealOut_wrap_fam1Eq_parity S hp hη π θ)
  exact ⟨B, hb, fun H => congrFun hflow H, fun H => congrFun hgen H, hcorr,
    hmean, hnD, hnM, W, hW_iso, hw, hdv, hm⟩

end

end Indefinite.V2
