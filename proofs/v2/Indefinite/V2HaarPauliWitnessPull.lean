import Indefinite.V2HaarPauliWitness
import Indefinite.V2RecordPathZeroCore

/-!
# Reading a signed Pauli witness on the physical protocol

An isometry preserving the output correction, parity and generator transfers
the signed expectation exactly. Each norm can only decrease. The environment
compression of each slot coefficient is fixed before any hidden gate is drawn,
so it preserves independence from arbitrary replacement of the Haar pair.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


/-- Transport of both the Pauli coordinates and the signed expectation. -/
theorem pullback_pauli_test_of_isometry {k D : ℕ} {S : TC.Sectors k D}
    {rot : Bool → LC.Pair (TC.Dat k) → CMatrix (ControlTarget D × LC.Ref k)}
    {gen : Bool → LC.PIdx k → CMatrix (ControlTarget D × LC.Ref k)}
    (GA GB : CoherentGadget D) (Ckt P' : Protocol D) [Nonempty P'.Mem]
    (hL : P'.L = Ckt.L) (hpat : ∀ i : Fin Ckt.L, P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ = Ckt.pattern i)
    (I' : TC.CenteredTestInstance S P')
    (hI : PauliCoordinates rot gen I')
    (W : Matrix (LC.OmegaOut P' (LC.Ref k) I'.fam.LA I'.fam.LB)
      (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc)) ℂ)
    (hW_iso : Wᴴ * W = 1)
    (hW_final : ∀ θ,
      W *ᵥ LC.final Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ))
        (LC.basisInput S I'.π) =
      LC.final P' (I'.fam.VA θ) (I'.fam.VB θ) (LC.basisInput S I'.π))
    (hW_deriv : ∀ α θ,
      W *ᵥ LC.derivFinal Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ))
        (GA.wrapIso (I'.back.dVA α θ)) (GB.wrapIso (I'.back.dVB α θ)) (LC.basisInput S I'.π) =
      LC.derivFinal P' (I'.fam.VA θ) (I'.fam.VB θ)
        (I'.back.dVA α θ) (I'.back.dVB α θ) (LC.basisInput S I'.π))
    (hW_lift : ∀ α (t : Fin Ckt.L) θ,
      Wᴴ * LC.lift P' (I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ) * W =
      LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GB.Anc)
        (hL ▸ I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ)))
    (hW_corr : ∀ θ,
      LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))
    (hW_gen : ∀ α,
      LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α))
    (hW_parityZ :
      LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S))
    (hideal : ∀ θ,
      (I'.back.corr θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (I'.back.corr θ)ᴴ *
        LC.idealOut (GA.wrapIso_isometry (I'.fam.VA θ) (I'.fam.isoA θ))
          (GB.wrapIso_isometry (I'.fam.VB θ) (I'.fam.isoB θ))
          (LC.basisInput S I'.π)).trace = 0) :
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily GA GB I'.fam ∧
      PauliCoordinates rot gen I ∧ I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
  obtain ⟨backCkt, hcoeff, hflow, hgen, hcorr, hW_w, -, hW_Mtest, -, hd, hm⟩ :=
    pullback_explicit_test_of_isometry GA GB Ckt P' hL hpat I' W hW_iso hW_final hW_deriv
      hW_lift hW_corr hW_gen hideal
  let I : TC.CenteredTestInstance S Ckt :=
    { π := I'.π, fam := CoherentGadget.wrapFamily GA GB I'.fam, 𝒜 := I'.𝒜, back := backCkt }
  have hW_Mw : ∀ θ,
      (backCkt.Mtest θ :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) *ᵥ
        (backCkt.w θ :
          LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ) =
      Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := by
    intro θ
    rw [hW_Mtest θ]
    calc (Wᴴ * I'.back.Mtest θ * W) *ᵥ (backCkt.w θ : _)
        = (Wᴴ * I'.back.Mtest θ) *ᵥ (W *ᵥ (backCkt.w θ : _)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Wᴴ * I'.back.Mtest θ) *ᵥ I'.back.w θ := by rw [hW_w θ]
      _ = Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := (Matrix.mulVec_mulVec _ _ _).symm
  refine ⟨I, rfl, ?_, ?_, hd, hm⟩
  · obtain ⟨idx, X, Y, mx, my, μ, ν, e, hx, hy, he, hg, hr, hf, hc⟩ := hI
    refine ⟨idx, X, Y, mx, my, μ, ν, e, hx, hy, he, ?_, ?_, ?_, ?_⟩
    · exact fun a => (congrFun hgen a).trans (hg a)
    · exact fun U x y => (congrFun hcorr _).trans (hr U x y)
    · intro a z U x y
      exact (congrFun (congrFun (congrFun hflow a) z) _).trans (hf a z U x y)
    · intro a t U V x y
      change backCkt.coeff a t (e ((U,x),y)) = backCkt.coeff a t (e ((V,x),y))
      rw [hcoeff, hcoeff, hc]
  · -- `I.mean = I'.mean`
    unfold TC.CenteredTestInstance.mean
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have hpar_adj :
        Wᴴ * LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) =
        LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * Wᴴ := by
      have h := congrArg Matrix.conjTranspose hW_parityZ
      simp only [Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
        (LC.parityZ_isHermitian S).eq] at h
      exact h
    let wC : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ := backCkt.w θ
    let MC : CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc)) :=
      backCkt.Mtest θ
    have hMCw : MC *ᵥ wC = Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := hW_Mw θ
    have hWw : W *ᵥ wC = I'.back.w θ := hW_w θ
    have hdot :
        star wC ⬝ᵥ
          ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * MC) *ᵥ wC) =
        star (I'.back.w θ) ⬝ᵥ
          ((LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) *
            I'.back.Mtest θ) *ᵥ I'.back.w θ) := by
      calc star wC ⬝ᵥ
              ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * MC) *ᵥ wC)
          = star wC ⬝ᵥ
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) *ᵥ
                (MC *ᵥ wC)) := by
              rw [← Matrix.mulVec_mulVec]
        _ = star wC ⬝ᵥ
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) *ᵥ
                (Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ))) := by
              rw [hMCw]
        _ = star wC ⬝ᵥ
              ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * Wᴴ) *ᵥ
                (I'.back.Mtest θ *ᵥ I'.back.w θ)) := by
              rw [Matrix.mulVec_mulVec]
        _ = star wC ⬝ᵥ
              ((Wᴴ * LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S)) *ᵥ
                (I'.back.Mtest θ *ᵥ I'.back.w θ)) := by
              rw [← hpar_adj]
        _ = star wC ⬝ᵥ
              (Wᴴ *ᵥ (LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) *ᵥ
                (I'.back.Mtest θ *ᵥ I'.back.w θ))) := by
              rw [← Matrix.mulVec_mulVec]
        _ = star (W *ᵥ wC) ⬝ᵥ
              ((LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) * I'.back.Mtest θ) *ᵥ
                I'.back.w θ) := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (I'.back.w θ) ⬝ᵥ
              ((LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) * I'.back.Mtest θ) *ᵥ
                I'.back.w θ) := by rw [hWw]
    exact congrArg Complex.re hdot

end

end Indefinite.V2
