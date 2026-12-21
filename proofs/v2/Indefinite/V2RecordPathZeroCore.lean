import Indefinite.V2MixedBounds

/-!
# Transport of the tagged-pair witness

The lower bound uses an unsigned mean in Lemma 16 and a signed one in
Lemma 8. This strengthens the original isometry argument of V2MixedBounds
by retaining the actual coefficients and the pointwise operator relations.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section

/-- The expectation in Lemma 16, before multiplication by the parity sign. -/
def pathUnsigned {k D : ℕ} {S : TC.Sectors k D} {P : Protocol D} {π : Bool}
    {fam : LC.Family D} {A : Type} [Fintype A] (B : LC.BackwardData S P π fam A) : ℝ :=
  ∫ θ, (star (B.w θ) ⬝ᵥ (B.Mtest θ *ᵥ B.w θ)).re ∂fam.μ

private theorem path_lift_sum {D : ℕ} (P : Protocol D) {R LA LB : Type} {ι : Type*}
    [DecidableEq R] [DecidableEq LA] [DecidableEq LB]
    (s : Finset ι) (f : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    LC.lift P (∑ i ∈ s, f i) = ∑ i ∈ s, LC.lift P (f i) := by
  ext ω₁ ω₂
  simp only [LC.lift_apply, Matrix.sum_apply]
  split_ifs <;> simp

private theorem path_L2_le_of_sum_normSq_le {Θ : Type*} [MeasurableSpace Θ]
    {μ : MeasureTheory.Measure Θ} {α β : Type*} [Fintype α] [Fintype β]
    {f : Θ → α → ℂ} {g : Θ → β → ℂ}
    (hg : MeasureTheory.Integrable (fun θ => ∑ b : β, ‖g θ b‖ ^ 2) μ)
    (hle : ∀ θ, ∑ a : α, ‖f θ a‖ ^ 2 ≤ ∑ b : β, ‖g θ b‖ ^ 2) :
    LC.L2 μ f ≤ LC.L2 μ g :=
  Real.sqrt_le_sqrt (MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hg
    (Filter.Eventually.of_forall hle))

/-- Each coefficient acts as the record coefficient tensored with the
identity on the auxiliary registers. Both the mean of Lemma 16 and the
pointwise compression identities hold for this same centered test. -/
theorem pullback_explicit_test_of_isometry {k D : ℕ} {S : TC.Sectors k D}
    (GA GB : CoherentGadget D) (Ckt P' : Protocol D) [Nonempty P'.Mem]
    (hL : P'.L = Ckt.L) (hpat : ∀ i : Fin Ckt.L, P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ = Ckt.pattern i)
    (I' : TC.CenteredTestInstance S P')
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
    (hideal : ∀ θ,
      (I'.back.corr θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (I'.back.corr θ)ᴴ *
        LC.idealOut (GA.wrapIso_isometry (I'.fam.VA θ) (I'.fam.isoA θ))
          (GB.wrapIso_isometry (I'.fam.VB θ) (I'.fam.isoB θ))
          (LC.basisInput S I'.π)).trace = 0) :
    ∃ B : LC.BackwardData S Ckt I'.π (CoherentGadget.wrapFamily GA GB I'.fam) I'.𝒜,
      (∀ α (t : Fin Ckt.L) θ, B.coeff α t θ =
        pullbackTest (AncA := GA.Anc) (AncB := GB.Anc)
          (hL ▸ I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ)) ∧
      B.flow = I'.back.flow ∧ B.gen = I'.back.gen ∧ B.corr = I'.back.corr ∧
      (∀ θ, W *ᵥ B.w θ = I'.back.w θ) ∧
      (∀ θ, B.Dv θ = Wᴴ *ᵥ I'.back.Dv θ) ∧
      (∀ θ, B.Mtest θ = Wᴴ * I'.back.Mtest θ * W) ∧
      pathUnsigned B = pathUnsigned I'.back ∧
      LC.L2 I'.fam.μ B.Dv ≤ I'.normD ∧
      LC.L2 I'.fam.μ (fun θ => B.Mtest θ *ᵥ B.w θ) ≤ I'.normM := by
  letI : Nonempty (LC.Ref k) := ⟨(0, 0, 0)⟩
  let castCoeff (α : I'.𝒜) (t : Fin Ckt.L) (θ : I'.fam.Θ) :
      CMatrix (LC.Ref k × TC.Env Ckt.L (I'.fam.LA ⊕ I'.fam.LB)) :=
    hL ▸ I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ
  have hcast_herm : ∀ α t θ, (castCoeff α t θ).IsHermitian := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.herm α t θ
  have hcast_supp : ∀ α (t : Fin Ckt.L) θ, LC.SuppLE (t : ℕ) (castCoeff α t θ) := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.suppLE α t θ
  have hcast_core : ∀ α t θ,
      CenteredTestCore (Ckt.pattern t) (I'.fam.VA θ) (I'.fam.VB θ) t (castCoeff α t θ) := by
    intro α t θ
    have hpat' := hpat t
    cases Ckt; cases P'; dsimp only at hL hpat'; subst hL
    have hc := centeredTest_imp_core _ (I'.back.centered α t θ)
    dsimp only [castCoeff] at hc ⊢
    rw [Fin.eta] at hpat'
    rwa [hpat'] at hc
  have hcast_cont : ∀ α t, Continuous (castCoeff α t) := fun α t => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.continuous_coeff α t
  have hcast_refZ : ∀ α t θ,
      castCoeff α t θ * LC.refEnvZh' Ckt k I'.fam.LA I'.fam.LB =
        LC.refEnvZh' Ckt k I'.fam.LA I'.fam.LB * castCoeff α t θ := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.comm_refZ α t θ
  have hcast_refX : ∀ α t θ,
      castCoeff α t θ * LC.refEnvXh' Ckt k I'.fam.LA I'.fam.LB =
        LC.refEnvXh' Ckt k I'.fam.LA I'.fam.LB * castCoeff α t θ := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.comm_refX α t θ
  have hcast_outOnly : ∀ α t θ, Ckt.pattern t = LC.retBox I'.π → castCoeff α t θ = 0 := by
    intro α t θ ht
    have hpat' := hpat t
    cases Ckt; cases P'; dsimp only at hL; subst hL
    exact I'.back.outOnly α t θ (hpat'.trans ht)
  have hcast_inv : ∀ α t z θ, castCoeff α t (I'.back.flow α z θ) = castCoeff α t θ := by
    intro α t z θ
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.invariant α t z θ
  let backCkt : LC.BackwardData S Ckt I'.π (CoherentGadget.wrapFamily GA GB I'.fam) I'.𝒜 := {
    flow := I'.back.flow
    flow_mp := I'.back.flow_mp
    flow_zero := I'.back.flow_zero
    flow_add := I'.back.flow_add
    continuous_flow := I'.back.continuous_flow
    dVA := fun α θ => GA.wrapIso (I'.back.dVA α θ)
    dVB := fun α θ => GB.wrapIso (I'.back.dVB α θ)
    hasDerivAt_VA := fun α θ => GA.wrapIso_hasDerivAt (I'.back.hasDerivAt_VA α θ)
    hasDerivAt_VB := fun α θ => GB.wrapIso_hasDerivAt (I'.back.hasDerivAt_VB α θ)
    continuous_dVA := fun α => GA.continuous_wrapIso (I'.back.continuous_dVA α)
    continuous_dVB := fun α => GB.continuous_wrapIso (I'.back.continuous_dVB α)
    deriv_retOnly := fun α i θ hi => by
      have hi' : P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ ≠ LC.retBox I'.π := (hpat i).symm ▸ hi
      have h0 := slotOp_eq_zero_imp_box_eq_zero P' (I'.back.deriv_retOnly α ⟨i.1, hL.symm ▸ i.2⟩ θ hi')
      ext ω' ω
      simp only [LC.slotOp_apply, Matrix.zero_apply, TC.Protocol.slotKraus]
      split_ifs
      · cases hω : ω'.2.2 i with
        | none => rfl
        | some l =>
          simp only [Option.elim_some]
          cases hp : Ckt.pattern i
          · have hdA : I'.back.dVA α θ = 0 := h0.1 ((hpat i).trans hp)
            cases l with
            | inl la => simp [TC.Protocol.boxKraus, hdA, GA.wrapIso_zero, TC.krausOf_apply]; rfl
            | inr lb => simp [TC.Protocol.boxKraus]
          · have hdB : I'.back.dVB α θ = 0 := h0.2 ((hpat i).trans hp)
            cases l with
            | inl la => simp [TC.Protocol.boxKraus]
            | inr lb => simp [TC.Protocol.boxKraus, hdB, GB.wrapIso_zero, TC.krausOf_apply]; rfl
      · rfl
    deriv_centered := fun α i θ hi => by
      have hi' : P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ = LC.retBox I'.π := (hpat i).trans hi
      have h0 := slotOp_adj_mul_slotOp_eq_zero_iff P'
        (I'.back.deriv_centered α ⟨i.1, hL.symm ▸ i.2⟩ θ hi')
      exact centeredIns_of_adj_mul_eq_zero Ckt
        (fun hp => GA.wrapIso_conjTranspose_mul_eq_zero (I'.fam.VA θ) (I'.back.dVA α θ)
          (h0.1 ((hpat i).trans hp)))
        (fun hp => GB.wrapIso_conjTranspose_mul_eq_zero (I'.fam.VB θ) (I'.back.dVB α θ)
          (h0.2 ((hpat i).trans hp)))
    corr := I'.back.corr
    corr_unitary := I'.back.corr_unitary
    continuous_corr := I'.back.continuous_corr
    corr_outOnly := I'.back.corr_outOnly
    gen := I'.back.gen
    gen_isHermitian := I'.back.gen_isHermitian
    gen_comm_Zh := I'.back.gen_comm_Zh
    gen_outOnly := I'.back.gen_outOnly
    hasDerivAt_corr := I'.back.hasDerivAt_corr
    ideal_parity := hideal
    coeff := fun α t θ => pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) (castCoeff α t θ)
    herm := fun α t θ => pullbackTest_isHermitian (hcast_herm α t θ)
    suppLE := fun α t θ => pullbackTest_suppLE (hcast_supp α t θ)
    centered := fun α t θ => core_imp_centeredTest Ckt ((hcast_core α t θ).pullback GA GB)
    outOnly := fun α t θ ht => by rw [hcast_outOnly α t θ ht]; exact pullbackTest_zero
    invariant := fun α t z θ => by rw [hcast_inv α t z θ]
    continuous_coeff := fun α t => continuous_pullbackTest (hcast_cont α t)
    comm_refZ := fun α t θ => pullbackTest_comm_refEnvZh' Ckt (hcast_refZ α t θ)
    comm_refX := fun α t θ => pullbackTest_comm_refEnvXh' Ckt (hcast_refX α t θ)
  }
  have hBcoeff_lift : ∀ α θ,
      Wᴴ * LC.lift P' (I'.back.Bcoeff α θ) * W =
        (LC.lift Ckt (backCkt.Bcoeff α θ) :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) := by
    intro α θ
    have hsum_cast : LC.lift P' (I'.back.Bcoeff α θ) =
        ∑ t : Fin Ckt.L, LC.lift P' (I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ) := by
      unfold LC.BackwardData.Bcoeff
      have hfin : ∑ t : Fin P'.L, I'.back.coeff α t θ =
          ∑ t : Fin Ckt.L, I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ := by
        cases Ckt; cases P'; dsimp only at hL; subst hL; rfl
      rw [hfin, path_lift_sum]
    rw [hsum_cast, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hW_lift]
    change ∑ t : Fin Ckt.L, LC.lift Ckt (backCkt.coeff α t θ) = _
    rw [← path_lift_sum]
    rfl
  have hW_w : ∀ θ,
      W *ᵥ (backCkt.w θ : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ) =
        I'.back.w θ := by
    intro θ
    have hC_unit_P' := LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup P'
      (LA := I'.fam.LA) (LB := I'.fam.LB) (I'.back.corr_unitary θ)
    have hC_unit_Ckt := LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup Ckt
      (LA := I'.fam.LA × GA.Anc) (LB := I'.fam.LB × GB.Anc) (I'.back.corr_unitary θ)
    have hC_P' : (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ *
        LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC_unit_P'
    have hC_Ckt : LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ) *
        (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC_unit_Ckt
    have hcorr_adj :
        (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ * W =
        W * (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
      calc (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ * W
          = (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ * W * 1 := (Matrix.mul_one _).symm
        _ = (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ *
              (W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ)) *
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
            rw [← hC_Ckt]; simp only [Matrix.mul_assoc]
        _ = ((LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ *
              LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ)) * W *
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
            rw [← hW_corr θ]; simp only [Matrix.mul_assoc]
        _ = W * (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
            rw [hC_P', Matrix.one_mul]
    change W *ᵥ ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ *ᵥ
      LC.final Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ)) (LC.basisInput S I'.π)) = _
    rw [Matrix.mulVec_mulVec, ← hcorr_adj, ← Matrix.mulVec_mulVec, hW_final θ]
    rfl
  have hW_Dv : ∀ θ,
      (backCkt.Dv θ : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ) =
        Wᴴ *ᵥ I'.back.Dv θ := by
    intro θ
    change ∑ α, (LC.lift Ckt (backCkt.Bcoeff α θ) :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) *ᵥ
        LC.derivFinal Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ))
          (GA.wrapIso (I'.back.dVA α θ)) (GB.wrapIso (I'.back.dVB α θ)) (LC.basisInput S I'.π) =
      Wᴴ *ᵥ ∑ α, LC.lift P' (I'.back.Bcoeff α θ) *ᵥ
        LC.derivFinal P' (I'.fam.VA θ) (I'.fam.VB θ)
          (I'.back.dVA α θ) (I'.back.dVB α θ) (LC.basisInput S I'.π)
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hBcoeff_lift α θ]
    calc (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ) * W) *ᵥ _
        = (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ)) *ᵥ (W *ᵥ _) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ)) *ᵥ _ := by rw [hW_deriv α θ]
      _ = Wᴴ *ᵥ (LC.lift P' (I'.back.Bcoeff α θ) *ᵥ _) :=
            (Matrix.mulVec_mulVec _ _ _).symm
  have hW_Mtest : ∀ θ,
      (backCkt.Mtest θ :
        CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) =
        Wᴴ * I'.back.Mtest θ * W := by
    intro θ
    change ∑ α, LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) *
        (LC.lift Ckt (backCkt.Bcoeff α θ) :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) =
      Wᴴ * (∑ α, LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) *
        LC.lift P' (I'.back.Bcoeff α θ)) * W
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hgen_adj :
        Wᴴ * LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) =
        LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) * Wᴴ := by
      have h := congrArg Matrix.conjTranspose (hW_gen α)
      simp only [Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
        (I'.back.gen_isHermitian α).eq] at h
      exact h
    rw [← hBcoeff_lift α θ]
    calc LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) *
            (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ) * W)
        = (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) * Wᴴ) *
            LC.lift P' (I'.back.Bcoeff α θ) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) *
            LC.lift P' (I'.back.Bcoeff α θ)) * W := by
          rw [← hgen_adj]; simp only [Matrix.mul_assoc]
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
  refine ⟨backCkt, fun _ _ _ => rfl, rfl, rfl, rfl, hW_w, hW_Dv, hW_Mtest, ?_, ?_, ?_⟩
  · unfold pathUnsigned
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    apply congrArg Complex.re
    let wC : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ := backCkt.w θ
    let MC : CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc)) :=
      backCkt.Mtest θ
    have hMCw : MC *ᵥ wC = Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := hW_Mw θ
    have hWw : W *ᵥ wC = I'.back.w θ := hW_w θ
    calc star wC ⬝ᵥ (MC *ᵥ wC)
        = star wC ⬝ᵥ (Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ)) := by rw [hMCw]
      _ = star (W *ᵥ wC) ⬝ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star (I'.back.w θ) ⬝ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := by rw [hWw]
  · -- `I.normD ≤ I'.normD`
    unfold TC.CenteredTestInstance.normD
    refine path_L2_le_of_sum_normSq_le ?_ (fun θ => ?_)
    · have hc : Continuous fun θ => ∑ ω', ‖(I'.back.Dv θ) ω'‖ ^ 2 :=
        continuous_finsetSum _ fun ω' _ =>
          ((continuous_apply ω').comp I'.back.toResponseSetting.continuous_Dv).norm.pow 2
      exact LC.integrable_compact_of_continuous I'.fam.μ hc
    · change ∑ ω : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc),
          ‖(backCkt.Dv θ : _) ω‖ ^ 2 ≤ ∑ ω', ‖(I'.back.Dv θ) ω'‖ ^ 2
      rw [hW_Dv θ]
      exact sum_normSq_adj_mulVec_le_of_isometry W hW_iso (I'.back.Dv θ)
  · -- `I.normM ≤ I'.normM`
    unfold TC.CenteredTestInstance.normM
    refine path_L2_le_of_sum_normSq_le ?_ (fun θ => ?_)
    · have hc : Continuous fun θ => ∑ ω', ‖(I'.back.Mtest θ *ᵥ I'.back.w θ) ω'‖ ^ 2 :=
        continuous_finsetSum _ fun ω' _ =>
          ((continuous_apply ω').comp
            (I'.back.toResponseSetting.continuous_Mtest.matrix_mulVec
              I'.back.toResponseSetting.continuous_w)).norm.pow 2
      exact LC.integrable_compact_of_continuous I'.fam.μ hc
    · change ∑ ω : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc),
          ‖((backCkt.Mtest θ : _) *ᵥ (backCkt.w θ : _)) ω‖ ^ 2 ≤
          ∑ ω', ‖(I'.back.Mtest θ *ᵥ I'.back.w θ) ω'‖ ^ 2
      rw [hW_Mw θ]
      exact sum_normSq_adj_mulVec_le_of_isometry W hW_iso (I'.back.Mtest θ *ᵥ I'.back.w θ)

end

end Indefinite.V2
