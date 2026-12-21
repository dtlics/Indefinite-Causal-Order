import Indefinite.LAppDerivUSupport
import Indefinite.V2HaarSupplyDefs

/-! # From one U-gate bound to the integral over hidden gates

Left invariance gives the integral for a single gate. Decompose the derivative
into the two summands indexed by `Fin 2`, then use the squared triangle bound.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp.Sampled
open Indefinite.LApp.LAppDerivUVAAux
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
set_option maxHeartbeats 1600000 in
private theorem derivU_h_F_cont (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (h₀ : Fin 2) :
    Continuous (fun θ : LC.Theta2 k => ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.insAt P i
                  (LC.slotOp P (LC.Ref k)
                    ((((Complex.I * (LC.flowSign h₀ : ℂ)) •
                        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
                        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2) := by
  have hcont : Continuous (fun θ : LC.Theta2 k =>
      ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
              (LC.basisInput S true))) := by
    refine continuous_finsetSum _ fun H _ => continuous_pi fun ω => by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun ω' _ => continuous_const.mul ?_
      have hsum : Continuous fun θ : LC.Theta2 k => ∑ i : Fin P.L,
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k)
              (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
            (LC.basisInput S true) := by
        refine continuous_finsetSum _ fun i _ => ?_
        have hcont_dA : Continuous (LAppDerivUVAAux.derivDVA_u_h S p h₀ H) := by
          have hU : Continuous fun θ : LC.Theta2 k => LC.gate2 θ.U h₀ := by
            fin_cases h₀
            · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
            · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
          have hU_ct : Continuous fun θ : LC.Theta2 k => (LC.gate2 θ.U h₀)ᴴ :=
            continuous_matrix fun a b => by
              simp only [Matrix.conjTranspose_apply]
              exact continuous_star.comp ((continuous_apply_apply b a).comp hU)
          have hprodU : Continuous fun θ : LC.Theta2 k =>
              LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ :=
            continuous_matrix fun a c => continuous_finsetSum _ fun b _ =>
              (continuous_finsetSum _ fun d _ =>
                ((continuous_apply_apply a d).comp hU).mul continuous_const).mul
                ((continuous_apply_apply b c).comp hU_ct)
          have hcore : Continuous fun θ : LC.Theta2 k =>
              (Complex.I * (LC.flowSign h₀ : ℂ)) •
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                  (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ) :=
            continuous_const.smul (continuous_matrix fun a b => by
              rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
              rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
              · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
                exact continuous_const.mul (continuous_const.mul ((continuous_apply_apply da db).comp hprodU))
              · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
              · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
              · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const)
          exact continuous_matrix fun a c => by
            simp only [LAppDerivUVAAux.derivDVA_u_h, Matrix.mul_apply, Matrix.kroneckerMap_apply]
            exact continuous_finsetSum _ fun b _ =>
              (((continuous_apply_apply a.1 b.1).comp hcore).mul continuous_const).mul
                ((continuous_apply_apply b c).comp (LC.continuous_boxA2 S p 0 0 0))
        have hhist : ∀ t : ℕ, Continuous fun θ =>
            LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i)))
              (LC.basisInput S true) t := fun t => by
          induction t with
          | zero => exact continuous_const
          | succ t ih =>
            by_cases ht : t < P.L
            · simp_rw [LC.historyWith_succ P _ _ ht]
              have hstep : Continuous fun θ =>
                  LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (LC.slotOp P (LC.Ref k)
                      (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i)) ⟨t, ht⟩ := by
                by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
                · simp only [LC.insOps, LC.insAt, if_pos hti, Option.getD_some]
                  refine continuous_matrix fun ω₁ ω₂ => by
                    simp only [LC.slotOp_apply]; split_ifs
                    · cases ω₁.2.2 i with
                      | none => exact continuous_const
                      | some l => cases l with
                        | inl a => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                                   · exact (continuous_apply_apply (ω₁.1.1, a) ω₂.1.1).comp hcont_dA
                                   · exact continuous_const
                        | inr b => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp'] <;> exact continuous_const
                    · exact continuous_const
                · simp only [LC.insOps, LC.insAt, if_neg hti, Option.getD_none]
                  refine continuous_matrix fun ω₁ ω₂ => by
                    simp only [LC.slotOp_apply]; split_ifs
                    · cases ω₁.2.2 ⟨t, ht⟩ with
                      | none => exact continuous_const
                      | some l => cases l with
                        | inl a => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                                   · exact (continuous_apply_apply (ω₁.1.1, a) ω₂.1.1).comp (LC.continuous_boxA2 S p 0 0 0)
                                   · exact continuous_const
                        | inr b => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                                   · exact continuous_const
                                   · exact (continuous_apply_apply (ω₁.1.1, b) ω₂.1.1).comp (LC.continuous_boxB2 S)
                    · exact continuous_const
              have hmv : Continuous fun θ =>
                  LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (LC.slotOp P (LC.Ref k)
                      (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i)) ⟨t, ht⟩ *ᵥ
                    LC.historyWith P _ (LC.basisInput S true) t :=
                continuous_pi fun ω₁ => continuous_finsetSum _ fun ω₂ _ =>
                  ((continuous_apply_apply ω₁ ω₂).comp hstep).mul ((continuous_apply ω₂).comp ih)
              exact continuous_pi fun ω₁ => continuous_finsetSum _ fun ω₂ _ =>
                continuous_const.mul ((continuous_apply ω₂).comp hmv)
            · simp_rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
        exact continuous_pi fun ω₁ => by
          simp only [LC.runWith_def, Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun ω₂ _ => continuous_const.mul ((continuous_apply ω₂).comp (hhist P.L))
      exact (continuous_apply ω').comp hsum
  exact continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hcont).norm).pow 2


/-- Squared bound with only one gate resampled, the others fixed. -/
def UGateBound (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (p : ℝ) : Prop :=
  ∀ (h₀ : Fin 2) (θ : LC.Theta2 k),
    ∫ U, ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k) ≤
      (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)

set_option maxHeartbeats 4000000 in
/-- Squared derivative bound for one of the two U gates. -/
theorem derivU_h_sq_le_of_gate (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (hGate : UGateBound P S des HP p) (h₀ : Fin 2) :
    ∫ θ, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.insAt P i
                  (LC.slotOp P (LC.Ref k)
                    ((((Complex.I * (LC.flowSign h₀ : ℂ)) •
                        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
                        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hF_cont := derivU_h_F_cont P S des HP (p := p) h₀
  change ∫ θ, ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2 ∂(LC.haar2 k) ≤
    (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)
  rw [LAppDerivUVAAux.integral_haar2_setThetaU k h₀
    (fun θ => ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2) hF_cont]
  have hper_θ := fun θ => hGate h₀ θ
  have hcont_inner : Continuous (fun θ : LC.Theta2 k =>
      ∫ U, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k)
                  (LAppDerivUVAAux.derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k)) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro θ
      refine (hF_cont.comp ?_).aestronglyMeasurable
      change Continuous (fun U : LC.U (LC.Bits k) => ((θ.1.1, if h₀ = 0 then (U, θ.1.2.2) else (θ.1.2.1, U)), θ.2))
      split_ifs
      · exact (continuous_const.prodMk (continuous_id.prodMk continuous_const)).prodMk continuous_const
      · exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk continuous_const
    · intro θ; exact Filter.Eventually.of_forall fun U => hC _ (Set.mem_univ _)
    · exact Filter.Eventually.of_forall fun U => hF_cont.comp (by
        change Continuous (fun θ : LC.Theta2 k => ((θ.1.1, if h₀ = 0 then (U, θ.1.2.2) else (θ.1.2.1, U)), θ.2))
        split_ifs
        · exact ((continuous_fst.comp continuous_fst).prodMk
            (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
        · exact ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)).prodMk continuous_snd)
  have h1 := integral_mono
    (hcont_inner.integrable_of_hasCompactSupport (μ := LC.haar2 k) (HasCompactSupport.of_compactSpace _))
    (integrable_const ((10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)))
    hper_θ
  rw [integral_const, probReal_univ, one_smul] at h1
  exact h1

/-- **Squared `L²` bound for `𝒟_U v_second`**:
`‖𝒟_U v_second‖₂² ≤ (10³² / λ³) (b³)`. -/
theorem derivU_sq_le_of_gate (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (hGate : UGateBound P S des HP p) :
    ∫ θ, ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 32 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
  let dA_h : Fin 2 → LC.PIdx k → LC.Theta2 k → Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ := fun h₀ H θ =>
    (((Complex.I * (LC.flowSign h₀ : ℂ)) •
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ
  let f : Fin 2 → LC.Theta2 k → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ := fun h₀ θ =>
    ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
        (∑ i : Fin P.L,
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) (dA_h h₀ H θ) 0 i))
            (LC.basisInput S true))
  have hrun_add : ∀ (θ : LC.Theta2 k) (i : Fin P.L)
      (M₁ M₂ : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
      LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (M₁ + M₂))
        (LC.basisInput S true) =
      LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
        (LC.basisInput S true) +
      LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂)
        (LC.basisInput S true) := by
    intro θ i M₁ M₂
    have hhist : ∀ t : ℕ,
        LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (M₁ + M₂))
          (LC.basisInput S true) t =
        if t ≤ (i : ℕ) then
          LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
            (LC.basisInput S true) t
        else
          LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
            (LC.basisInput S true) t +
          LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂)
            (LC.basisInput S true) t := by
      intro t
      induction t with
      | zero => simp [LC.runHist]
      | succ t ih =>
        by_cases ht : t < P.L
        · simp only [LC.runHist]
          rw [LC.historyWith_succ P _ _ ht]
          rw [show LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (M₁ + M₂)))
                (LC.basisInput S true) t = _ from ih]
          by_cases hle : t + 1 ≤ (i : ℕ)
          · have hlt : t < (i : ℕ) := by omega
            have hne : (⟨t, ht⟩ : Fin P.L) ≠ i := fun h => by
              have : t = (i : ℕ) := congrArg Fin.val h; omega
            rw [if_pos hle, if_pos hlt.le, LC.historyWith_succ P _ _ ht]
            simp only [LC.insOps, LC.insAt, if_neg hne, Option.getD_none, LC.runHist]
          · by_cases heq : t = (i : ℕ)
            · have hi : (⟨t, ht⟩ : Fin P.L) = i := Fin.ext heq
              have hsame : LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
                    (LC.basisInput S true) t =
                  LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂)
                    (LC.basisInput S true) t := by
                have hle_t : t ≤ (i : ℕ) := heq.le
                clear ih hle heq hi
                induction t with
                | zero => rfl
                | succ s ihs =>
                  have hs : s < P.L := by omega
                  have hne_s : (⟨s, hs⟩ : Fin P.L) ≠ i := fun h => by
                    have : s = (i : ℕ) := congrArg Fin.val h; omega
                  simp only [LC.runHist]
                  rw [LC.historyWith_succ P _ _ hs, LC.historyWith_succ P _ _ hs]
                  simp only [LC.insOps, LC.insAt, if_neg hne_s, Option.getD_none]
                  rw [show LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁))
                        (LC.basisInput S true) s =
                      LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂))
                        (LC.basisInput S true) s from ihs hs (by omega)]
              rw [if_neg hle, if_pos heq.le, LC.historyWith_succ P _ _ ht,
                LC.historyWith_succ P _ _ ht]
              simp only [LC.insOps, LC.insAt, if_pos hi, Option.getD_some, Matrix.add_mulVec,
                Matrix.mulVec_add, LC.runHist]
              rw [show LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁))
                    (LC.basisInput S true) t =
                  LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂))
                    (LC.basisInput S true) t from hsame]
            · have hgt : (i : ℕ) < t := by omega
              have hne : (⟨t, ht⟩ : Fin P.L) ≠ i := fun h => by
                have : t = (i : ℕ) := congrArg Fin.val h; omega
              rw [if_neg hle, if_neg (not_le.mpr hgt), LC.historyWith_succ P _ _ ht,
                LC.historyWith_succ P _ _ ht]
              simp only [LC.insOps, LC.insAt, if_neg hne, Option.getD_none, Matrix.mulVec_add,
                LC.runHist]
        · have hge : P.L ≤ t := not_lt.mp ht
          have hgt : ¬ (t ≤ (i : ℕ)) := by have := i.2; omega
          have hgt' : ¬ (t + 1 ≤ (i : ℕ)) := by omega
          simp only [LC.runHist]
          rw [LC.historyWith_succ_of_le P _ _ hge, LC.historyWith_succ_of_le P _ _ hge,
            LC.historyWith_succ_of_le P _ _ hge]
          simpa only [LC.runHist, if_neg hgt, if_neg hgt'] using ih
    rw [LC.runWith_def, LC.runWith_def, LC.runWith_def, hhist P.L,
      if_neg (not_le.mpr i.2), Matrix.mulVec_add]
  have hdecomp : ∀ θ : LC.Theta2 k,
      derivDU P S des HP.a HP.a p θ = f 0 θ + f 1 θ := by
    intro θ
    unfold derivDU derivDvU derivDVA_u
    simp only [f]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Matrix.mulVec_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ((LC.rotGen S .zero (LC.gate2 θ.U) (LC.pauli H) ⊗ₖ (1 : CMatrix (LC.Lab2 k))) *
          LC.boxA2 S p 0 0 0 θ) = dA_h 0 H θ + dA_h 1 H θ := by
      simp only [dA_h, LC.rotGen, Fin.sum_univ_two, Matrix.add_kronecker, Matrix.add_mul]
    rw [hsplit]
    have hslot : LC.slotOp P (LC.Ref k) (dA_h 0 H θ + dA_h 1 H θ)
          (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) i =
        LC.slotOp P (LC.Ref k) (dA_h 0 H θ) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) i +
        LC.slotOp P (LC.Ref k) (dA_h 1 H θ) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) i := by
      ext ω' ω
      simp only [LC.slotOp_apply, Matrix.add_apply]
      split_ifs
      · cases ω'.2.2 i with
        | none => simp
        | some l => cases l with
          | inl a => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
          | inr b => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
      · simp
    rw [hslot, hrun_add]
  have hcont_f : ∀ h₀ : Fin 2, Continuous (f h₀) := fun h₀ => by
    refine continuous_finsetSum _ fun H _ => ?_
    have hcont_dA : Continuous (dA_h h₀ H) := by
      have hU : Continuous fun θ : LC.Theta2 k => LC.gate2 θ.U h₀ := by
        fin_cases h₀
        · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
        · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
      have hU_ct : Continuous fun θ : LC.Theta2 k => (LC.gate2 θ.U h₀)ᴴ :=
        continuous_matrix fun a b => by
          simp only [Matrix.conjTranspose_apply]
          exact continuous_star.comp ((continuous_apply_apply b a).comp hU)
      have hprodU : Continuous fun θ : LC.Theta2 k =>
          LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ :=
        continuous_matrix fun a c => by
          simp only [Matrix.mul_apply]
          refine continuous_finsetSum _ fun b _ => ?_
          refine (continuous_finsetSum _ fun d _ =>
            ((continuous_apply_apply a d).comp hU).mul continuous_const).mul
            ((continuous_apply_apply b c).comp hU_ct)
      have hcore : Continuous fun θ : LC.Theta2 k =>
          (Complex.I * (LC.flowSign h₀ : ℂ)) •
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
              (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ) :=
        continuous_const.smul (continuous_matrix fun a b => by
          rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
          rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
          · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
            exact continuous_const.mul (continuous_const.mul
              ((continuous_apply_apply da db).comp hprodU))
          · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
          · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
          · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const)
      exact continuous_matrix fun a c => by
        simp only [dA_h, Matrix.mul_apply, Matrix.kroneckerMap_apply]
        exact continuous_finsetSum _ fun b _ =>
          (((continuous_apply_apply a.1 b.1).comp hcore).mul continuous_const).mul
            ((continuous_apply_apply b c).comp (LC.continuous_boxA2 S p 0 0 0))
    have hcont_runWith_insAt : ∀ (i : Fin P.L)
        (E : LC.Theta2 k → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
        Continuous E →
        Continuous fun θ => LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (E θ)) (LC.basisInput S true) := by
      intro i E hE
      have hhist : ∀ t : ℕ, Continuous fun θ =>
          LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)))
            (LC.basisInput S true) t := by
        intro t
        induction t with
        | zero => exact continuous_const
        | succ t ih =>
          by_cases ht : t < P.L
          · simp_rw [LC.historyWith_succ P _ _ ht]
            have hstep : Continuous fun θ =>
                LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)) ⟨t, ht⟩ := by
              by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
              · simpa only [LC.insOps, LC.insAt, if_pos hti, Option.getD_some] using hE
              · simp only [LC.insOps, LC.insAt, if_neg hti, Option.getD_none]
                refine continuous_matrix fun ω' ω => ?_
                simp only [LC.slotOp_apply]
                split_ifs
                · cases ω'.2.2 ⟨t, ht⟩ with
                  | none => exact continuous_const
                  | some l => cases l with
                    | inl a =>
                      cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                      · exact (continuous_apply_apply (ω'.1.1, a) ω.1.1).comp
                          (LC.continuous_boxA2 S p 0 0 0)
                      · exact continuous_const
                    | inr b =>
                      cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                      · exact continuous_const
                      · exact (continuous_apply_apply (ω'.1.1, b) ω.1.1).comp
                          (LC.continuous_boxB2 S)
                · exact continuous_const
            have hmv : Continuous fun θ =>
                LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)) ⟨t, ht⟩ *ᵥ
                  LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (E θ))) (LC.basisInput S true) t :=
              continuous_pi fun ω => by
                simp only [Matrix.mulVec, dotProduct]
                exact continuous_finsetSum _ fun ω' _ =>
                  ((continuous_apply_apply ω ω').comp hstep).mul ((continuous_apply ω').comp ih)
            exact continuous_pi fun ω => by
              simp only [Matrix.mulVec, dotProduct]
              exact continuous_finsetSum _ fun ω' _ =>
                continuous_const.mul ((continuous_apply ω').comp hmv)
          · simp_rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
            exact ih
      exact continuous_pi fun ω => by
        simp only [LC.runWith_def, Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun ω' _ =>
          continuous_const.mul ((continuous_apply ω').comp (hhist P.L))
    have hcont_sum : Continuous fun θ => ∑ i : Fin P.L,
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (LC.slotOp P (LC.Ref k) (dA_h h₀ H θ) 0 i))
          (LC.basisInput S true) :=
      continuous_finsetSum _ fun i _ =>
        hcont_runWith_insAt i _
          (continuous_matrix fun ω' ω => by
            simp only [LC.slotOp_apply]
            split_ifs
            · cases ω'.2.2 i with
              | none => exact continuous_const
              | some l => cases l with
                | inl a =>
                  cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                  · exact (continuous_apply_apply (ω'.1.1, a) ω.1.1).comp hcont_dA
                  · exact continuous_const
                | inr b =>
                  cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp'] <;>
                    exact continuous_const
            · exact continuous_const)
    exact continuous_pi fun ω => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun ω' _ =>
        continuous_const.mul ((continuous_apply ω').comp hcont_sum)
  have hint_f : ∀ h₀ : Fin 2, Integrable (fun θ => ∑ ω, ‖f h₀ θ ω‖ ^ 2) (LC.haar2 k) := fun h₀ =>
    (continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp (hcont_f h₀)).norm).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : Integrable (fun θ => ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2)
      (LC.haar2 k) := by
    have hcont : Continuous fun θ => derivDU P S des HP.a HP.a p θ := by
      have : derivDU P S des HP.a HP.a p = fun θ => f 0 θ + f 1 θ := funext hdecomp
      rw [this]; exact (hcont_f 0).add (hcont_f 1)
    exact (continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hcont).norm).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ θ : LC.Theta2 k,
      ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2 ≤
        2 * (∑ ω, ‖f 0 θ ω‖ ^ 2) + 2 * (∑ ω, ‖f 1 θ ω‖ ^ 2) := by
    intro θ
    rw [hdecomp θ]
    calc ∑ ω, ‖(f 0 θ + f 1 θ) ω‖ ^ 2
        ≤ ∑ ω, (2 * ‖f 0 θ ω‖ ^ 2 + 2 * ‖f 1 θ ω‖ ^ 2) := Finset.sum_le_sum fun ω _ => by
          rw [Pi.add_apply]
          have h1 := norm_add_le (f 0 θ ω) (f 1 θ ω)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖f 0 θ ω‖ - ‖f 1 θ ω‖)]
      _ = 2 * (∑ ω, ‖f 0 θ ω‖ ^ 2) + 2 * (∑ ω, ‖f 1 θ ω‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := integral_mono hint (((hint_f 0).const_mul 2).add ((hint_f 1).const_mul 2)) hpt
  dsimp only [Pi.add_apply] at h1
  rw [integral_add ((hint_f 0).const_mul 2) ((hint_f 1).const_mul 2), integral_const_mul,
    integral_const_mul] at h1
  have h0 := derivU_h_sq_le_of_gate P S des HP hGate 0
  have h2 := derivU_h_sq_le_of_gate P S des HP hGate 1
  have hpos : 0 ≤ HP.b * HP.b ^ 2 / cs.lam ^ 3 :=
    div_nonneg (mul_nonneg HP.b_pos.le (sq_nonneg HP.b)) (pow_nonneg cs.lam_pos.le 3)
  calc ∫ θ, ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ 2 * (10 ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)) +
          2 * (10 ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)) := by linarith
    _ = (4 * 10 ^ 31) * (HP.b * HP.b ^ 2 / cs.lam ^ 3) := by ring
    _ ≤ 10 ^ 32 * (HP.b * HP.b ^ 2 / cs.lam ^ 3) :=
        mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = 10 ^ 32 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by ring

end DerivU

end

end Indefinite.LApp.Sampled
