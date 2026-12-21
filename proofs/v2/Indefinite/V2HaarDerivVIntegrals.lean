import Indefinite.V2HaarDerivVCommon

/-!
# Integrability of the sampled variation terms

For each fixed design and scale the protocol and every inserted derivative are
continuous functions of the hidden rotations. Compactness supplies integrability
of all seven squared norms used in the V and G estimates.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

set_option maxHeartbeats 1200000 in
/-- Integrability of the three V cases and their combinations with G. -/
theorem integrable_derivVG_terms (des : Design (TC.Dat k)) (a p : ℝ) :
    Integrable (fun θ => ∑ ω, ‖derivDV_lt P S des a a p θ ω‖ ^ 2) (LC.haar2 k) ∧
    Integrable (fun θ => ∑ ω, ‖derivDV_gt P S des a a p θ ω‖ ^ 2) (LC.haar2 k) ∧
    Integrable (fun θ => ∑ ω, ‖(derivDV_eq P S des a a p θ + derivDG_B_lt P S des a p θ) ω‖ ^ 2) (LC.haar2 k) ∧
    Integrable (fun θ => ∑ ω, ‖(derivDV P S des a a p θ + derivDG_B_lt P S des a p θ) ω‖ ^ 2) (LC.haar2 k) ∧
    Integrable (fun θ => ∑ ω, ‖derivDG_B_gt P S des a p θ ω‖ ^ 2) (LC.haar2 k) ∧
    Integrable (fun θ => ∑ ω, ‖derivDG_A P S des a p θ ω‖ ^ 2) (LC.haar2 k) ∧
    Integrable (fun θ => ∑ ω, ‖(derivDV P S des a a p θ + derivDG P S des a p θ) ω‖ ^ 2) (LC.haar2 k) := by
  have hcont_gate : Continuous (fun U : Matrix.unitaryGroup (LC.Bits k) ℂ => (U : CMatrix (TC.Dat k))) :=
    continuous_subtype_val
  have hcont_pair : ∀ (f : LC.Theta2 k → LC.Pair (LC.Bits k)),
      Continuous f → ∀ h : Fin 2, Continuous fun θ => LC.gate2 (f θ) h := fun f hf h => by
    fin_cases h
    · exact hcont_gate.comp (continuous_fst.comp hf)
    · exact hcont_gate.comp (continuous_snd.comp hf)
  have hcont_G : ∀ h, Continuous fun θ : LC.Theta2 k => LC.gate2 θ.G h :=
    hcont_pair (fun θ => θ.G) (continuous_fst.comp continuous_fst)
  have hcont_U : ∀ h, Continuous fun θ : LC.Theta2 k => LC.gate2 θ.U h :=
    hcont_pair (fun θ => θ.U) (continuous_snd.comp continuous_fst)
  have hcont_V : ∀ h, Continuous fun θ : LC.Theta2 k => LC.gate2 θ.V h :=
    hcont_pair (fun θ => θ.V) (continuous_fst.comp continuous_snd)
  have hcont_mul : ∀ {α β γ : Type} [Fintype β]
      (A : LC.Theta2 k → Matrix α β ℂ) (B : LC.Theta2 k → Matrix β γ ℂ),
      Continuous A → Continuous B → Continuous fun θ => A θ * B θ := fun A B hA hB =>
    continuous_matrix fun i j => by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun l _ =>
        ((continuous_apply_apply i l).comp hA).mul ((continuous_apply_apply l j).comp hB)
  have hcont_rotGen : ∀ (x : TC.Path) (R : LC.Theta2 k → Fin 2 → CMatrix (TC.Dat k))
      (hR : ∀ h, Continuous fun θ => R θ h) (M : CMatrix (TC.Dat k)),
      Continuous fun θ => LC.rotGen S x (R θ) M := fun x R hR M => by
    unfold LC.rotGen
    refine continuous_finsetSum _ fun h _ => Continuous.smul continuous_const ?_
    have hcore : Continuous fun θ => R θ h * M * (R θ h)ᴴ :=
      hcont_mul _ _ (hcont_mul _ _ (hR h) continuous_const)
        (continuous_matrix fun i j => continuous_star.comp ((continuous_apply_apply j i).comp (hR h)))
    exact continuous_matrix fun i j => by
      rcases S.lvl_or_unusedLvl i with ⟨xi, hi, ui, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl j with ⟨xj, hj, uj, rfl⟩ | ⟨b, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
        exact continuous_const.mul (continuous_const.mul ((continuous_apply_apply ui uj).comp hcore))
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
  have hcont_kron1 : ∀ {α β : Type} [DecidableEq β]
      (A : LC.Theta2 k → CMatrix α), Continuous A →
      Continuous fun θ => A θ ⊗ₖ (1 : CMatrix β) := fun A hA =>
    continuous_matrix fun p q => by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
      exact ((continuous_apply_apply p.1 q.1).comp hA).mul continuous_const
  have hcont_dV : ∀ H, Continuous fun θ => derivDVB_v S H θ := fun H =>
    hcont_mul _ _ (hcont_kron1 _ (hcont_rotGen .zero _ hcont_V _)) (LC.continuous_boxB2 S)
  have hcont_dG_A : ∀ L, Continuous fun θ => derivDVA_g S p L θ := fun L =>
    hcont_mul _ _ (Continuous.neg (hcont_kron1 _ (hcont_rotGen .one
      (fun θ h => (LC.gate2 θ.G h)ᴴ)
      (fun h => continuous_matrix fun i j => continuous_star.comp ((continuous_apply_apply j i).comp (hcont_G h))) _)))
      (LC.continuous_boxA2 S p 0 0 0)
  have hcont_dG_B : ∀ L, Continuous fun θ => derivDVB_g S L θ := fun L =>
    hcont_mul _ _ (LC.continuous_boxB2 S) (hcont_rotGen .one
      (fun θ h => (LC.gate2 θ.G h)ᴴ)
      (fun h => continuous_matrix fun i j => continuous_star.comp ((continuous_apply_apply j i).comp (hcont_G h))) _)
  have hcont_slot : ∀ (i : Fin P.L)
      (FA FB : LC.Theta2 k → Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ),
      Continuous FA → Continuous FB →
      Continuous fun θ => LC.slotOp P (LC.Ref k) (FA θ) (FB θ) i := fun i FA FB hFA hFB =>
    continuous_matrix fun ω' ω => by
      simp only [LC.slotOp_apply]; split_ifs
      · cases ω'.2.2 i with
        | none => exact continuous_const
        | some l => cases l with
          | inl a => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                     · exact (continuous_apply_apply (ω'.1.1, a) ω.1.1).comp hFA
                     · exact continuous_const
          | inr b => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                     · exact continuous_const
                     · exact (continuous_apply_apply (ω'.1.1, b) ω.1.1).comp hFB
      · exact continuous_const
  have hcont_runWith_insAt : ∀ (i : Fin P.L)
      (E : LC.Theta2 k → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
      Continuous E →
      Continuous fun θ => LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.insAt P i (E θ)) (LC.basisInput S false) := fun i E hE => by
    have hhist : ∀ t : ℕ, Continuous fun θ =>
        LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)))
          (LC.basisInput S false) t := fun t => by
      induction t with
      | zero => simp only [LC.historyWith_zero]; exact continuous_const
      | succ t ih =>
        by_cases ht : t < P.L
        · simp_rw [LC.historyWith_succ P _ _ ht]
          have hstep : Continuous fun θ =>
              LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)) ⟨t, ht⟩ := by
            by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
            · simpa only [LC.insOps, LC.insAt, if_pos hti, Option.getD_some] using hE
            · simpa only [LC.insOps, LC.insAt, if_neg hti, Option.getD_none] using
                hcont_slot ⟨t, ht⟩ _ _ (LC.continuous_boxA2 S p 0 0 0) (LC.continuous_boxB2 S)
          have hmv : Continuous fun θ =>
              LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)) ⟨t, ht⟩ *ᵥ
                LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                  (LC.insAt P i (E θ))) (LC.basisInput S false) t :=
            continuous_pi fun ω => by
              simp only [Matrix.mulVec, dotProduct]
              exact continuous_finsetSum _ fun ω' _ =>
                ((continuous_apply_apply ω ω').comp hstep).mul ((continuous_apply ω').comp ih)
          exact continuous_pi fun ω => by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum _ fun ω' _ =>
              continuous_const.mul ((continuous_apply ω').comp hmv)
        · simp_rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
    exact continuous_pi fun ω => by
      simp only [LC.runWith_def, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun ω' _ =>
        continuous_const.mul ((continuous_apply ω').comp (hhist P.L))
  have hcont_termV : ∀ (t i : Fin P.L) (H : LC.PIdx k),
      Continuous fun θ => LC.lift P (derivBV P des a a H t) *ᵥ
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
          (LC.basisInput S false) := fun t i H => by
    have hrun := hcont_runWith_insAt i _ (hcont_slot i (fun _ => 0) _ continuous_const (hcont_dV H))
    exact continuous_pi fun ω => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun ω' _ =>
        continuous_const.mul ((continuous_apply ω').comp hrun)
  have hcont_termG : ∀ (s t : Fin P.L) (L : LC.PIdx k),
      Continuous fun θ => LC.lift P (derivBG P des a L s) *ᵥ
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P t (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) t))
          (LC.basisInput S false) := fun s t L => by
    have hrun := hcont_runWith_insAt t _ (hcont_slot t _ _ (hcont_dG_A L) (hcont_dG_B L))
    exact continuous_pi fun ω => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun ω' _ =>
        continuous_const.mul ((continuous_apply ω').comp hrun)
  have hint_of_cont : ∀ (F : LC.Theta2 k → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      Continuous F → Integrable (fun θ => ∑ ω, ‖F θ ω‖ ^ 2) (LC.haar2 k) := fun F hF =>
    (continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hF).norm).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_B_lt : Continuous fun θ => derivDG_B_lt P S des a p θ :=
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun L _ => hcont_termG s t L
  have hcont_B_gt : Continuous fun θ => derivDG_B_gt P S des a p θ :=
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun L _ => hcont_termG s t L
  have hcont_A : Continuous fun θ => derivDG_A P S des a p θ :=
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun L _ => hcont_termG s i L
  have hcont_V : Continuous fun θ => derivDV P S des a a p θ := by
    have heq : (fun θ => derivDV P S des a a p θ) =
        fun θ => derivDV_lt P S des a a p θ +
          derivDV_gt P S des a a p θ +
          derivDV_eq P S des a a p θ := funext fun θ => derivDV_eq_add P S des _ _ _ θ
    rw [heq]
    exact ((continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun H _ => hcont_termV t i H).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun t _ =>
        continuous_finsetSum _ fun H _ => hcont_termV t i H)).add
      (continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun H _ => hcont_termV t t H)
  have hint_tot : Integrable (fun θ => ∑ ω,
      ‖(derivDV P S des a a p θ + derivDG P S des a p θ) ω‖ ^ 2)
      (LC.haar2 k) := by
    have heq : (fun θ => derivDG P S des a p θ) = fun θ =>
        derivDG_B_lt P S des a p θ + derivDG_B_gt P S des a p θ +
          derivDG_A P S des a p θ := funext fun θ => derivDG_eq_add P S des _ _ θ
    have hcont_G : Continuous fun θ => derivDG P S des a p θ := by
      rw [heq]; exact (hcont_B_lt.add hcont_B_gt).add hcont_A
    exact hint_of_cont _ (hcont_V.add hcont_G)
  have hint_1 := hint_of_cont _ (hcont_V.add hcont_B_lt)
  have hint_2 := hint_of_cont _ hcont_B_gt
  have hint_3 := hint_of_cont _ hcont_A
  have hint_lt : Integrable (fun θ => ∑ ω,
      ‖derivDV_lt P S des a a p θ ω‖ ^ 2) (LC.haar2 k) :=
    hint_of_cont _ (continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun H _ => hcont_termV t i H)
  have hint_gt : Integrable (fun θ => ∑ ω,
      ‖derivDV_gt P S des a a p θ ω‖ ^ 2) (LC.haar2 k) :=
    hint_of_cont _ (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun t _ =>
        continuous_finsetSum _ fun H _ => hcont_termV t i H)
  have hint_eq : Integrable (fun θ => ∑ ω,
      ‖(derivDV_eq P S des a a p θ +
        derivDG_B_lt P S des a p θ) ω‖ ^ 2) (LC.haar2 k) :=
    hint_of_cont _ ((continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun H _ => hcont_termV t t H).add
      (continuous_finsetSum _ fun s _ =>
        continuous_finsetSum _ fun t _ =>
          continuous_finsetSum _ fun L _ => hcont_termG s t L))
  exact ⟨hint_lt, hint_gt, hint_eq, hint_1, hint_2, hint_3, hint_tot⟩

end

end Indefinite.LApp.Sampled
