import Batteries.Tactic.OpenPrivate
import Indefinite.LAppLemma10
import Indefinite.V2HaarOutputs
import Indefinite.V2HaarFiniteBasics

/-!
# Sampled output tests on the corrected final states

For both orders the action of the test from `WeightData` agrees exactly with
the operator whose Pauli decomposition and norm bounds are in `Indefinite.V2HaarOutputs`.
The common sampling record drives the two input filters and the pooled output filter.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open private LAppLemma10Aux.commute_diag_op2
  LAppLemma10Aux.commute_diag_ord_outRegs
  LAppLemma10Aux.commute_envRegOp_ord_pair
  LAppLemma10Aux.envRegOpRE_zero
  LAppLemma10Aux.envToRefEnv_wtOrdSignEnv
  LAppLemma10Aux.lift_envRegOpRE'
  LAppLemma10Aux.ordPairOp_one_commute_ordSignOp
  LAppLemma10Aux.ordProj_commute_ordSignOp
  LAppLemma10Aux.ordProj_mulVec_corr_final_eq
  LAppLemma10Aux.swap_ord_pair
  LAppLemma10Aux.wtOutRegs_eq_outRegs
  from Indefinite.LAppLemma10

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))

variable (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ)

/-- On `W.wFirst θ`, `W.Mfirst` agrees with `Sampled.MfirstOp` (with
`Pout = outRefOp (wtCtrlPathProj S 0)` and `θ = HP.a`). -/
theorem highWeightData_Mfirst_mulVec_eq (θ : LC.Theta2 k) :
    let W := highWeightData P S HP des hk hlam8 hc
    W.Mfirst *ᵥ W.wFirst θ =
      MfirstOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a HP.a
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)) *ᵥ W.wFirst θ := by
  intro W
  rw [LC.WeightData.Mfirst, MfirstOp, highWeightData_compressOut_eq P S HP des hk hlam8 hc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  set v := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ W.wFirst θ
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, LC.slotsA, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsA : P.pattern s = false
  swap
  · simp [hsA]
  by_cases hrs : r s = none
  · simp only [hsA, hrs, and_self, ↓reduceIte]
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
    have hfilt : (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t) ⊇
        (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2.2⟩
    rw [← Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htB : P.pattern t = true := ht.1
      have hrt : r t = none := ht.2.1
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
      refine congrArg _ ?_
      have hOs : LC.lift P (LC.envToRefEnv (W.oEnv s r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_pos hrs,
          LAppLemma10Aux.lift_envRegOpRE']
      have hOt : LC.lift P (LC.envToRefEnv (W.oEnv t r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_pos hrt,
          LAppLemma10Aux.lift_envRegOpRE']
      have hSs : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) s)) = slotSignOpCfg (k := k) s := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hSt : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) t)) = slotSignOpCfg (k := k) t := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hJs : LC.lift P (W.Jref s r) =
          Ji (LC.outRegs P S) des P.pattern HP.a s r .ref := by
        rw [highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r,
          ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
        simp only [Ji, sampleJ, LC.lift_smul,
          ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.ref : TC.Addr P.L) ≠ .out by simp)
            (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp)]
      have hJt : W.Jout t r =
          transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
            TC.Lens.Lawful.whole.fst.snd des HP.a .out t r :=
        highWeightData_Jout_B_eq P S HP des hk hlam8 hc htB r
      have hEst : LC.lift P (LC.envToRefEnv (W.Est s t r)) =
          EstSample (LC.outRegs P S) des P.pattern HP.a s t r := by
        rw [highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
          ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
        simp only [EstSample, sampleE, TC.Regs.bellAt, LC.lift_mul,
          ← LC.wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp),
          ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp)
            (show (TC.Addr.slotOut t : TC.Addr P.L) ≠ .out by simp)]
      simp only [LC.envToRefEnv_mul, LC.lift_mul, hOs, hOt, hSs, hSt, hJs, hJt, hEst]
      set Ps := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k)
      set Pt := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k)
      set Qs := ordSideOp P (LC.Ref k) k s
      set Qt := ordSideOp P (LC.Ref k) k t
      set Ss := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s
      set St := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t
      set Js := Ji (LC.outRegs P S) des P.pattern HP.a s r .ref
      set Jt := transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a .out t r
      set E := EstSample (LC.outRegs P S) des P.pattern HP.a s t r
      have ⟨hPs_op1, hQs_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S s
      have ⟨hPt_op1, hQt_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S t
      have hcTail : ∀ (M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
          (∀ a A, Commute M ((LC.outRegs P S).op1 a A)) → Commute M (Js * Jt * E) := fun M hM => by
        have h1 : Commute M Js := by
          dsimp only [Js, Ji, sampleJ]
          exact (LAppLemma10Aux.commute_diag_op2 S hM (by simp) _).smul_right _
        have h2 : Commute M Jt := by
          change Commute M (Ji (LC.outRegs P S) des P.pattern HP.a t r .out)
          dsimp only [Ji, sampleJ]
          exact (LAppLemma10Aux.commute_diag_op2 S hM (by simp) _).smul_right _
        have h3 : Commute M E := by
          dsimp only [E, EstSample, sampleE, TC.Regs.bellAt]
          have hst : s ≠ t := ne_of_lt ht.2.2
          exact ((hM _ _).mul_right
            (LAppLemma10Aux.commute_diag_op2 S hM (fun h => hst (TC.Addr.slotOut.inj h)) _)).mul_right
            (hM _ _)
        exact (h1.mul_right h2).mul_right h3
      have hPs_tail := hcTail Ps hPs_op1
      have hQs_tail := hcTail Qs hQs_op1
      have hPt_tail := hcTail Pt hPt_op1
      have hQt_tail := hcTail Qt hQt_op1
      have hPs_sig : Commute Ps (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hQs_sig : Commute Qs (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hPt_sig : Commute Pt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp)
      have hQt_sig : Commute Qt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _)
      have hPs_Qt : Commute Ps Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hQs_Qt : Commute Qs Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hrep_s : Ps *ᵥ v = Qs *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p false θ r s
      have hrep_t : Pt *ᵥ v = Qt *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p false θ r t
      have hSs_eq : slotSignOp P (LC.Ref k) s = Ss := rfl
      have hSt_eq : slotSignOp P (LC.Ref k) t = St := rfl
      have hcfg : TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd = LC.outRegs P S := rfl
      rw [hSs_eq, hSt_eq, hcfg]
      rw [show Ps * Pt * Ss * St * Js * Jt * E = Ps * (Pt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc],
        show Qs * Qt * Ss * St * Js * Jt * E = Qs * (Qt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc]]
      exact LAppLemma10Aux.swap_ord_pair Ps Pt Qs Qt (Ss * St) (Js * Jt * E) v
        hPs_sig hPs_tail hQs_sig hQs_tail hPt_sig hPt_tail hQt_sig hQt_tail
        hPs_Qt hQs_Qt hrep_s hrep_t
    · intro t ht hnot
      have hrt : r t ≠ none := fun hn => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.1, hn, ht.2⟩)
      rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
        LC.envToRefEnv_mul, LC.lift_mul,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_neg hrt,
        LAppLemma10Aux.envRegOpRE_zero]
      simp [LC.lift]
  · simp only [hrs, hsA, and_false, ↓reduceIte]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
      LC.envToRefEnv_mul, LC.lift_mul,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_neg hrs,
      LAppLemma10Aux.envRegOpRE_zero]
    simp [LC.lift]

/-- On `W.wSecond θ`, `W.Msecond` agrees with `Sampled.MsecondOp` (with
`Pout = outRefOp (wtCtrlPathProj S 1)` and `θ = HP.a`). -/
theorem highWeightData_Msecond_mulVec_eq (θ : LC.Theta2 k) :
    let W := highWeightData P S HP des hk hlam8 hc
    W.Msecond *ᵥ W.wSecond θ =
      MsecondOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a HP.a
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)) *ᵥ W.wSecond θ := by
  intro W
  rw [LC.WeightData.Msecond, MsecondOp, highWeightData_compressOut_eq P S HP des hk hlam8 hc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  set v := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ W.wSecond θ
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, LC.slotsA, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsA : P.pattern s = false
  swap
  · simp [hsA]
  by_cases hrs : r s = none
  · simp only [hsA, hrs, and_self, ↓reduceIte]
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
    have hfilt : (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t) ⊇
        (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2.2⟩
    rw [← Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htB : P.pattern t = true := ht.1
      have hrt : r t = none := ht.2.1
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
      refine congrArg _ ?_
      have hOs : LC.lift P (LC.envToRefEnv (W.oEnv s r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_pos hrs,
          LAppLemma10Aux.lift_envRegOpRE']
      have hOt : LC.lift P (LC.envToRefEnv (W.oEnv t r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_pos hrt,
          LAppLemma10Aux.lift_envRegOpRE']
      have hSs : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) s)) = slotSignOpCfg (k := k) s := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hSt : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) t)) = slotSignOpCfg (k := k) t := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hJs : W.Jout s r =
          Ji (LC.outRegs P S) des P.pattern HP.a s r .out :=
        highWeightData_Jout_A_eq P S HP des hk hlam8 hc hsA r
      have hJt : LC.lift P (W.Jref t r) =
          transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
            TC.Lens.Lawful.whole.fst.snd des HP.a .ref t r := by
        rw [highWeightData_Jref_B_eq P S HP des hk hlam8 hc htB r]
        exact lift_transJRef P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a t r
      have hEst : LC.lift P (LC.envToRefEnv (W.Est s t r)) =
          EstSample (LC.outRegs P S) des P.pattern HP.a s t r := by
        rw [highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
          ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
        simp only [EstSample, sampleE, TC.Regs.bellAt, LC.lift_mul,
          ← LC.wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp),
          ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp)
            (show (TC.Addr.slotOut t : TC.Addr P.L) ≠ .out by simp)]
      simp only [LC.envToRefEnv_mul, LC.lift_mul, hOs, hOt, hSs, hSt, hJs, hJt, hEst]
      set Ps := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k)
      set Pt := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k)
      set Qs := ordSideOp P (LC.Ref k) k s
      set Qt := ordSideOp P (LC.Ref k) k t
      set Ss := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s
      set St := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t
      set Js := Ji (LC.outRegs P S) des P.pattern HP.a s r .out
      set Jt := transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a .ref t r
      set E := EstSample (LC.outRegs P S) des P.pattern HP.a s t r
      have ⟨hPs_op1, hQs_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S s
      have ⟨hPt_op1, hQt_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S t
      have hcTail : ∀ (M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
          (∀ a A, Commute M ((LC.outRegs P S).op1 a A)) → Commute M (Js * Jt * E) := fun M hM => by
        have h1 : Commute M Js := by
          dsimp only [Js, Ji, sampleJ]
          exact (LAppLemma10Aux.commute_diag_op2 S hM (by simp) _).smul_right _
        have h2 : Commute M Jt := by
          change Commute M (Ji (LC.outRegs P S) des P.pattern HP.a t r .ref)
          dsimp only [Ji, sampleJ]
          exact (LAppLemma10Aux.commute_diag_op2 S hM (by simp) _).smul_right _
        have h3 : Commute M E := by
          dsimp only [E, EstSample, sampleE, TC.Regs.bellAt]
          have hst : s ≠ t := ne_of_lt ht.2.2
          exact ((hM _ _).mul_right
            (LAppLemma10Aux.commute_diag_op2 S hM (fun h => hst (TC.Addr.slotOut.inj h)) _)).mul_right
            (hM _ _)
        exact (h1.mul_right h2).mul_right h3
      have hPs_tail := hcTail Ps hPs_op1
      have hQs_tail := hcTail Qs hQs_op1
      have hPt_tail := hcTail Pt hPt_op1
      have hQt_tail := hcTail Qt hQt_op1
      have hPs_sig : Commute Ps (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hQs_sig : Commute Qs (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hPt_sig : Commute Pt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp)
      have hQt_sig : Commute Qt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _)
      have hPs_Qt : Commute Ps Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hQs_Qt : Commute Qs Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hrep_s : Ps *ᵥ v = Qs *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p true θ r s
      have hrep_t : Pt *ᵥ v = Qt *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p true θ r t
      have hSs_eq : slotSignOp P (LC.Ref k) s = Ss := rfl
      have hSt_eq : slotSignOp P (LC.Ref k) t = St := rfl
      have hcfg : TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd = LC.outRegs P S := rfl
      rw [hSs_eq, hSt_eq, hcfg]
      rw [show Ps * Pt * Ss * St * Js * (Jt * E) = Ps * (Pt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc],
        show Qs * Qt * Ss * St * Js * Jt * E = Qs * (Qt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc]]
      exact LAppLemma10Aux.swap_ord_pair Ps Pt Qs Qt (Ss * St) (Js * Jt * E) v
        hPs_sig hPs_tail hQs_sig hQs_tail hPt_sig hPt_tail hQt_sig hQt_tail
        hPs_Qt hQs_Qt hrep_s hrep_t
    · intro t ht hnot
      have hrt : r t ≠ none := fun hn => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.1, hn, ht.2⟩)
      rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
        LC.envToRefEnv_mul, LC.lift_mul,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_neg hrt,
        LAppLemma10Aux.envRegOpRE_zero]
      simp [LC.lift]
  · simp only [hrs, hsA, and_false, ↓reduceIte]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
      LC.envToRefEnv_mul, LC.lift_mul,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_neg hrs,
      LAppLemma10Aux.envRegOpRE_zero]
    simp [LC.lift]


/-- The first corrected output is bounded for each hidden pair of gates. -/
theorem highWeightData_Mfirst_pointwise (hlam : cs.lam ≤ 1 / 160) (θ : LC.Theta2 k) :
    let W := highWeightData P S HP des hk hlam8 hc
    Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b := by
  intro W
  rw [highWeightData_Mfirst_mulVec_eq P S HP des hk hlam8 hc θ]
  exact output_first_pt_le_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
    S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc hlam
    S (LC.highP_mem_Icc HP) 0 0 θ (LC.basisInput S false) (LC.basisInput_norm S false)
    (LC.wtCtrlPathProj S 0) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 0)
    (LC.wtCorrOut S false θ) (LAppLemma10Aux.wtCorrOut_unitary S false θ)

/-- The second corrected output is bounded for each hidden pair of gates. -/
theorem highWeightData_Msecond_pointwise (hlam : cs.lam ≤ 1 / 160) (θ : LC.Theta2 k) :
    let W := highWeightData P S HP des hk hlam8 hc
    Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro W
  rw [highWeightData_Msecond_mulVec_eq P S HP des hk hlam8 hc θ]
  exact output_second_pt_le_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
    S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc hlam
    S (LC.highP_mem_Icc HP) 0 0 θ (LC.basisInput S true) (LC.basisInput_norm S true)
    (LC.wtCtrlPathProj S 1) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 1)
    (LC.wtCorrOut S true θ) (LAppLemma10Aux.wtCorrOut_unitary S true θ)

end

end Indefinite.LApp.Sampled
