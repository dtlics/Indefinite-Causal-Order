import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarFiniteDefs
import Indefinite.V2HaarSampled

/-!
# Identities for the two sampled input lists

The actual sample record is shared by the observation operators. The reference and output
Bell tests and the input maps have one formula for both boxes. This identifies the mark score
and its variation with their previously estimated expressions.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open private
  LAppLemma10Aux.envToRefEnv_op1_slot
  LAppLemma10Aux.envToRefEnv_op2_slot
  LAppLemma10Aux.envToRefEnv_wtMarkSignEnv
  LAppLemma10Aux.envToRefEnv_wtOrdProjEnv
  LAppLemma10Aux.wtCtrlBotProj_zero_eq
  LAppLemma10Aux.wtOutRegs_eq_outRegs
  LAppLemma10Aux.wtRefEnvRegs_eq_markW
  from Indefinite.LAppLemma10

section ConcreteWeightData

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))

variable (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ)

theorem highWeightData_Cu :
    (highWeightData P S HP des hk hlam8 hc).Cu = highCu P HP des := rfl

theorem highWeightData_c :
    (highWeightData P S HP des hk hlam8 hc).c = highC P HP des := rfl

theorem highWeightData_tails :
    (highWeightData P S HP des hk hlam8 hc).tails = none := rfl

theorem highWeightData_dvW_eq (L : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvW L θ = markDvW P S HP.p L θ := rfl

theorem highWeightData_dvU_eq (H : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvU H θ = derivDvU P S HP.p H θ := rfl

theorem highWeightData_dvV_eq (H : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvV H θ = derivDvV P S HP.p H θ := rfl

theorem highWeightData_dvG_eq (L : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvG L θ = derivDvG P S HP.p L θ := rfl

theorem highWeightData_oEnv_eq (s : Fin P.L) (r : SampleSeq P.L des) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).oEnv s r) =
      envRegOpRE (R := LC.Ref k) s (if r s = none then ordProj k else 0) := by
  rw [LC.WeightData.oEnv, highWeightData_tails]
  by_cases h : r s = none
  · simp only [h, ↓reduceIte]
    exact LAppLemma10Aux.envToRefEnv_wtOrdProjEnv s
  · simp only [h, ↓reduceIte]
    split_ifs with h'
    · exact absurd h' h
    · ext ⟨a, κ'⟩ ⟨b, κ⟩; simp [LC.envToRefEnv, envRegOpRE]

theorem highWeightData_Jref_eq {s : Fin P.L}
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jref s r =
      Ji (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s r .ref := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn s := by simp
  rw [LC.WeightData.Jref, highWeightData_c, highWeightData_Cu]
  simp only [highC, highCu, Matrix.smul_mul, Matrix.one_mul,
    LC.envToRefEnv_smul, Ji, sampleJ, ci]
  rw [← LC.wtRefEnvRegs_op1_slotIn s _, (LC.wtRefEnvRegs P.L k).op1_mul_op2_right hne,
    (LC.wtRefEnvRegs P.L k).op2_mul_op1_right hne]

theorem highWeightData_Jref_A_eq {s : Fin P.L} (_hs : P.pattern s = false)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jref s r =
      Ji (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s r .ref :=
  highWeightData_Jref_eq P S HP des hk hlam8 hc (s := s) r

theorem highWeightData_Jref_B_eq {t : Fin P.L} (_ht : P.pattern t = true)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jref t r =
      transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a t r :=
  highWeightData_Jref_eq P S HP des hk hlam8 hc (s := t) r

theorem highWeightData_Jout_eq {s : Fin P.L}
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jout s r =
      Ji (LC.outRegs P S) des P.pattern HP.a s r .out := by
  have hne : (TC.Addr.out : TC.Addr P.L) ≠ .slotIn s := by simp
  rw [LC.WeightData.Jout, highWeightData_c, highWeightData_Cu,
    ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
  simp only [highC, highCu, Matrix.smul_mul, Matrix.one_mul,
    LC.envToRefEnv_smul, LC.lift_smul, Ji, sampleJ, ci]
  rw [← LC.wtRefEnvRegs_op1_slotIn s _,
    ← LC.wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp),
    (LC.wtOutRegs P S).op1_mul_op2_right hne,
    (LC.wtOutRegs P S).op2_mul_op1_right hne]

theorem highWeightData_Jout_A_eq {s : Fin P.L} (_hs : P.pattern s = false)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jout s r =
      Ji (LC.outRegs P S) des P.pattern HP.a s r .out :=
  highWeightData_Jout_eq P S HP des hk hlam8 hc (s := s) r

theorem highWeightData_Jout_B_eq {t : Fin P.L} (_ht : P.pattern t = true)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jout t r =
      transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a .out t r :=
  highWeightData_Jout_eq P S HP des hk hlam8 hc (s := t) r

theorem highWeightData_Est_eq (s t : Fin P.L) (r : SampleSeq P.L des) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Est s t r) =
      EstSample (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s t r := by
  have hR : (highWeightData P S HP des hk hlam8 hc).Rs s r = Rv des P.pattern HP.a s r :=
    LAppLemma10Aux.Rs_eq_normWeight (Cv_posDef des P.pattern HP.a s r)
  simp only [LC.WeightData.Est, LC.envToRefEnv_mul, hR, EstSample, sampleE, Rv, TC.Regs.bellAt]
  rw [LAppLemma10Aux.envToRefEnv_op1_slot ⟨s, Or.inr rfl⟩,
    LAppLemma10Aux.envToRefEnv_op2_slot ⟨s, Or.inr rfl⟩ ⟨t, Or.inr rfl⟩]

theorem highWeightData_Ui_eq {s : Fin P.L}
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ui s r M) =
      (LC.wtRefEnvRegs P.L k).op1 (.slotIn s) (Ui des P.pattern HP.a s r M) := by
  rw [LC.WeightData.Ui, highWeightData_c, highWeightData_Cu]
  simp only [highC, highCu, Matrix.smul_mul, Matrix.one_mul,
    ← (LC.wtEnvRegs P.L k).op1_mul, LC.envToRefEnv_smul, LC.wtRefEnvRegs_op1_slotIn,
    Ui, calibU, ci, (LC.wtRefEnvRegs P.L k).op1_smul]

theorem highWeightData_Ui_A_eq {s : Fin P.L} (_hs : P.pattern s = false)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ui s r M) =
      (LC.wtRefEnvRegs P.L k).op1 (.slotIn s) (Ui des P.pattern HP.a s r M) :=
  highWeightData_Ui_eq P S HP des hk hlam8 hc (s := s) r M

theorem highWeightData_Ui_B_eq {t : Fin P.L} (_ht : P.pattern t = true)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ui t r M) =
      transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a t r M :=
  highWeightData_Ui_eq P S HP des hk hlam8 hc (s := t) r M

theorem highWeightData_Ds_eq (s : Fin P.L) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ds s r M) =
      (LC.wtRefEnvRegs P.L k).op1 (.slotOut s) (Ds des P.pattern HP.a s r M) := by
  have hR : (highWeightData P S HP des hk hlam8 hc).Rs s r = Rv des P.pattern HP.a s r :=
    LAppLemma10Aux.Rs_eq_normWeight (Cv_posDef des P.pattern HP.a s r)
  simp only [LC.WeightData.Ds, hR, LC.wtRefEnvRegs_op1_slotOut, Ds, calibD, Rv]

theorem highWeightData_sampOut_eq (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).sampOut r =
      devOut P (LC.Ref k) (sampleDevice P.L des) r := by
  ext ⟨o', r', κ'⟩ ⟨o, r₀, κ⟩
  simp only [LC.WeightData.sampOut, LC.WeightData.sampRefEnv, LC.WeightData.sampEnv,
    LC.WeightData.sampEnvSet, highWeightData, LC.lift_apply, LC.envToRefEnv,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Finset.mem_univ, ↓reduceIte,
    devOut, sampleDevice]
  by_cases ho : o' = o <;> by_cases hr : r' = r₀ <;> simp [ho, hr]

theorem highWeightData_sampRefEnv_eq (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).sampRefEnv r =
      devOutRef (LC.Ref k) P.L des r := by
  ext ⟨r', κ'⟩ ⟨r₀, κ⟩
  simp only [LC.WeightData.sampRefEnv, LC.WeightData.sampEnv, LC.WeightData.sampEnvSet,
    highWeightData, LC.envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Finset.mem_univ, ↓reduceIte, devOutRef]

theorem highWeightData_compressOut_eq
    (f : SampleSeq P.L des → CMatrix (LC.OmegaOut2 P k)) :
    (highWeightData P S HP des hk hlam8 hc).compressOut f =
      ∑ r : SampleSeq P.L des,
        (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * f r *
          devOut P (LC.Ref k) (sampleDevice P.L des) r := by
  rw [LC.WeightData.compressOut]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [highWeightData_sampOut_eq P S HP des hk hlam8 hc r]

theorem highWeightData_compressRefEnv_eq
    (f : SampleSeq P.L des → CMatrix (LC.RefEnv2 P.L k)) :
    (highWeightData P S HP des hk hlam8 hc).compressRefEnv f =
      ∑ r : SampleSeq P.L des,
        (devOutRef (LC.Ref k) P.L des r)ᴴ * f r * devOutRef (LC.Ref k) P.L des r := by
  rw [LC.WeightData.compressRefEnv]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [highWeightData_sampRefEnv_eq P S HP des hk hlam8 hc r]

/-- `W.MW` equals `LAppMarkScore.weightedMarkTest`. -/
theorem highWeightData_MW_eq :
    (highWeightData P S HP des hk hlam8 hc).MW = weightedMarkTest P S des HP.a := by
  rw [LC.WeightData.MW, weightedMarkTest, LAppLemma10Aux.wtCtrlBotProj_zero_eq,
    highWeightData_compressOut_eq P S HP des hk hlam8 hc]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  refine congrArg (fun M => (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * M *
    devOut P (LC.Ref k) (sampleDevice P.L des) r) ?_
  rw [weightedMarkSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  rw [LC.lift_mul, LAppLemma10Aux.envToRefEnv_wtMarkSignEnv,
    highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r]
  have hJ : LC.lift P (Ji (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s r .ref) =
      Ji (LC.outRegs P S) des P.pattern HP.a s r .ref := by
    rw [← LAppLemma10Aux.wtOutRegs_eq_outRegs]
    simp only [Ji, sampleJ, LC.lift_smul,
      ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.ref : TC.Addr P.L) ≠ .out by simp)
        (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp)]
  rw [hJ, ← LAppLemma10Aux.wtOutRegs_eq_outRegs, TC.Regs.bellAt]

/-- `W.aStar` equals `LAppMarkScore.aStarMark` (using `weightedScorePt_eq_of_corr` and
`ctrlBotOut_mul_wtCorr_conjTranspose`). -/
theorem highWeightData_aStar_eq :
    (highWeightData P S HP des hk hlam8 hc).aStar = aStarMark P S des HP.a HP.p := by
  rw [LC.WeightData.aStar, aStarMark]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  rw [highWeightData_MW_eq P S HP des hk hlam8 hc]
  exact weightedScorePt_eq_of_corr P S des HP.a HP.p θ (LC.wtCorr S false θ)
    (LAppLemma10Aux.ctrlBotOut_mul_wtCorr_conjTranspose S θ)

/-- `W.DW θ` equals `LAppMarkW.markDW`. -/
theorem highWeightData_DW_eq (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).DW θ = markDW P S des HP.a HP.p θ := by
  rw [LC.WeightData.DW, markDW]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [highWeightData_dvW_eq P S HP des hk hlam8 hc L θ]
  refine congrArg (fun M => LC.lift P M *ᵥ markDvW P S HP.p L θ) ?_
  rw [LC.WeightData.BL, BL]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LC.WeightData.BW, markBW]
  split_ifs with hs
  · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [markBW_r, hs, ↓reduceIte, LAppLemma10Aux.envToRefEnv_wtMarkSignEnv,
      highWeightData_Jref_A_eq P S HP des hk hlam8 hc hs r]
    have hdev : devOutRef (LC.Ref k) P.L des r = devOutRefEnv P.L des r := by
      ext ⟨r', κ'⟩ ⟨r₀, κ⟩
      simp [devOutRef, devOutRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    rw [hdev, ← LAppLemma10Aux.wtRefEnvRegs_eq_markW]
  · rfl

end ConcreteWeightData

end

end Indefinite.LApp.Sampled
