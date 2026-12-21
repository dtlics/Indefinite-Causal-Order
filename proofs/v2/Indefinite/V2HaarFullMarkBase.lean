import Batteries.Tactic.OpenPrivate
import Indefinite.LAppLemma10
import Indefinite.V2HaarFullDefs
import Indefinite.V2HaarFiniteBasics

/-!
# Finite marked test with both returned control values

The bottom path projector and the output correction are both tensored
with the identity on the returned control. The sample device, scores on
the reference and boxes, and all derivative coefficients are unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section

variable {k D : ℕ}
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

open private highWeightData_compressOut_eq highWeightData_Jref_A_eq
  LAppLemma10Aux.envToRefEnv_wtMarkSignEnv LAppLemma10Aux.wtOutRegs_eq_outRegs
  from Indefinite.LAppLemma10
open private LAppMarkScoreAux.parityZ_mul_botOut from Indefinite.LAppMarkScore

/-- The marked-path term before inserting the sign comparison. -/
def markTestBoth (des : Design (TC.Dat k)) (a : ℝ) :
    CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
    ∑ r : SampleSeq P.L des,
      (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
        weightedMarkSum P S des a r *
        devOut P (LC.Ref k) (sampleDevice P.L des) r

/-- At a fixed draw, the weighted flag score uses the prescribed correction
on both values of the returned control. -/
def weightedScoreBothPt (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) : ℝ :=
  (star (corrected S p P false θ) ⬝ᵥ
    (weightedMarkOpFull P S des a *ᵥ corrected S p P false θ)).re

theorem parity_markTestBoth (des : Design (TC.Dat k)) (a : ℝ) :
    LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * markTestBoth P S des a =
      weightedMarkOpFull P S des a := by
  rw [markTestBoth, ← Matrix.mul_assoc, LC.outRefOp_mul,
    LAppMarkScoreAux.parityZ_mul_botOut, weightedMarkOpFull]

/-- The common-record coefficient agrees with the full marked-path operator. -/
theorem ofWeight_MW_eq_unequal {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8)
    (hc : P.CountLE HP.m HP.ℓ) :
    (ofWeight (highWeightData P S HP des hk hlam8 hc)).MW =
      markTestBoth P S des HP.a := by
  dsimp only [Coeff.MW, ofWeight]
  rw [markTestBoth, show ctrlBotProj S = botOut S from rfl,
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

/-- Equality of finite scores, with no discarded control subspace. -/
theorem aStar_eq_unequal {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    aStar S HP.p (ofWeight (highWeightData P S HP des hk lemma10Consts_lam_le_8 hc)) =
      ∫ θ, weightedScoreBothPt P S des HP.a HP.p θ ∂LC.haar2 k := by
  rw [aStar, ofWeight_MW_eq_unequal, parity_markTestBoth]
  rfl

/-- The common-record coefficient agrees with the full marked-path operator. -/
theorem ofWeight_MW_eq {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8)
    (hc : P.CountLE HP.m HP.ℓ) :
    (ofWeight (Sampled.highWeightData P S HP des hk hlam8 hc)).MW =
      markTestBoth P S des HP.a := by
  dsimp only [Coeff.MW, ofWeight]
  rw [markTestBoth, show ctrlBotProj S = botOut S from rfl,
    Sampled.highWeightData_compressOut_eq P S HP des hk hlam8 hc]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  refine congrArg (fun M => (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * M *
    devOut P (LC.Ref k) (sampleDevice P.L des) r) ?_
  rw [weightedMarkSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  rw [LC.lift_mul, LAppLemma10Aux.envToRefEnv_wtMarkSignEnv,
    Sampled.highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r]
  have hJ : LC.lift P (Ji (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s r .ref) =
      Ji (LC.outRegs P S) des P.pattern HP.a s r .ref := by
    rw [← LAppLemma10Aux.wtOutRegs_eq_outRegs]
    simp only [Ji, sampleJ, LC.lift_smul,
      ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.ref : TC.Addr P.L) ≠ .out by simp)
        (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp)]
  rw [hJ, ← LAppLemma10Aux.wtOutRegs_eq_outRegs, TC.Regs.bellAt]

/-- Equality of finite scores, with no discarded control subspace. -/
theorem aStar_eq {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    aStar S HP.p (ofWeight (Sampled.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc)) =
      ∫ θ, weightedScoreBothPt P S des HP.a HP.p θ ∂LC.haar2 k := by
  rw [aStar, ofWeight_MW_eq, parity_markTestBoth]
  rfl

end
end Indefinite.LApp.Haar.Full
