import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarFiniteBasics
import Indefinite.V2HaarSupplyDefs

/-!
# Derivative identities for the common-record weights
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open private
  LAppLemma10Aux.envToRefEnv_wtOrdSignEnv
  LAppLemma10Aux.wtRefEnvRegs_eq_uv
  from Indefinite.LAppLemma10

section ConcreteWeightData

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))

variable (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ)

/-- `W.DU θ` equals `LAppDerivUV.derivDU`. -/
theorem highWeightData_DU_eq (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).DU θ =
      derivDU P S des HP.a HP.a HP.p θ := by
  rw [LC.WeightData.DU, derivDU]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [highWeightData_dvU_eq P S HP des hk hlam8 hc H θ]
  refine congrArg (fun M => LC.lift P M *ᵥ derivDvU P S HP.p H θ) ?_
  rw [LC.WeightData.BUsum, derivBUsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LC.WeightData.BU, derivBU]
  split_ifs with ht
  · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg (fun M => (devOutRef (LC.Ref k) P.L des r)ᴴ * M *
      devOutRef (LC.Ref k) P.L des r) ?_
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2.1
    simp only [LC.envToRefEnv_mul, highWeightData_Ui_A_eq P S HP des hk hlam8 hc hsA r,
      highWeightData_Jref_B_eq P S HP des hk hlam8 hc ht r,
      highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc s r,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc t r,
      LAppLemma10Aux.envToRefEnv_wtOrdSignEnv]
    rw [← LAppLemma10Aux.wtRefEnvRegs_eq_uv]
  · rfl

/-- `W.DVG θ` equals `LAppDerivUV.derivDV + LAppDerivUV.derivDG`. -/
theorem highWeightData_DVG_eq (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).DVG θ =
      derivDV P S des HP.a HP.a HP.p θ + derivDG P S des HP.a HP.p θ := by
  rw [LC.WeightData.DVG]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [LC.WeightData.DV, derivDV]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [highWeightData_dvV_eq P S HP des hk hlam8 hc H θ]
    refine congrArg (fun M => LC.lift P M *ᵥ derivDvV P S HP.p H θ) ?_
    rw [LC.WeightData.BVsum, derivBVsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LC.WeightData.BV, derivBV]
    split_ifs with ht
    · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine congrArg (fun M => (devOutRef (LC.Ref k) P.L des r)ᴴ * M *
        devOutRef (LC.Ref k) P.L des r) ?_
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2.1
      simp only [LC.envToRefEnv_mul, highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r,
        highWeightData_Ui_B_eq P S HP des hk hlam8 hc ht r,
        highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc s r,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc t r,
        LAppLemma10Aux.envToRefEnv_wtOrdSignEnv]
      rw [← LAppLemma10Aux.wtRefEnvRegs_eq_uv]
      simp only [Matrix.mul_assoc]
    · rfl
  · rw [LC.WeightData.DG, derivDG]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [highWeightData_dvG_eq P S HP des hk hlam8 hc L θ]
    refine congrArg (fun M => LC.lift P M *ᵥ derivDvG P S HP.p L θ) ?_
    rw [LC.WeightData.BGsum, derivBGsum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LC.WeightData.BG, derivBG]
    split_ifs with hs
    · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [LC.envToRefEnv_mul, highWeightData_Jref_A_eq P S HP des hk hlam8 hc hs r,
        highWeightData_Ds_eq P S HP des hk hlam8 hc s r,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc s r,
        LAppLemma10Aux.envToRefEnv_wtOrdSignEnv]
      rw [← LAppLemma10Aux.wtRefEnvRegs_eq_uv]
    · rfl

end ConcreteWeightData

end

end Indefinite.LApp.Sampled
