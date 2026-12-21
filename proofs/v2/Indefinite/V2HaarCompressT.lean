import Indefinite.V2HaarCompress
import Indefinite.V2HaarCompressTDefs

/-!
For the input insertion the same full-record expansion is available.
The input comparison only uses the A slots, so its value is unchanged
by the choice of normalization of the other list.
-/

set_option autoImplicit false
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : TC.Sectors k D} {p : ℝ}

theorem tOfWeight_eq_records (W : LC.WeightData S p P) :
    tOfWeight W =
      ∑ r, fun s => (W.sampRefEnv r)ᴴ * rawT (recordWeights W r) s * W.sampRefEnv r := by
  funext s
  rw [Finset.sum_apply]
  rfl

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
  (hc : P.CountLE HP.m HP.ℓ)

local notation "W₀" => Sampled.highWeightData P S HP des hk hlam hc
local notation "W₁" => highWeightData P S HP des hk hlam hc

set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096

private def branchT (r : SampleSeq P.L des) : TCoeff k P.L :=
  fun s => (rawRef (mask des r) (dirs des r))ᴴ * rawT (recordWeights W₀ r) s *
    rawRef (mask des r) (dirs des r)

private theorem branchT_eq (r : SampleSeq P.L des) :
    (fun s => ((W₀).sampRefEnv r)ᴴ * rawT (recordWeights W₀ r) s * (W₀).sampRefEnv r) =
      recMass des r • branchT P S HP des hk hlam hc r := by
  funext s
  rw [LC.WeightData.sampRefEnv, sampled_env P S HP des hk hlam hc r, finiteRef_eq_mass des r]
  exact scale_pair (recMass_nonneg des r) _ _

private theorem branchT_pickRec (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    branchT P S HP des hk hlam hc (pickRec des b j) =
      cookT b (inputs P.pattern HP.a b (fun i => des.g (j i))) := by
  unfold branchT cookT
  rw [mask_pickRec, rawRef_pickRec, recordWeights_pickRec]
  rfl

theorem design_kernelT_eq_weight :
    (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      kernelT k P.pattern HP.a (fun i => des.g (j i))) = tOfWeight W₀ := by
  symm
  rw [tOfWeight_eq_records]
  trans ∑ r : SampleSeq P.L des, recMass des r • branchT P S HP des hk hlam hc r
  · exact Finset.sum_congr rfl (fun r _ => branchT_eq P S HP des hk hlam hc r)
  rw [sum_pickRec des]
  simp only [branchT_pickRec, kernelT]

theorem transferred_Tθ_eq_sampled (θ : LC.Theta2 k) : (W₁).Tθ θ = (W₀).Tθ θ := by
  unfold LC.WeightData.Tθ
  apply Finset.sum_congr rfl
  intro s hs
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  have hj (r : SampleSeq P.L des) : (W₁).Jref s r = (W₀).Jref s r := by
    have hcu : (W₁).Cu s r = (W₀).Cu s r := by
      change highCu P HP des s r = Sampled.highCu P HP des s r
      rw [highCu, if_pos hsA]
      rfl
    have hnorm : (W₁).c s r = (W₀).c s r := by
      change highC P HP des s r = Sampled.highC P HP des s r
      rw [highC, if_pos hsA]
      rfl
    rw [LC.WeightData.Jref, hcu, hnorm]
    rfl
  have ht :
      (W₁).compressRefEnv (fun r => (2 : ℂ) •
        (LC.envToRefEnv ((W₁).oEnv s r) * (W₁).Jref s r)) =
      (W₀).compressRefEnv (fun r => (2 : ℂ) •
        (LC.envToRefEnv ((W₀).oEnv s r) * (W₀).Jref s r)) := by
    unfold LC.WeightData.compressRefEnv
    apply Finset.sum_congr rfl
    intro r _
    dsimp only
    rw [hj r]
    rfl
  rw [ht]
  rfl

theorem transferred_ET_eq_sampled : (W₁).ET = (W₀).ET := by
  unfold LC.WeightData.ET
  simp_rw [transferred_Tθ_eq_sampled P S HP des hk hlam hc]

end

end Indefinite.LApp.Haar
