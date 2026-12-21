import Indefinite.V2HaarUnequalDefs
import Indefinite.V2HaarCompressMask
import Indefinite.V2HaarCompressKraus
import Indefinite.V2HaarCompressRecords

/-!
# Compression identity for the short-list construction

Averaging the common kernel against any weighted projective design gives the
original high-regime test matrices with the transferred input on the short list.
-/

set_option autoImplicit false
open Matrix QIT

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
  (hc : P.CountLE HP.m HP.ℓ)

local notation "W₀" => LApp.highWeightData P S HP des hk hlam hc

theorem sampled_env (r : SampleSeq P.L des) :
    (W₀).sampEnv r = Matrix.of fun κ' κ : LC.Env2 P.L k => ∏ t, regKraus des (r t) (κ' t) (κ t) := by
  simp only [LC.WeightData.sampEnv, LC.WeightData.sampEnvSet, Finset.mem_univ, ↓reduceIte]
  rfl

theorem recordWeights_pickRec (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    recordWeights W₀ (pickRec des b j) =
      weights P.pattern (cs.lam / HP.β) b (inputs P.pattern HP.a b (fun i => des.g (j i))) := by
  rw [inputs_of_design]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    change highCu P HP des i (pickRec des b j) = _
    simp only [highCu, weights, Haar.weights, priorInputs_pickRec P des b j i]
  · funext i
    change highC P HP des i (pickRec des b j) = _
    simp only [highC, weights, Haar.weights, priorInputs_pickRec P des b j i]
  · funext i
    exact LAppLemma10Aux.Rs_eq_normWeight
      (Cv_posDef des P.pattern HP.a i (pickRec des b j))
  · funext i
    change (if pickRec des b j i = none then LC.wtOrdProjEnv i else 0) =
      (if b i then 0 else LC.wtOrdProjEnv i : CMatrix (LC.Env2 P.L k))
    cases hi : b i <;> simp [pickRec, hi]

private def branch (r : SampleSeq P.L des) : Coeff k P :=
  sandwich P S (rawRef (mask des r) (dirs des r)) (rawOut P (mask des r) (dirs des r))
      (rawTests P S (recordWeights W₀ r))

private theorem branch_eq (r : SampleSeq P.L des) :
    sandwich P S ((W₀).sampRefEnv r) ((W₀).sampOut r) (rawTests P S (recordWeights W₀ r)) =
      recMass des r • branch P S HP des hk hlam hc r := by
  unfold LC.WeightData.sampOut LC.WeightData.sampRefEnv
  rw [sampled_env P S HP des hk hlam hc r, finiteOut_eq_mass P des r, finiteRef_eq_mass des r]
  exact sandwich_scale (recMass_nonneg des r) _ _ _

private theorem branch_pickRec (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    branch P S HP des hk hlam hc (pickRec des b j) =
      cook P S (cs.lam / HP.β) b (inputs P.pattern HP.a b (fun i => des.g (j i))) := by
  unfold branch cook
  rw [mask_pickRec, rawRef_pickRec, rawOut_pickRec, recordWeights_pickRec]
  rfl

/-- Averaging the compression kernel over independent finite design draws
gives exactly the actual sampled test operators for that design. -/
theorem design_kernel_eq_weight :
    (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      kernel P S (cs.lam / HP.β) HP.a (fun i => des.g (j i))) = Coeff.ofWeight W₀ := by
  symm
  rw [ofWeight_eq_records]
  trans ∑ r : SampleSeq P.L des, recMass des r • branch P S HP des hk hlam hc r
  · exact Finset.sum_congr rfl (fun r _ => branch_eq P S HP des hk hlam hc r)
  rw [sum_pickRec des]
  simp only [branch_pickRec, kernel]

end

end Indefinite.LApp.Haar.Unequal
