import Indefinite.V2HaarFullOutputsUnequalBase
import Indefinite.V2HaarFullOutputs

/-!
# Path-only output bounds for unequal lists

The projector accepts both control values. The data correction acts on both
control values as well, so the estimates apply directly to the manuscript
vectors, without comparing to a test restricted by the output control.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Kronecker Matrix.Norms.L2Operator

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))
  (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ)

/-- Pointwise first order estimate with both control values retained. -/
theorem highWeightData_Mfirst_pointwise (hlam : cs.lam ≤ 1 / 160) (θ : LC.Theta2 k) :
    let W := Indefinite.LApp.highWeightData P S HP des hk hlam8 hc
    Real.sqrt (∑ ω, ‖((Full.ofWeight W).Mfirst *ᵥ Full.corrected S HP.p P false θ) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b :=
  MfirstWith_pointwise P S HP des hk hlam8 hc (ctrlPathProj S)
    ((1 : CMatrix (Fin 2)) ⊗ₖ LC.wtCorrTarget S false θ)
    (norm_ctrlPathProj_le S) (corrOut_unitary S false θ) hlam θ

/-- Pointwise second order estimate with both control values retained. -/
theorem highWeightData_Msecond_pointwise (hlam : cs.lam ≤ 1 / 160) (θ : LC.Theta2 k) :
    let W := Indefinite.LApp.highWeightData P S HP des hk hlam8 hc
    Real.sqrt (∑ ω, ‖((Full.ofWeight W).Msecond *ᵥ Full.corrected S HP.p P true θ) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b :=
  MsecondWith_pointwise P S HP des hk hlam8 hc (ctrlPathProj S)
    ((1 : CMatrix (Fin 2)) ⊗ₖ LC.wtCorrTarget S true θ)
    (norm_ctrlPathProj_le S) (corrOut_unitary S true θ) hlam θ


open Indefinite.LC
open MeasureTheory
open private rms_of_output_bounds from Indefinite.V2HaarFullOutputs

/-- The finite path-only tests have integrable squared norms and satisfy the two
mean square estimates without an accuracy assumption on the protocol. -/
theorem ofWeight_output_rms (des : Design (TC.Dat k)) (hk : 2 ≤ k)
    (hlam : cs.lam ≤ 1 / 160) (hc : P.CountLE HP.m HP.ℓ) :
    let W := Indefinite.LApp.highWeightData P S HP des hk (show cs.lam ≤ 1 / 8 from hlam.trans (by norm_num)) hc
    let z := Full.ofWeight W
    let first := fun θ => z.Mfirst *ᵥ Full.corrected S HP.p P false θ
    let second := fun θ => z.Msecond *ᵥ Full.corrected S HP.p P true θ
    Integrable (fun θ => ∑ ω, ‖first θ ω‖ ^ 2) (haar2 k) ∧
      Integrable (fun θ => ∑ ω, ‖second θ ω‖ ^ 2) (haar2 k) ∧
      L2 (haar2 k) first ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      L2 (haar2 k) second ≤ (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro W z
  have hlam8 : cs.lam ≤ 1 / 8 := hlam.trans (by norm_num)
  exact rms_of_output_bounds P S HP z (fun θ =>
    ⟨Full.Unequal.highWeightData_Mfirst_pointwise P S HP des hk hlam8 hc hlam θ,
     Full.Unequal.highWeightData_Msecond_pointwise P S HP des hk hlam8 hc hlam θ⟩)

end

end Indefinite.LApp.Haar.Full.Unequal
