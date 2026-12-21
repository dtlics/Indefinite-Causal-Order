import Indefinite.V2HaarFullOutputsBase
import Indefinite.V2HaarFullFacts

/-!
# Path-only output bounds for a finite design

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

namespace Indefinite.LApp.Haar.Full

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))
  (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ)

/-- Pointwise first order estimate with both control values retained. -/
theorem highWeightData_Mfirst_pointwise (hlam : cs.lam ≤ 1 / 160) (θ : LC.Theta2 k) :
    let W := Sampled.highWeightData P S HP des hk hlam8 hc
    Real.sqrt (∑ ω, ‖((Full.ofWeight W).Mfirst *ᵥ Full.corrected S HP.p P false θ) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b :=
  Sampled.MfirstWith_pointwise P S HP des hk hlam8 hc (ctrlPathProj S)
    ((1 : CMatrix (Fin 2)) ⊗ₖ LC.wtCorrTarget S false θ)
    (norm_ctrlPathProj_le S) (corrOut_unitary S false θ) hlam θ

/-- Pointwise second order estimate with both control values retained. -/
theorem highWeightData_Msecond_pointwise (hlam : cs.lam ≤ 1 / 160) (θ : LC.Theta2 k) :
    let W := Sampled.highWeightData P S HP des hk hlam8 hc
    Real.sqrt (∑ ω, ‖((Full.ofWeight W).Msecond *ᵥ Full.corrected S HP.p P true θ) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b :=
  Sampled.MsecondWith_pointwise P S HP des hk hlam8 hc (ctrlPathProj S)
    ((1 : CMatrix (Fin 2)) ⊗ₖ LC.wtCorrTarget S true θ)
    (norm_ctrlPathProj_le S) (corrOut_unitary S true θ) hlam θ

end

end Indefinite.LApp.Haar.Full
