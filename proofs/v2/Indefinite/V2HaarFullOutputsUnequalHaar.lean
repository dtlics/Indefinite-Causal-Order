import Indefinite.V2HaarFullOutputsUnequal
import Indefinite.V2HaarFullUnequalTransfer

/-!
# Path-only output estimates for unequal lists with Haar measurements

The input weight at B is the transferred operator. The output projector
and data correction keep both returned control values.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

open Indefinite.LC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 160)
  (hc : P.CountLE HP.m HP.ℓ)

include hk hlam hc in
/-- Pointwise estimates of the action of both path-only Haar output matrices. -/
theorem tests_output_pointwise (i₀ : TC.Dat k) (θ : LC.Theta2 k) :
    let z := Full.Unequal.tests P S HP i₀
    Real.sqrt (∑ ω, ‖(z.Mfirst *ᵥ Full.corrected S HP.p P false θ) ω‖ ^ 2) ≤
        (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      Real.sqrt (∑ ω, ‖(z.Msecond *ᵥ Full.corrected S HP.p P true θ) ω‖ ^ 2) ≤
        (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro z
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hz := Full.Unequal.tests_mem_hull P S HP hk hlam8 hc i₀
  constructor
  · refine Coeff.output_pointwise_of_hull Coeff.Mfirst (fun _ _ _ _ => rfl) continuous_snd.fst
      (Full.corrected S HP.p P false θ) ?_ hz
    rintro _ ⟨des, rfl⟩
    exact Full.Unequal.highWeightData_Mfirst_pointwise P S HP des hk hlam8 hc hlam θ
  · refine Coeff.output_pointwise_of_hull Coeff.Msecond (fun _ _ _ _ => rfl) continuous_snd.snd.fst
      (Full.corrected S HP.p P true θ) ?_ hz
    rintro _ ⟨des, rfl⟩
    exact Full.Unequal.highWeightData_Msecond_pointwise P S HP des hk hlam8 hc hlam θ

open private rms_of_output_bounds from Indefinite.V2HaarFullOutputs

include hk hlam hc in
/-- The two squared output norms are integrable over the hidden gates.
Both root mean square bounds hold for the Haar measurement and the full control. -/
theorem tests_output_rms (i₀ : TC.Dat k) :
    let z := Full.Unequal.tests P S HP i₀
    let first := fun θ => z.Mfirst *ᵥ Full.corrected S HP.p P false θ
    let second := fun θ => z.Msecond *ᵥ Full.corrected S HP.p P true θ
    Integrable (fun θ => ∑ ω, ‖first θ ω‖ ^ 2) (haar2 k) ∧
      Integrable (fun θ => ∑ ω, ‖second θ ω‖ ^ 2) (haar2 k) ∧
      L2 (haar2 k) first ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      L2 (haar2 k) second ≤ (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro z
  exact rms_of_output_bounds P S HP z (Full.Unequal.tests_output_pointwise P S HP hk hlam hc i₀)

end

end Indefinite.LApp.Haar.Full.Unequal
