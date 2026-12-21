import Indefinite.V2HaarPointwiseCore
import Indefinite.V2HaarFullOutputsFinite
import Indefinite.V2HaarFullTransfer
import Indefinite.V2HaarFullClosed

/-!
# Path-only output bounds for Haar measurements

The two gate-dependent vectors are corrected on both values of the returned
control. Both output inequalities hold for every hidden pair. Their squared
norms are integrable against the hidden-gate Haar law.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full

noncomputable section

open Indefinite.LC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 160)
  (hc : P.CountLE HP.m HP.ℓ)

include hk hlam hc in
/-- Pointwise estimates of the action of both path-only Haar output matrices. -/
theorem tests_output_pointwise (i₀ : TC.Dat k) (θ : LC.Theta2 k) :
    let z := Full.tests P S HP.a i₀
    Real.sqrt (∑ ω, ‖(z.Mfirst *ᵥ Full.corrected S HP.p P false θ) ω‖ ^ 2) ≤
        (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      Real.sqrt (∑ ω, ‖(z.Msecond *ᵥ Full.corrected S HP.p P true θ) ω‖ ^ 2) ≤
        (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro z
  have hlam8 : cs.lam ≤ 1 / 8 := hlam.trans (by norm_num)
  have hz := Full.tests_mem_hull P S HP hk hlam8 hc i₀
  constructor
  · refine Coeff.output_pointwise_of_hull Coeff.Mfirst (fun _ _ _ _ => rfl) continuous_snd.fst
      (Full.corrected S HP.p P false θ) ?_ hz
    rintro _ ⟨des, rfl⟩
    exact Full.highWeightData_Mfirst_pointwise P S HP des hk hlam8 hc hlam θ
  · refine Coeff.output_pointwise_of_hull Coeff.Msecond (fun _ _ _ _ => rfl) continuous_snd.snd.fst
      (Full.corrected S HP.p P true θ) ?_ hz
    rintro _ ⟨des, rfl⟩
    exact Full.highWeightData_Msecond_pointwise P S HP des hk hlam8 hc hlam θ

private theorem rms_of_continuous_bound {Θ Ω : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [CompactSpace Θ] [OpensMeasurableSpace Θ]
    [Fintype Ω] (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → Ω → ℂ} {c : ℝ}
    (hcont : Continuous f) (hc : 0 ≤ c)
    (hpt : ∀ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) ≤ c) :
    Integrable (fun θ => ∑ i, ‖f θ i‖ ^ 2) μ ∧ L2 μ f ≤ c := by
  have hi := LC.integrable_compact_of_continuous μ (LC.LCResponseAux.continuous_sum_normSq hcont)
  refine ⟨hi, (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hc)⟩
  have hsq : ∀ θ, ∑ i, ‖f θ i‖ ^ 2 ≤ c ^ 2 :=
    fun θ => (Real.sqrt_le_left hc).mp (hpt θ)
  calc (∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ)
      ≤ ∫ _θ, c ^ 2 ∂μ := integral_mono hi (integrable_const _) hsq
    _ = c ^ 2 := by simp

private theorem rms_of_output_bounds (z : Coeff k P)
    (hpt : ∀ θ : Theta2 k,
      Real.sqrt (∑ ω, ‖(z.Mfirst *ᵥ Full.corrected S HP.p P false θ) ω‖ ^ 2) ≤
        (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      Real.sqrt (∑ ω, ‖(z.Msecond *ᵥ Full.corrected S HP.p P true θ) ω‖ ^ 2) ≤
        (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b) :
    let first := fun θ => z.Mfirst *ᵥ Full.corrected S HP.p P false θ
    let second := fun θ => z.Msecond *ᵥ Full.corrected S HP.p P true θ
    Integrable (fun θ => ∑ ω, ‖first θ ω‖ ^ 2) (haar2 k) ∧
      Integrable (fun θ => ∑ ω, ‖second θ ω‖ ^ 2) (haar2 k) ∧
      L2 (haar2 k) first ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      L2 (haar2 k) second ≤ (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro first second
  have hC₁ : Continuous first := (continuous_const (y := z.Mfirst)).matrix_mulVec
    (Full.continuous_corrected S HP.p P false)
  have hC₂ : Continuous second := (continuous_const (y := z.Msecond)).matrix_mulVec
    (Full.continuous_corrected S HP.p P true)
  have hpos := cs.lam_pos
  have hb := HP.b_pos
  obtain ⟨hi₁, h₁⟩ := rms_of_continuous_bound (haar2 k)
    (c := (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b) hC₁ (by positivity)
    (fun θ => (hpt θ).1)
  obtain ⟨hi₂, h₂⟩ := rms_of_continuous_bound (haar2 k)
    (c := (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b) hC₂ (by positivity)
    (fun θ => (hpt θ).2)
  exact ⟨hi₁, hi₂, h₁, h₂⟩

/-- The finite path-only tests have integrable squared norms and satisfy the two
mean square estimates without an accuracy assumption on the protocol. -/
theorem ofWeight_output_rms (des : Design (TC.Dat k)) (hk : 2 ≤ k)
    (hlam : cs.lam ≤ 1 / 160) (hc : P.CountLE HP.m HP.ℓ) :
    let W := Sampled.highWeightData P S HP des hk (show cs.lam ≤ 1 / 8 from hlam.trans (by norm_num)) hc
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
    ⟨Full.highWeightData_Mfirst_pointwise P S HP des hk hlam8 hc hlam θ,
     Full.highWeightData_Msecond_pointwise P S HP des hk hlam8 hc hlam θ⟩)

include hk hlam hc in
/-- The two squared output norms are integrable over the hidden gates.
Both root mean square bounds hold for the Haar measurement and the full control. -/
theorem tests_output_rms (i₀ : TC.Dat k) :
    let z := Full.tests P S HP.a i₀
    let first := fun θ => z.Mfirst *ᵥ Full.corrected S HP.p P false θ
    let second := fun θ => z.Msecond *ᵥ Full.corrected S HP.p P true θ
    Integrable (fun θ => ∑ ω, ‖first θ ω‖ ^ 2) (haar2 k) ∧
      Integrable (fun θ => ∑ ω, ‖second θ ω‖ ^ 2) (haar2 k) ∧
      L2 (haar2 k) first ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b ∧
      L2 (haar2 k) second ≤ (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  intro z
  exact rms_of_output_bounds P S HP z (Full.tests_output_pointwise P S HP hk hlam hc i₀)

end

end Indefinite.LApp.Haar.Full
