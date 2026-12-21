import Indefinite.V2HaarClosedAnalysis
import Indefinite.V2HaarClosedCore
import Indefinite.LCPhase
import Indefinite.LCTableG

/-!
The two order scores and the real input correlation as linear functions of
the compressed observables. The phase circuit computes the correlation for
any finite instrument. Its agreement with the direct Haar record is handled
by the joint compression in the response comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 1750000

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar

noncomputable section

section Integrals

variable {Θ E : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ] [CompactSpace Θ]
  [OpensMeasurableSpace Θ] [AddCommGroup E] [Module ℝ E]

/-- Integrating a linear family of continuous complex-valued functions preserves linearity. -/
theorem integral_mix (μ : Measure Θ) [IsFiniteMeasure μ] (f : E → Θ → ℂ)
    (hc : ∀ x, Continuous (f x))
    (hl : ∀ x y : E, ∀ a b : ℝ, ∀ θ, f (a • x + b • y) θ = a • f x θ + b • f y θ)
    (x y : E) (a b : ℝ) :
    (∫ θ, f (a • x + b • y) θ ∂μ) =
      a • (∫ θ, f x θ ∂μ) + b • (∫ θ, f y θ ∂μ) := by
  rw [funext (hl x y a b)]
  dsimp only
  rw [integral_add]
  · rw [integral_smul, integral_smul]
  · exact (LC.integrable_compact_of_continuous μ (hc x)).smul a
  · exact (LC.integrable_compact_of_continuous μ (hc y)).smul b

end Integrals

namespace Coeff

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p : ℝ)

/-- Order-first parity score. -/
def aFirst (x : Coeff k P) : ℝ :=
  ∫ θ, (star (corrected S p P false θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.Mfirst) *ᵥ
      corrected S p P false θ)).re ∂(haar2 k)

/-- Order-second parity score. -/
def aSecond (x : Coeff k P) : ℝ :=
  ∫ θ, (star (corrected S p P true θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.Msecond) *ᵥ
      corrected S p P true θ)).re ∂(haar2 k)

private def phaseIntegrand (x : Coeff k P) (θ : Theta2 k) : ℂ :=
  star (final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
    (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ x.DW S p θ)

/-- Real input correlation read from the weighted phase circuit. -/
def transition (x : Coeff k P) : ℝ :=
  ((1 - p) / p) * (∫ θ, phaseIntegrand S p x θ ∂(haar2 k)).im

theorem mix_aStar : MixLinear (aStar (P := P) S p) :=
  mix_score (haar2 k) (corrected S p P false) (continuous_corrected S p P false)
    (outRefOp P (Lab2 k) (Lab2 k) (parityZ S)) MW (fun _ _ _ _ => rfl)

theorem mix_aFirst : MixLinear (aFirst (P := P) S p) :=
  mix_score (haar2 k) (corrected S p P false) (continuous_corrected S p P false)
    (outRefOp P (Lab2 k) (Lab2 k) (parityZ S)) Mfirst (fun _ _ _ _ => rfl)

theorem mix_aSecond : MixLinear (aSecond (P := P) S p) :=
  mix_score (haar2 k) (corrected S p P true) (continuous_corrected S p P true)
    (outRefOp P (Lab2 k) (Lab2 k) (parityZ S)) Msecond (fun _ _ _ _ => rfl)

theorem mix_transition : MixLinear (transition (P := P) S p) := by
  have hc (x : Coeff k P) : Continuous (phaseIntegrand S p x) :=
    (TC.TCInterfacesAux.continuous_final_of_continuous P (continuous_boxA2 S p 0 0 0)
      (continuous_boxB2 S) (basisInput S false)).star.dotProduct
        (continuous_const.matrix_mulVec (continuous_DW S p x))
  have hl (x y : Coeff k P) (a b : ℝ) (θ : Theta2 k) :
      phaseIntegrand S p (a • x + b • y) θ =
        a • phaseIntegrand S p x θ + b • phaseIntegrand S p y θ := by
    simp only [phaseIntegrand, DW_mix, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul]
  intro x y a b
  unfold transition
  rw [integral_mix (haar2 k) _ hc hl x y a b, Complex.add_im, Complex.smul_im, Complex.smul_im]
  simp only [smul_eq_mul]
  ring

variable {S p}

theorem aFirst_ofWeight (W : LC.WeightData S p P) :
    aFirst S p (ofWeight W) = W.aFirst := rfl

theorem aSecond_ofWeight (W : LC.WeightData S p P) :
    aSecond S p (ofWeight W) = W.aSecond := rfl

/-- At positive marking rate the phase circuit reads exactly the direct correlation. -/
theorem transition_ofWeight (W : LC.WeightData S p P) (hp0 : 0 < p) (hp1 : p < 1) :
    transition S p (ofWeight W) = W.ET.re := by
  change ((1 - p) / p) * (∫ θ, star (W.vFirst θ) ⬝ᵥ
    (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DW θ) ∂(haar2 k)).im = W.ET.re
  rw [phase_circuit_integral hp0.le hp1 W]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add]
  have h1p := sub_pos.mpr hp1
  field_simp [hp0.ne', h1p.ne']

/-- The four response inequalities with fixed norm ceilings. -/
def Response (S : TC.Sectors k D) (p ε w u : ℝ) (x : Coeff k P) : Prop :=
  |x.aStar S p - (p / (1 - p)) * x.transition S p| ≤ 2 * Real.sqrt ε * w ∧
  |x.aFirst S p - (1 - 1 / (4 : ℝ) ^ k) * x.transition S p| ≤ 2 * u * Real.sqrt ε ∧
  |x.aFirst S p - (1 - p) * x.aSecond S p| ≤ 4 * u * Real.sqrt ε ∧
  |x.aSecond S p| ≤ 2 * u * Real.sqrt ε

theorem response_ofWeight_norms [NeZero D] (W : LC.WeightData S p P) {ε w u : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hP : TC.ErrLEOnFam2Zero P S p ε)
    (hw : W.normW ≤ w) (hu : W.normSecond ≤ u) (hv : W.normFirst ≤ u) :
    Response S p ε w u (ofWeight W) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  rw [Response, transition_ofWeight W hp0 hp1, aFirst_ofWeight, aSecond_ofWeight]
  exact ⟨(phase_abs_of_error hp0.le hp1 W hP).trans (mul_le_mul_of_nonneg_left hw (by positivity)),
    a_first_bound_of_error W hP hp hv, transfer_orders_le_of_error W hP hp hv hu,
    a_second_bound_of_error W hP hp hu⟩

theorem response_ofWeight [NeZero D] (W : LC.WeightData S p P) {ε w u : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hP : TC.ErrLEOnFam2Zero P S p ε)
    (hg : Good S p w u (ofWeight W)) : Response S p ε w u (ofWeight W) :=
  response_ofWeight_norms W hp0 hp1 hP hg.2.1 hg.2.2.1 hg.2.2.2

end Coeff

end

end Indefinite.LApp.Haar
