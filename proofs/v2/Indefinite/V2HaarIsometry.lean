import Indefinite.V2HaarInstrument
import Indefinite.V2HaarIsometryHaar
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The measurement isometry of the manuscript

At each slot the two independent Haar directions are the continuous
coordinates of the sample. The coin mask is a finite coordinate. Its
branch amplitudes include the fair coin factor on ordinary slots and a
single unchanged branch on marks. Squared amplitudes give the physical
outcome probabilities, which can depend on the measured state.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000
open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L D : ℕ}

/-- The environment-only measurement isometry. -/
def sampleEnv (i₀ : TC.Dat k) :
    EuclideanSpace ℂ (LC.Env2 L k) →ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ ((Fin L → Bool) × LC.Env2 L k)) 2
        (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) :=
  Instrument.isometry rawEnv _ (integrable_gramEnv i₀) continuous_rawEnv (gramEnv_haar i₀)

theorem sampleEnv_apply (i₀ : TC.Dat k) (u : EuclideanSpace ℂ (LC.Env2 L k)) :
    sampleEnv i₀ u =ᵐ[Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)]
      Instrument.amplitudes rawEnv u :=
  Instrument.isometry_apply rawEnv _ (integrable_gramEnv i₀) continuous_rawEnv (gramEnv_haar i₀) u

/-- The measurement tensored with the identity on the untouched reference. -/
def sampleRef (i₀ : TC.Dat k) :
    EuclideanSpace ℂ (LC.RefEnv2 L k) →ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ ((Fin L → Bool) × LC.RefEnv2 L k)) 2
        (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) :=
  Instrument.isometry rawRef _ (integrable_gramRef i₀) continuous_rawRef (gramRef_haar i₀)

theorem sampleRef_apply (i₀ : TC.Dat k) (u : EuclideanSpace ℂ (LC.RefEnv2 L k)) :
    sampleRef i₀ u =ᵐ[Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)]
      Instrument.amplitudes rawRef u :=
  Instrument.isometry_apply rawRef _ (integrable_gramRef i₀) continuous_rawRef (gramRef_haar i₀) u

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- The common measurement isometry W on the final protocol state. -/
def sampleOut (i₀ : TC.Dat k) :
    EuclideanSpace ℂ (LC.OmegaOut2 P k) →ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ ((Fin P.L → Bool) × LC.OmegaOut2 P k)) 2
        (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  Instrument.isometry (rawOut P) _ (integrable_gramOut P i₀)
    (continuous_rawOut P) (gramOut_haar P i₀)

/-- Its record amplitudes are exactly the Kraus densities used in the seven tests. -/
theorem sampleOut_apply (i₀ : TC.Dat k) (u : EuclideanSpace ℂ (LC.OmegaOut2 P k)) :
    sampleOut P i₀ u =ᵐ[Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)]
      Instrument.amplitudes (rawOut P) u :=
  Instrument.isometry_apply (rawOut P) _ (integrable_gramOut P i₀)
    (continuous_rawOut P) (gramOut_haar P i₀) u

/-- The squared amplitudes of all records have total mass equal to the input
squared norm. In particular the Born distribution is normalized on unit states. -/
theorem sampleOut_mass (i₀ : TC.Dat k) (u : LC.OmegaOut2 P k → ℂ) :
    (∫ x : Draws k P.L, ∑ b : Fin P.L → Bool, ∑ ω,
      ‖(rawOut P b x *ᵥ u) ω‖ ^ 2 ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) =
        ∑ ω, ‖u ω‖ ^ 2 := by
  have h := Instrument.integral_norm_sq (rawOut P) _ (integrable_gramOut P i₀)
    (gramOut_haar P i₀) (WithLp.toLp 2 u)
  rw [EuclideanSpace.norm_sq_eq] at h
  exact h

/-- The common sample isometry satisfies W†W = I on the complete output space. -/
theorem adjoint_comp_sampleOut (i₀ : TC.Dat k) :
    (sampleOut P i₀).toContinuousLinearMap.adjoint ∘L
      (sampleOut P i₀).toContinuousLinearMap = 1 :=
  (sampleOut P i₀).adjoint_comp_self

/-- Upper bounds may drop the final adjoint after applying a record-dependent
observable. The compression is a contraction on the whole L² space. -/
theorem norm_sampleOut_adjoint_le (i₀ : TC.Dat k)
    (ξ : Lp (EuclideanSpace ℂ ((Fin P.L → Bool) × LC.OmegaOut2 P k)) 2
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀))) :
    ‖(sampleOut P i₀).toContinuousLinearMap.adjoint ξ‖ ≤ ‖ξ‖ := by
  refine ((sampleOut P i₀).toContinuousLinearMap.adjoint.le_opNorm ξ).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg ξ) (sampleOut P i₀).norm_toContinuousLinearMap_le

end

end Indefinite.LApp.Haar
