import Indefinite.V2HaarIsometryFinite
import Indefinite.V2HaarCook
import Indefinite.V2HaarBoundedBase
import Indefinite.V2HaarTransfer

/-!
# Completeness of the continuous instrument

We integrate the sum of the Gram matrices over the common product law.
The identity for finite designs passes to Haar measure since the integrand
is continuous, bounded on unit vectors, and has values in a finite-dimensional
matrix space.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000
open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

local instance gramContinuousENorm {Ω : Type*} [Fintype Ω] : ContinuousENorm (Matrix Ω Ω ℂ) :=
  SeminormedAddGroup.toContinuousENorm

variable {k L D : ℕ}

/-- A finite-mask instrument continuous in its directions is complete under the
independent Haar law whenever it is complete for every finite design. -/
theorem gram_haar_of_design {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (i₀ : TC.Dat k)
    (K : (Fin L → Bool) → Draws k L → CMatrix Ω) (hc : ∀ b, Continuous (K b))
    (hd : ∀ des : Design (TC.Dat k),
      (∑ j : Fin L × Bool → Fin des.K, (∏ i, des.w (j i)) •
        (∑ b : Fin L → Bool,
          (K b (fun i => des.g (j i)))ᴴ * K b (fun i => des.g (j i)))) = 1) :
    Integrable (fun x : Draws k L => ∑ b, (K b x)ᴴ * K b x)
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) ∧
    (∫ x : Draws k L, ∑ b, (K b x)ᴴ * K b x ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) = 1 := by
  haveI : TopologicalSpace.PseudoMetrizableSpace (CMatrix Ω) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Ω → Ω → ℂ))
  let F : Draws k L → CMatrix Ω := fun x => ∑ b, (K b x)ᴴ * K b x
  have hF : Continuous F :=
    continuous_finsetSum _ fun b _ => (hc b).matrix_conjTranspose.matrix_mul (hc b)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Draws k L) 1).exists_bound_of_continuousOn
    hF.continuousOn
  have hb : ∀ x : Draws k L, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖F x‖ ≤ B := by
    intro x hx
    apply hB x
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact unit_entry_le_one _ (hx i)
  refine ⟨integrable_unitLaw i₀ hF.stronglyMeasurable B hb, ?_⟩
  exact Set.mem_singleton_iff.mp <|
    integral_mem_of_design i₀ F hF.stronglyMeasurable B hb
      (convex_singleton (1 : CMatrix Ω)) isClosed_singleton
      (fun des => Set.mem_singleton_iff.mpr (hd des))

theorem integrable_gramEnv (i₀ : TC.Dat k) :
    Integrable (fun x : Draws k L => ∑ b : Fin L → Bool, (rawEnv b x)ᴴ * rawEnv b x)
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) :=
  (gram_haar_of_design (L := L) i₀ rawEnv continuous_rawEnv gramEnv_design).1

/-- The full Haar sampling instrument is complete on the environment. -/
theorem gramEnv_haar (i₀ : TC.Dat k) :
    (∫ x : Draws k L, ∑ b : Fin L → Bool, (rawEnv b x)ᴴ * rawEnv b x
      ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) = 1 :=
  (gram_haar_of_design (L := L) i₀ rawEnv continuous_rawEnv gramEnv_design).2

theorem integrable_gramRef (i₀ : TC.Dat k) :
    Integrable (fun x : Draws k L => ∑ b : Fin L → Bool, (rawRef b x)ᴴ * rawRef b x)
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) :=
  (gram_haar_of_design (L := L) i₀ rawRef continuous_rawRef gramRef_design).1

/-- The full Haar sampling instrument is complete on the reference and environment. -/
theorem gramRef_haar (i₀ : TC.Dat k) :
    (∫ x : Draws k L, ∑ b : Fin L → Bool, (rawRef b x)ᴴ * rawRef b x
      ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) = 1 :=
  (gram_haar_of_design (L := L) i₀ rawRef continuous_rawRef gramRef_design).2

theorem integrable_gramOut (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (i₀ : TC.Dat k) :
    Integrable (fun x : Draws k P.L => ∑ b : Fin P.L → Bool, (rawOut P b x)ᴴ * rawOut P b x)
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  (gram_haar_of_design i₀ (rawOut P) (continuous_rawOut P) (gramOut_design P)).1

/-- The full Haar sampling instrument is complete on the protocol output. -/
theorem gramOut_haar (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (i₀ : TC.Dat k) :
    (∫ x : Draws k P.L, ∑ b : Fin P.L → Bool, (rawOut P b x)ᴴ * rawOut P b x
      ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) = 1 :=
  (gram_haar_of_design i₀ (rawOut P) (continuous_rawOut P) (gramOut_design P)).2

end

end Indefinite.LApp.Haar
