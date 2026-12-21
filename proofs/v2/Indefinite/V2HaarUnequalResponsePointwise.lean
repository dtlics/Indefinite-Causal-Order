import Indefinite.V2HaarResponsePointwiseCore
import Indefinite.V2HaarCompressTransition
import Indefinite.V2HaarUnequalTransfer

/-!
Every hidden gate tuple obeys the exact phase, combined V and G, and U
circuit identities for the unequal construction with its continuous common record. The statement
does not require an approximation guarantee or an upper bound on the error.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

include hk hlam hc in
theorem circuits_pointwise (θ : LC.Theta2 k) :
    Circuits P S HP.p θ (tests P S HP i₀) (inputTests P HP.a i₀) := by
  obtain ⟨hv, hs⟩ := circuits_set P S HP.p θ
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP hc hlam
  refine joint_mem_of_design P S HP hk hlam hc i₀ (kernel P S (cs.lam / HP.β) HP.a)
    (stronglyMeasurable_kernel P S _ _) B hb hv hs ?_
  intro des
  let W := LApp.highWeightData P S HP des hk hlam hc
  let W₀ := Sampled.highWeightData P S HP des hk hlam hc
  have h := circuits_ofWeight P S HP.p W HP.p_pos.le
    (lt_of_le_of_lt HP.p_le_half (by norm_num)) θ
  have ht : tValue P S HP.p (tOfWeight W) θ = tValue P S HP.p (tOfWeight W₀) θ :=
    transferred_Tθ_eq_sampled P S HP des hk hlam hc θ
  unfold Circuits at h
  rw [ht] at h
  unfold designAvg
  rw [design_kernel_eq_weight P S HP des hk hlam hc]
  exact h

include hk hlam hc in
theorem circuits_integrated :
    let x := tests P S HP i₀
    let t := inputTests P HP.a i₀
    (∫ θ, circuit P S HP.p false θ (x.DW S HP.p θ) ∂(LC.haar2 k)) =
      Complex.I * ((HP.p / (1 - HP.p) : ℝ) : ℂ) * ET P S HP.p t ∧
    (∫ θ, circuit P S HP.p false θ (x.DVG S HP.p θ) ∂(LC.haar2 k)) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * ET P S HP.p t ∧
    (∫ θ, circuit P S HP.p true θ (x.DU S HP.p θ) ∂(LC.haar2 k)) = 0 :=
  circuit_integrals P S HP.p _ _ (circuits_pointwise P S HP hk hlam hc i₀)

end

end Indefinite.LApp.Haar.Unequal
