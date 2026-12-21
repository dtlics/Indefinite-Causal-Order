import Indefinite.V2HaarHaarTests
import Indefinite.V2HaarCompressAnalytic
import Indefinite.V2HaarTransfer
import Indefinite.V2HaarCompress

/-!
# Passing from finite sampled tests to the Haar measurement

No protocol accuracy or error bound is assumed here. The full compressed
observable belongs to the closed convex hull of its finite realizations.
This includes the joint dependence on the coins, directions, and resets.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

include hc in
theorem length_bound : P.L ≤ 2 * HP.m := by
  have ha := hc.countA_le
  have hb := hc.countB_le
  have he := P.countA_add_countB
  have hℓ := HP.ℓ_le_m
  omega

include hlam hc in
theorem tests_integrable :
    Integrable (kernel P S HP.a) (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_kernel P S HP (length_bound P HP hc) hlam i₀

/-- All closed convex constraints on the actual sampled coefficients hold
for the same coefficients compressed with independent Haar measurements. -/
theorem tests_mem {T : Set (Coeff k P)} (hcT : Convex ℝ T) (hs : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      Coeff.ofWeight (Sampled.highWeightData P S HP des hk hlam hc) ∈ T) :
    tests P S HP.a i₀ ∈ T := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP (length_bound P HP hc) hlam
  refine integral_mem_of_design i₀ (kernel P S HP.a) (stronglyMeasurable_kernel P S HP.a)
    B hb hcT hs ?_
  intro des
  rw [design_kernel_eq_weight P S HP des hk hlam hc]
  exact hd des

theorem tests_mem_hull :
    tests P S HP.a i₀ ∈ closedConvexHull ℝ (Set.range fun des : Design (TC.Dat k) =>
      Coeff.ofWeight (Sampled.highWeightData P S HP des hk hlam hc)) := by
  apply tests_mem P S HP hk hlam hc i₀
  · exact convex_closedConvexHull
  · exact isClosed_closedConvexHull
  exact fun des => subset_closedConvexHull ⟨des, rfl⟩

end
end Indefinite.LApp.Haar
