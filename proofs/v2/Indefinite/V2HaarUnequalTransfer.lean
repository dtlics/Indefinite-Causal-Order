import Indefinite.V2HaarUnequalCompress
import Indefinite.V2HaarUnequalAnalytic
import Indefinite.V2HaarTransfer

/-!
# Transfer of the unequal-budget tests to the continuous measurement

The finite averages have the exact same short-list operator and the same pooled
record as the integrand. No approximation of the matrix inverse at a cutoff is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

theorem tests_mem {T : Set (Coeff k P)} (hcT : Convex ℝ T) (hs : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      Coeff.ofWeight (LApp.highWeightData P S HP des hk hlam hc) ∈ T) :
    tests P S HP i₀ ∈ T := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP hc hlam
  refine integral_mem_of_design i₀ (kernel P S (cs.lam / HP.β) HP.a)
    (stronglyMeasurable_kernel P S (cs.lam / HP.β) HP.a) B hb hcT hs ?_
  intro des
  rw [design_kernel_eq_weight P S HP des hk hlam hc]
  exact hd des

/-- The closed convex hull statement holds for every protocol, with no error assumption. -/
theorem tests_mem_hull :
    tests P S HP i₀ ∈ closedConvexHull ℝ (Set.range fun des : Design (TC.Dat k) =>
      Coeff.ofWeight (LApp.highWeightData P S HP des hk hlam hc)) := by
  refine tests_mem P S HP hk hlam hc i₀ convex_closedConvexHull isClosed_closedConvexHull ?_
  exact fun des => subset_closedConvexHull ⟨des, rfl⟩

end

end Indefinite.LApp.Haar.Unequal
