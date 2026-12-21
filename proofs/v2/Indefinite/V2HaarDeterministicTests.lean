import Indefinite.V2HaarDeterministic
import Indefinite.V2HaarHaarTransfer

/-!
# One deterministic design sequence for all seven test coefficients

For a fixed protocol and parameters, choose a single finite weighted
projective 3-design for every accuracy level. Independent draws from it
approximate all seven compressed operators of the continuous measurement
jointly, including the two sampled input filters and pooled output filter.
No hypothesis about the success probability of the protocol is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT Filter
open scoped Matrix.Norms.Elementwise Topology

namespace Indefinite.LApp.Haar

noncomputable section

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

/-- The continuous test is the limit of the actual finite sampled tests. -/
theorem tests_design_tendsto :
    ∃ des : ℕ → Design (TC.Dat k), Tendsto
      (fun n => Coeff.ofWeight (Sampled.highWeightData P S HP (des n) hk hlam hc))
      atTop (𝓝 (tests P S HP.a i₀)) := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP (length_bound P HP hc) hlam
  obtain ⟨des, hd⟩ := exists_design_approx i₀ (stronglyMeasurable_kernel P S HP.a) B hb
  refine ⟨des, hd.congr' (Eventually.of_forall fun n => ?_)⟩
  exact design_kernel_eq_weight P S HP (des n) hk hlam hc

/-- All closed constraints on the finite sampled tests pass to the exact
continuous measurement, even when the constraints are nonlinear. -/
theorem tests_mem_closed {T : Set (Coeff k P)} (hs : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      Coeff.ofWeight (Sampled.highWeightData P S HP des hk hlam hc) ∈ T) :
    tests P S HP.a i₀ ∈ T := by
  obtain ⟨des, ht⟩ := tests_design_tendsto P S HP hk hlam hc i₀
  exact hs.mem_of_tendsto ht (Eventually.of_forall fun n => hd (des n))

/-- Membership in the closure of the finite realizations themselves. -/
theorem tests_mem_closure :
    tests P S HP.a i₀ ∈ closure (Set.range fun des : Design (TC.Dat k) =>
      Coeff.ofWeight (Sampled.highWeightData P S HP des hk hlam hc)) :=
  tests_mem_closed P S HP hk hlam hc i₀ isClosed_closure
    (fun des => subset_closure ⟨des, rfl⟩)

end

end Indefinite.LApp.Haar
