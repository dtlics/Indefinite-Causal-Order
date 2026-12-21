import Indefinite.V2HaarFullFiniteOrders
import Indefinite.V2HaarFullOutputs
import Indefinite.V2HaarFullMark

/-!
# Simultaneous path-only estimates for equal budgets

All estimates use the very same record, with sampled inputs on both lists.
Neither the mark nor the order estimates require an error hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Indefinite.LApp.Haar.Full

noncomputable section

/-- The three path-only variation bounds for every finite design. -/
theorem norm_bounds_finite {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (hβ : HP.β = HP.b) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hc : P.CountLE HP.m HP.ℓ) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    let z := ofWeight (Sampled.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc)
    normW S HP.p z ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
    normSecond S HP.p z ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
    normFirst S HP.p z ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  intro z
  obtain ⟨_, _, hFirst, hSecond⟩ :=
    ofWeight_output_rms P S HP des hk lemma10Consts_lam_le_160 hc
  obtain ⟨hU, hVG⟩ := ofWeight_derivative_rms HP P S hβ hc des hk
  exact ⟨normW_bound HP P hc S des hk, norm_orders_of_rms HP P S z hFirst hSecond hU hVG⟩

end

end Indefinite.LApp.Haar.Full
