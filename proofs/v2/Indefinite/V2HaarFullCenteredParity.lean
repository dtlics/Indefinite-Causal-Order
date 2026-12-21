import Indefinite.V2HaarFullDefs
import Indefinite.V2HaarLowFullParity
import Indefinite.LCAlignment

/-!
# Ideal parity for the high-regime target correction

The requested order fixes the data rotation, which acts on both returned
control values. For the ideal switch all branches preserve the requested
control. This allows us to transport the ideal parity identity without
placing any restriction on the simulator's returned control.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section

open LC

variable {k D : ℕ} (S : TC.Sectors k D)

/-- On the ideal output sector the two corrections have identical rows. -/
theorem corr_requested_row (π : Bool) (θ : Theta2 k) (d : Fin D) (r : Ref k)
    (j : (Fin 2 × Fin D) × Ref k) :
    corr S π θ ((orderCtrl π, d), r) j = alignCorr S π θ ((orderCtrl π, d), r) j := by
  rcases j with ⟨⟨c, x⟩, v⟩
  have ht : wtCorrTarget S π θ = alignCorrTarget S π θ := rfl
  by_cases hc : orderCtrl π = c
  · subst c
    simp [corr, alignCorr, alignCorrOut, alignAtCtrl, ht]
  · simp [corr, alignCorr, alignCorrOut, alignAtCtrl, Matrix.one_apply, hc]

/-- The negative parity projector has zero ideal expectation after the
path-only correction, in both orders and throughout the perturbation interval. -/
theorem ideal_parity_trace (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (π : Bool) :
    (corr S π θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (corr S π θ)ᴴ *
        idealOut (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) (basisInput S π)).trace = 0 := by
  exact (LowFull.ideal_expect_corr_congr S π _ _ _ (alignCorr S π θ) _
    (corr_requested_row S π θ)).trans (LC.ideal_parity_trace S p τ H Y θ hp hτ π)

end
end Indefinite.LApp.Haar.Full
