import Indefinite.V2HaarFullStarCore
import Indefinite.V2HaarFullStarCommute
import Indefinite.V2HaarFullStarMass

/-!
# The full-control W score under zero-bias accuracy

The comparison uses the same Haar instrument for both observables. Only
the part of the corrected state returning control one enters the error.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open Matrix MeasureTheory QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section
open LC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

local notation "x₀" => Haar.tests P S HP.a i₀
local notation "xW" => Full.tests P S HP.a i₀

include hlam hc in
/-- The RMS norm of the full W output alone controls the score difference. -/
theorem abs_star_loss_normM [NeZero D] {ε : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε) :
    |aStar S HP.p xW - (x₀).aStar S HP.p| ≤
      Real.sqrt ε * L2 (haar2 k) (fun θ => (xW).MW *ᵥ corrected S HP.p P false θ) := by
  obtain ⟨hproj, hcomm⟩ := signed_MW P S HP hlam hc i₀
  have hp := highP_mem_Icc HP
  exact abs_aStar_sub_le P S (star_wrong_mass_of_errOn P S hp (hP.fam2_errOn hp))
    x₀ xW hproj hcomm

/-- Comparison in the W norm of the simultaneous four-inequality bound. -/
theorem abs_star_loss (_hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
    (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S HP.p ε) :
    |aStar S HP.p (tests P S HP.a i₀) - (Haar.tests P S HP.a i₀).aStar S HP.p| ≤
      Real.sqrt ε * normW S HP.p (tests P S HP.a i₀) := by
  exact (abs_star_loss_normM P S HP hlam hc i₀ hP).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (L2_nonneg _ _)) (Real.sqrt_nonneg _))

end
end Indefinite.LApp.Haar.Full
