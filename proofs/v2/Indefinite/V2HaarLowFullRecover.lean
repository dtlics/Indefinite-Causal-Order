import Indefinite.V2MixedBounds
import Indefinite.V2HaarLowFullParity

/-!
# Recovery on path zero with both control sectors

The recovery commutes with the entire terminal rotation and each data
generator. In the ideal circuit the requested basis control is unchanged,
so extending the correction to the other control preserves ideal parity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Kronecker
open Matrix MeasureTheory QIT
open Indefinite.V2

namespace Indefinite.LApp.LowFull

theorem recoverChKraus_comm_lowCorrOut {k D : ℕ} (S : TC.Sectors k D) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) (a : Option (TC.Dat k)) :
    lowCorrOut S π θ * recoverChKraus S a = recoverChKraus S a * lowCorrOut S π θ := by
  simp only [lowCorrOut, recoverChKraus, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, recoverKraus_comm_lowPath0Rot]

theorem recoverChKraus_comm_lowGenOut {k D : ℕ} (S : TC.Sectors k D)
    (H : LC.PIdx k) (a : Option (TC.Dat k)) :
    lowGenOut S H * recoverChKraus S a = recoverChKraus S a * lowGenOut S H := by
  simp only [lowGenOut, recoverChKraus, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, recoverKraus_comm_coreOp_zero]

theorem idealOut_wrap_fam1Eq_parity {k D : ℕ} (S : TC.Sectors k D)
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    (lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (lowCorr S π θ)ᴴ *
      LC.idealOut
        ((lowCoherentGadget S p hp).wrapIso_isometry _ (LC.boxA1_iso S hp hη θ))
        ((lowCoherentGadget S p hp).wrapIso_isometry _
          (LC.boxB1_iso S hp hη ⟨zero_le_one, le_rfl⟩ θ))
        (LC.basisInput S π)).trace = 0 := by
  refine Eq.trans (ideal_expect_corr_congr S π _ _ _ (TC.lowCorr S π θ) _ ?_)
    (V2.idealOut_wrap_fam1Eq_parity S hp hη π θ)
  rintro d u ⟨⟨c, x⟩, v⟩
  by_cases h : LC.orderCtrl π = c
  · subst c
    simp [lowCorr, lowCorrOut, TC.lowCorr, TC.lowCorrOut]
  · simp [lowCorr, lowCorrOut, TC.lowCorr, TC.lowCorrOut, Matrix.one_apply,
      Matrix.single_apply, h, Ne.symm h]

end Indefinite.LApp.LowFull
