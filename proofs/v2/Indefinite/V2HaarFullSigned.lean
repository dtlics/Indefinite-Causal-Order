import Indefinite.V2HaarCentered
import Indefinite.V2HaarFullCentered
import Indefinite.V2HaarFullSignedCore
import Indefinite.V2HaarFullSignedCommute

/-!
# Signed second-order score for the full returned control

Accuracy on the unperturbed family alone pays for the additional control
sector. The bound uses the observable norm of the full centered test.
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
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

local notation "Jold" => Haar.U_centeredTestInstance P S HP hk hlam hc i₀
local notation "Jfull" => U_centeredTestInstance P S HP hk hlam hc i₀

/-- Removing the returned-control condition costs at most √ε times the
RMS norm of the tested vector, even in absolute value. -/
theorem abs_signed_loss [NeZero D] {ε : ℝ} (hP : (Jold).fam.ErrOn P ε) :
    |(Jold).mean - (Jfull).mean| ≤ Real.sqrt ε * (Jfull).normM := by
  rw [Haar.U_centeredTestInstance_mean, U_centeredTestInstance_mean,
    U_centeredTestInstance_normM]
  obtain ⟨hproj, hcomm⟩ := signed_Msecond P S HP hlam hc i₀
  exact abs_aSecond_sub_le P S (highP_mem_Icc HP) hP _ _ hproj hcomm

theorem signed_loss [NeZero D] {ε : ℝ} (hP : (Jold).fam.ErrOn P ε) :
    (Jold).mean - (Jfull).mean ≤ Real.sqrt ε * (Jfull).normM :=
  (le_abs_self _).trans (abs_signed_loss P S HP hk hlam hc i₀ hP)

theorem signed_loss_of_error [NeZero D] {ε : ℝ} (hP : TC.ErrLEOnFam2 P S HP.p ε) :
    (Jold).mean - (Jfull).mean ≤ Real.sqrt ε * (Jfull).normM :=
  signed_loss P S HP hk hlam hc i₀
    (Haar.U_centeredTestInstance_errOn P S HP hk hlam hc i₀ hP.toZero)

end
end Indefinite.LApp.Haar.Full
