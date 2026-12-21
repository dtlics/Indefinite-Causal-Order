import Indefinite.V2HaarOrderIdentities
import Indefinite.V2HaarUnequalTransfer

/-!
# Operator identities for the continuous unequal-budget tests

The two order tests are related by the same alignment partial isometry used
in the parity comparison. The measurement, both tests and all four variations
use a common sample. No accuracy assumption is required for these identities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal
noncomputable section

open Indefinite.LC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

include hk hlam hc

/-- Order conjugation, path support, parity commutation and Hermiticity
of all seven families after integrating the common record. -/
theorem order_identities : OrderIdentities S (tests P S HP i₀) := by
  refine order_identities_of_transfer S HP.p _ ?_
  intro T hconv hclosed hT
  exact tests_mem P S HP hk hlam hc i₀ hconv hclosed (fun _ => hT _)

/-- Conjugation on the supported output sectors exchanges the two order tests. -/
theorem M_second_eq :
    (tests P S HP i₀).Msecond =
      (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * (tests P S HP i₀).Mfirst *
        outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) :=
  (order_identities P S HP hk hlam hc i₀).second_eq

theorem M_first_mul_alignSecond :
    (tests P S HP i₀).Mfirst * outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
      outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) * (tests P S HP i₀).Msecond :=
  (order_identities P S HP hk hlam hc i₀).intertwine

end
end Indefinite.LApp.Haar.Unequal
