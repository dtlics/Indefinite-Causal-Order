import Indefinite.V2HaarCenteredData
import Indefinite.V2HaarCenteredTransfer

/-!
# The continuous U test as a centered-test instance

The instance uses the integrated slot coefficients `slotTests`. Its corrected
observable, derivative and two norm terms are the corresponding components
of the joint test `tests`. The resulting backward inequality applies to any
protocol accurate on the zero-bias family.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2000000

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar
noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

/-- The U test uses the actual Haar slot integrals at each B call. -/
def U_centeredTestInstance : TC.CenteredTestInstance S P :=
  (centeredU_tests P S HP hk hlam hc i₀).instanceU (LC.highP_mem_Icc HP)

local notation "J" => U_centeredTestInstance P S HP hk hlam hc i₀
local notation "x₀" => tests P S HP.a i₀

@[simp] theorem U_centeredTestInstance_π : (J).π = true := rfl

theorem U_centeredTestInstance_fam (hp : HP.p ∈ Set.Icc (0 : ℝ) 1) :
    (J).fam = LC.fam2 S HP.p 0 0 0 hp ⟨by norm_num, by norm_num⟩ := rfl

theorem U_centeredTestInstance_coeff (H : {H : LC.PIdx k // H ≠ 0})
    (t : Fin P.L) (θ : LC.Theta2 k) :
    (J).back.coeff H t θ = slotTests P HP.a i₀ H.1 t := rfl

theorem U_centeredTestInstance_Mtest (θ : LC.Theta2 k) :
    (J).back.Mtest θ = (x₀).Msecond :=
  (centeredU_tests P S HP hk hlam hc i₀).Mtest_eq (LC.highP_mem_Icc HP) θ

theorem U_centeredTestInstance_Dv (θ : LC.Theta2 k) :
    (J).back.Dv θ = (x₀).DU S HP.p θ :=
  (centeredU_tests P S HP hk hlam hc i₀).Dv_eq (LC.highP_mem_Icc HP) θ

theorem U_centeredTestInstance_mean :
    (J).mean = (x₀).aSecond S HP.p :=
  (centeredU_tests P S HP hk hlam hc i₀).mean_eq (LC.highP_mem_Icc HP)

theorem U_centeredTestInstance_normD :
    (J).normD = LC.L2 (LC.haar2 k) ((x₀).DU S HP.p) :=
  (centeredU_tests P S HP hk hlam hc i₀).normD_eq (LC.highP_mem_Icc HP)

theorem U_centeredTestInstance_normM :
    (J).normM =
      LC.L2 (LC.haar2 k) (fun θ => (x₀).Msecond *ᵥ Coeff.corrected S HP.p P true θ) :=
  (centeredU_tests P S HP hk hlam hc i₀).normM_eq (LC.highP_mem_Icc HP)

theorem U_centeredTestInstance_normD_add_normM :
    (J).normD + (J).normM = (x₀).normSecond S HP.p :=
  (centeredU_tests P S HP hk hlam hc i₀).normD_add_normM_eq (LC.highP_mem_Icc HP)

theorem U_centeredTestInstance_errOn [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S HP.p ε) : (J).fam.ErrOn P ε :=
  hP.fam2_errOn (LC.highP_mem_Icc HP)

include hk hlam hc in
/-- Direct backward estimate from the continuous centered-test instance. -/
theorem a_second_bound_of_error [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S HP.p ε) :
    |(x₀).aSecond S HP.p| ≤ 2 * Real.sqrt ε * (x₀).normSecond S HP.p := by
  have h := (J).abs_mean_le_of_error (U_centeredTestInstance_errOn P S HP hk hlam hc i₀ hP)
  rwa [U_centeredTestInstance_mean, U_centeredTestInstance_normD_add_normM] at h

end
end Indefinite.LApp.Haar
