import Indefinite.V2HaarFullCenteredGen
import Indefinite.V2HaarFullCenteredParity
import Indefinite.V2HaarFullCenteredSlots
import Indefinite.V2HaarFullCenteredReconstruction
import Indefinite.V2HaarFullFacts
import Indefinite.V2HaarFullClosed

/-!
# A centered U test for both control values

The variation, fixed slot integrals, parity and centering use the actual
record protocol. The generator and correction act on the target and are
tensored with the identity on the returned control. Both the output test
and the weighted derivative recover the corresponding path-only Haar tests.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2500000

open Matrix MeasureTheory QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section
open LC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

local notation "hs" => centeredU_tests P S HP hk hlam hc i₀
local notation "hp" => LC.highP_mem_Icc HP

/-- Complete backward data with the path-only generator and correction. -/
def U_backward_data :
    BackwardData S P true (fam2 S HP.p 0 0 0 hp ⟨by norm_num, by norm_num⟩)
      {H : PIdx k // H ≠ 0} where
  flow H := uFlow2 H.1
  flow_mp H z := uFlow2_mp H.1 z
  flow_zero H := uFlow2_zero H.1
  flow_add H z t := uFlow2_add H.1 z t
  continuous_flow H := continuous_uFlow2 H.1
  dVA H := dVA_u S HP.p H.1
  dVB _ _ := 0
  hasDerivAt_VA H θ i j := by
    have hd := hasDerivAt_boxA2_uFlow2 S HP.p 0 0 0 H.1 θ 0 i j
    simpa [uFlow2_zero, dVA_u] using hd
  hasDerivAt_VB H θ i j := by
    simpa [boxB2_uFlow2] using hasDerivAt_const (0 : ℝ) (boxB2 S θ i j)
  continuous_dVA H := continuous_dVA_u S HP.p H.1
  continuous_dVB _ := continuous_const
  deriv_retOnly H i θ hi := by
    have hpat : P.pattern i = true := by
      cases hh : P.pattern i <;> simp [hh] at hi ⊢
    exact slotOp_eq_zero_of_true P (dVA_u S HP.p H.1 θ) hpat
  deriv_centered H _ θ hi := dVA_u_centered S HP.p P H.1 hi θ
  corr := Full.corr S true
  corr_unitary θ := Full.corr_unitary S true θ
  continuous_corr := Full.continuous_corr S true
  corr_outOnly θ := ⟨(1 : CMatrix (Fin 2)) ⊗ₖ wtCorrTarget S true θ, rfl⟩
  gen H := Full.gen S H.1
  gen_isHermitian H := Full.gen_isHermitian S H.1
  gen_comm_Zh H := Full.gen_mul_Zh S H.1
  gen_outOnly _ := ⟨_, rfl⟩
  hasDerivAt_corr H θ i j := Full.hasDerivAt_corr_uFlow2 S H.1 θ i j
  ideal_parity θ := Full.ideal_parity_trace S HP.p 0 0 0 θ hp ⟨by norm_num, by norm_num⟩ true
  coeff H t _ := slotTests P HP.a i₀ H.1 t
  herm H t _ := (hs).herm H.1 t
  suppLE H t _ := (hs).supp H.1 t
  centered H t θ := (hs).center H.1 t θ
  outOnly H t _ ht := (hs).outOnly H.1 t ht
  invariant _ _ _ _ := rfl
  continuous_coeff _ _ := continuous_const
  comm_refZ H t _ := (hs).commZ H.1 t
  comm_refX H t _ := (hs).commX H.1 t

def U_centeredTestInstance : TC.CenteredTestInstance S P where
  π := true
  fam := fam2 S HP.p 0 0 0 hp ⟨by norm_num, by norm_num⟩
  𝒜 := {H : PIdx k // H ≠ 0}
  back := U_backward_data P S HP hk hlam hc i₀

local notation "J" => U_centeredTestInstance P S HP hk hlam hc i₀
local notation "d₀" => U_backward_data P S HP hk hlam hc i₀
local notation "x₀" => tests P S HP.a i₀

@[simp] theorem U_centeredTestInstance_π : (J).π = true := rfl

theorem U_centeredTestInstance_fam (hq : HP.p ∈ Set.Icc (0 : ℝ) 1) :
    (J).fam = fam2 S HP.p 0 0 0 hq ⟨by norm_num, by norm_num⟩ := rfl

theorem U_centeredTestInstance_coeff (H : {H : PIdx k // H ≠ 0})
    (t : Fin P.L) (θ : Theta2 k) :
    (J).back.coeff H t θ = slotTests P HP.a i₀ H.1 t := rfl

theorem U_centeredTestInstance_gen (H : {H : PIdx k // H ≠ 0}) :
    (J).back.gen H = gen S H.1 := rfl

theorem U_centeredTestInstance_corr (θ : Theta2 k) :
    (J).back.corr θ = corr S true θ := rfl

theorem U_centeredTestInstance_flow (H : {H : PIdx k // H ≠ 0}) :
    (J).back.flow H = uFlow2 H.1 := rfl

theorem U_centeredTestInstance_w (θ : Theta2 k) :
    (J).back.w θ = corrected S HP.p P true θ := rfl

theorem U_centeredTestInstance_Mtest (θ : Theta2 k) : (J).back.Mtest θ = (x₀).Msecond := by
  change (∑ H : {H : PIdx k // H ≠ 0},
      outRefOp P (Lab2 k) (Lab2 k) (gen S H.1) * lift P (∑ t, slotTests P HP.a i₀ H.1 t)) =
        (x₀).Msecond
  simp_rw [sum_slotTests_eq P S HP hk hlam hc i₀]
  exact reconstructU_tests P S HP hk hlam hc i₀

theorem U_centeredTestInstance_Dv (θ : Theta2 k) : (J).back.Dv θ = (x₀).DU S HP.p θ := by
  let v := fun H : PIdx k =>
    derivFinal P (boxA2 S HP.p 0 0 0 θ) (boxB2 S θ) (dVA_u S HP.p H θ) 0 (basisInput S true)
  change (∑ H : {H : PIdx k // H ≠ 0}, lift P (∑ t, slotTests P HP.a i₀ H.1 t) *ᵥ v H.1) =
    ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P ((x₀).BUsum H) *ᵥ v H
  simp_rw [sum_slotTests_eq P S HP hk hlam hc i₀]
  exact (Finset.sum_subtype (p := fun H : PIdx k => H ≠ 0) (Finset.univ.erase (0 : PIdx k))
    (fun H => by simp [Finset.mem_erase])
    (fun H => lift P ((x₀).BUsum H) *ᵥ v H)).symm

theorem U_centeredTestInstance_mean :
    (J).mean = aSecond S HP.p x₀ := by
  unfold TC.CenteredTestInstance.mean aSecond
  simp only [U_centeredTestInstance_w, U_centeredTestInstance_Mtest]
  rfl

theorem U_centeredTestInstance_normD :
    (J).normD = L2 (haar2 k) ((x₀).DU S HP.p) := by
  unfold TC.CenteredTestInstance.normD
  rw [show (J).back.Dv = (x₀).DU S HP.p from
    funext (U_centeredTestInstance_Dv P S HP hk hlam hc i₀)]
  rfl

theorem U_centeredTestInstance_normM :
    (J).normM = L2 (haar2 k) (fun θ => (x₀).Msecond *ᵥ corrected S HP.p P true θ) := by
  unfold TC.CenteredTestInstance.normM
  simp only [U_centeredTestInstance_w, U_centeredTestInstance_Mtest]
  rfl

theorem U_centeredTestInstance_normD_add_normM :
    (J).normD + (J).normM = normSecond S HP.p x₀ := by
  rw [U_centeredTestInstance_normD, U_centeredTestInstance_normM, normSecond, add_comm]

theorem U_centeredTestInstance_errOn [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S HP.p ε) : (J).fam.ErrOn P ε :=
  hP.fam2_errOn hp

include hk hlam hc in
/-- The centered inequality for both returned control values together. -/
theorem a_second_bound_of_error [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S HP.p ε) :
    |aSecond S HP.p x₀| ≤ 2 * Real.sqrt ε * normSecond S HP.p x₀ := by
  have h := (J).abs_mean_le_of_error (U_centeredTestInstance_errOn P S HP hk hlam hc i₀ hP)
  rwa [U_centeredTestInstance_mean, U_centeredTestInstance_normD_add_normM] at h

end
end Indefinite.LApp.Haar.Full
