import Indefinite.V2HaarCenteredCore

/-!
# Backward data from compressed centered slots

The slot hypotheses determine a centered test with the same family and
correction as the second-order U variation. Its score and both L² terms
are identified separately.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.CenteredU
noncomputable section

open LC

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {x : Coeff k P} {B : USlots k P.L} (h : CenteredU S p x B) (hp : p ∈ Set.Icc (0 : ℝ) 1)

def backward :
    BackwardData S P true (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩)
      {H : PIdx k // H ≠ 0} where
  flow H := uFlow2 H.1
  flow_mp H z := uFlow2_mp H.1 z
  flow_zero H := uFlow2_zero H.1
  flow_add H z t := uFlow2_add H.1 z t
  continuous_flow H := continuous_uFlow2 H.1
  dVA H := dVA_u S p H.1
  dVB _ _ := 0
  hasDerivAt_VA H θ i j := by
    have hd := hasDerivAt_boxA2_uFlow2 S p 0 0 0 H.1 θ 0 i j
    simpa [uFlow2_zero, dVA_u] using hd
  hasDerivAt_VB H θ i j := by
    simpa [boxB2_uFlow2] using hasDerivAt_const (0 : ℝ) (boxB2 S θ i j)
  continuous_dVA H := continuous_dVA_u S p H.1
  continuous_dVB _ := continuous_const
  deriv_retOnly H i θ hi := by
    have hpat : P.pattern i = true := by
      cases hp' : P.pattern i <;> simp [hp'] at hi ⊢
    exact slotOp_eq_zero_of_true P (dVA_u S p H.1 θ) hpat
  deriv_centered H _ θ hi := dVA_u_centered S p P H.1 hi θ
  corr := alignCorr S true
  corr_unitary θ := alignCorr_mem_unitaryGroup S true θ
  continuous_corr := continuous_alignCorr S true
  corr_outOnly θ := ⟨alignCorrOut S true θ, rfl⟩
  gen H := alignGen S true H.1
  gen_isHermitian H := alignGen_isHermitian S true H.1
  gen_comm_Zh H := alignGen_mul_alignZh S true H.1
  gen_outOnly _ := ⟨_, rfl⟩
  hasDerivAt_corr H θ i j := hasDerivAt_alignCorr_uFlow2 S H.1 θ i j
  ideal_parity θ := ideal_parity_trace S p 0 0 0 θ hp ⟨by norm_num, by norm_num⟩ true
  coeff H t _ := B H.1 t
  herm H t _ := h.herm H.1 t
  suppLE H t _ := h.supp H.1 t
  centered H t θ := h.center H.1 t θ
  outOnly H t _ ht := h.outOnly H.1 t ht
  invariant _ _ _ _ := rfl
  continuous_coeff _ _ := continuous_const
  comm_refZ H t _ := h.commZ H.1 t
  comm_refX H t _ := h.commX H.1 t

def instanceU : TC.CenteredTestInstance S P where
  π := true
  fam := fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩
  𝒜 := {H : PIdx k // H ≠ 0}
  back := h.backward hp

theorem w_eq (θ : Theta2 k) :
    (h.backward hp).w θ = Coeff.corrected S p P true θ := rfl

theorem Dv_eq (θ : Theta2 k) : (h.backward hp).Dv θ = x.DU S p θ := by
  let v := fun H : PIdx k =>
    derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_u S p H θ) 0 (basisInput S true)
  change (∑ H : {H : PIdx k // H ≠ 0}, lift P (∑ t, B H.1 t) *ᵥ v H.1) =
    ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (x.BUsum H) *ᵥ v H
  simp_rw [h.total]
  exact (Finset.sum_subtype (p := fun H : PIdx k => H ≠ 0) (Finset.univ.erase (0 : PIdx k))
    (fun H => by simp [Finset.mem_erase])
    (fun H => lift P (x.BUsum H) *ᵥ v H)).symm

theorem Mtest_eq (θ : Theta2 k) : (h.backward hp).Mtest θ = x.Msecond := by
  change (∑ H : {H : PIdx k // H ≠ 0},
      outRefOp P (Lab2 k) (Lab2 k) (alignGen S true H.1) * lift P (∑ t, B H.1 t)) = x.Msecond
  simp_rw [h.total]
  exact h.output

theorem mean_eq : (h.instanceU hp).mean = x.aSecond S p := by
  unfold TC.CenteredTestInstance.mean instanceU Coeff.aSecond
  simp only [h.w_eq hp, h.Mtest_eq hp]
  rfl

theorem normM_eq :
    (h.instanceU hp).normM =
      L2 (haar2 k) (fun θ => x.Msecond *ᵥ Coeff.corrected S p P true θ) := by
  unfold TC.CenteredTestInstance.normM instanceU
  simp only [h.w_eq hp, h.Mtest_eq hp]
  rfl

theorem normD_eq : (h.instanceU hp).normD = L2 (haar2 k) (x.DU S p) := by
  unfold TC.CenteredTestInstance.normD instanceU
  rw [show (h.backward hp).Dv = x.DU S p from funext (h.Dv_eq hp)]
  rfl

theorem normD_add_normM_eq :
    (h.instanceU hp).normD + (h.instanceU hp).normM = x.normSecond S p := by
  rw [h.normD_eq hp, h.normM_eq hp, Coeff.normSecond, add_comm]

end
end Indefinite.LApp.Haar.CenteredU
