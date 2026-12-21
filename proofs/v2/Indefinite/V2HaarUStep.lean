import Indefinite.LAppDerivUSupport
import Indefinite.V2HaarSupplyAction

/-! # Directional derivative on the sampled supply history -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
open Indefinite.LApp.LAppDerivUVAAux hiding derivU_h_step1_le

namespace Indefinite.LApp.Sampled.LAppDerivUVAAux
noncomputable section

variable {k D : ℕ}

/-- Apply the Pauli derivative bound to the whole A history.
The input filters at both ends of the second-order test use the same parameter. -/
theorem derivU_h_step1_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (_hc : P.CountLE HP.m HP.ℓ) {p : ℝ} (h₀ : Fin 2) (θ : LC.Theta2 k)
    (L₀ : (c_cnt : Fin (HP.m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (hL₀ : ∀ U : LC.U (LC.Bits k),
      supplyHist L₀ (U : CMatrix (TC.Dat k)) =
        LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
          (LC.basisInput S true) P.L) :
    let Wmap : CMatrix (TC.Dat k) →ₗ[ℂ]
        CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      { toFun := fun M => LC.lift P (derivUMap P des HP.a HP.a M)
        map_add' := fun M N => by
          rw [map_add]; ext ω₁ ω₂
          simp only [LC.lift, Matrix.kroneckerMap_apply, Matrix.add_apply]; ring
        map_smul' := fun z M => by
          rw [map_smul]; ext ω₁ ω₂
          simp only [LC.lift, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    let L (c_cnt : Fin (HP.m + 1)) :=
      LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt
    ∫ U, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k) ≤
      ∫ g, ∑ y, ‖(supplyIso (fun c_cnt => Wmap (supplyM g) * L c_cnt) *ᵥ
        (ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
          (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g))) y‖ ^ 2
        ∂cgaussPi (TC.Dat k × TC.Dat k) := by
  intro Wmap L
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hcard_sq : (Fintype.card (TC.Dat k) : ℂ) ^ 2 = (4 ^ k : ℂ) := by
    have h1 : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
    rw [h1]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hterm_eq : ∀ U : LC.U (LC.Bits k),
      ∑ ω, ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 =
      ∑ ω, ‖(∑ a : {H : LC.PIdx k // H ≠ 0},
          Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli a.1)ᵀ) *ᵥ
            supplyHistDeriv L (LC.pauli a.1) (U : CMatrix (TC.Dat k))) ω‖ ^ 2 := fun U => by
    have hvec : (∑ a : {H : LC.PIdx k // H ≠ 0},
          Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli a.1)ᵀ) *ᵥ
            supplyHistDeriv L (LC.pauli a.1) (U : CMatrix (TC.Dat k))) =
        (LC.flowSign h₀ : ℂ) • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true)) := by
      rw [Finset.smul_sum]
      refine (Finset.sum_bij (fun (a : {H : LC.PIdx k // H ≠ 0}) _ => a.1)
        (fun a _ => Finset.mem_erase.2 ⟨a.2, Finset.mem_univ _⟩)
        (fun a b _ _ h => Subtype.ext h)
        (fun H hH => ⟨⟨H, (Finset.mem_erase.mp hH).1⟩, Finset.mem_univ _, rfl⟩)
        fun a _ => ?_)
      have hpost : supplyHistDeriv L (LC.pauli a.1) (U : CMatrix (TC.Dat k)) =
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            supplyHistDeriv L₀ (LC.pauli a.1) (U : CMatrix (TC.Dat k)) := by
        unfold supplyHistDeriv; rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun c_cnt _ => (Matrix.mulVec_mulVec _ _ _).symm
      have hder := supplyHistDeriv_eq_deriv_U P S p h₀ a.1 (setThetaU θ h₀ U) (LC.basisInput S true) L₀
        (fun U' => by
          have hset : setThetaU (setThetaU θ h₀ U) h₀ U' = setThetaU θ h₀ U' := by
            rcases θ with ⟨⟨G, ⟨U0, U1⟩⟩, VW⟩; fin_cases h₀ <;> rfl
          rw [hset]; exact hL₀ U')
      have hpair : pairAtU (setThetaU θ h₀ U).1.2 h₀ = U := by
        rcases θ with ⟨⟨G, ⟨U0, U1⟩⟩, VW⟩; fin_cases h₀ <;> rfl
      rw [hpair] at hder
      rw [hpost, hder, Matrix.mulVec_smul, prefDerivU_eq_sum, Matrix.mulVec_smul, hcard_sq]
      congr 1
      have hbu := derivBUsum_mulVec_eq_derivUMap_of_side P des HP.a HP.a a.1
        (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          prefDerivU P S p h₀ a.1 (setThetaU θ h₀ U) (LC.basisInput S true) P.L)
        (derivDvU_h_side P S p h₀ a.1 (setThetaU θ h₀ U))
      rw [prefDerivU_eq_sum] at hbu
      exact hbu.symm
    rw [hvec]
    have hnorm1 : ‖(LC.flowSign h₀ : ℂ)‖ = 1 := by fin_cases h₀ <;> simp [LC.flowSign]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm1, one_mul]
  have htr : ∀ a : {H : LC.PIdx k // H ≠ 0}, (LC.pauli a.1).trace = 0 := fun a => by
    rw [LC.trace_pauli, if_neg a.2]
  exact (integral_congr_ae (Filter.Eventually.of_forall hterm_eq)).trans_le
    (eq_deriv_pauli L (fun a : {H : LC.PIdx k // H ≠ 0} => LC.pauli a.1)
      htr (pauli_nonzero_comp_uva k) Wmap)

end
end Indefinite.LApp.Sampled.LAppDerivUVAAux
