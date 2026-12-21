import Indefinite.V2HaarFullSignedCommute

/-!
# Restricting the marked-path test to returned control zero

Projection to control zero recovers the original marked-path operator.
This projection commutes with each record before averaging the tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open Matrix MeasureTheory QIT
open scoped Kronecker Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section

open LC

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ}
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

theorem signedControl_mul_botProj (c : Fin 2) :
    signedControl P k c * outRefOp P (Lab2 k) (Lab2 k) (ctrlBotProj S) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlBotProj S c) := by
  simp only [signedControl, ctrlBotProj, wtCtrlBotProj, outRefOp_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem signedControl_commute_mark (c : Fin 2) (z : Weights k P.L) :
    Commute (signedControl P k c) (mark P S z) := by
  unfold mark
  refine Commute.sum_right _ _ _ fun s _ => ?_
  exact (signedControl_commute_lift P c _).mul_right (signedControl_commute_op2 P S c (by simp) _)

theorem signedControl_commute_mark_record (c : Fin 2) (R : CMatrix (RefEnv2 P.L k)) (z : Weights k P.L) :
    Commute (signedControl P k c)
      (sandwich P S R (lift P R) (rawTests P S z)).MW := by
  change Commute (signedControl P k c) (outRefOp P (Lab2 k) (Lab2 k) (ctrlBotProj S) *
    ((lift P R)ᴴ * mark P S z * lift P R))
  rw [lift_conjTranspose]
  exact (signedControl_commute_target P k c (S.pathProj .bot)).mul_right
    (((signedControl_commute_lift P c Rᴴ).mul_right
      (signedControl_commute_mark P S c z)).mul_right (signedControl_commute_lift P c R))

theorem signedControl_commute_mark_kernel (c : Fin 2) (a : ℝ) (x : Draws k P.L) :
    Commute (signedControl P k c) (kernel P S a x).MW := by
  simp only [Coeff.MW, kernel, Prod.fst_sum]
  refine Commute.sum_right _ _ _ fun b _ => ?_
  exact signedControl_commute_mark_record P S c (rawRef b x) (weights b (inputs P.pattern a b x))

theorem signed_kernel_MW (a : ℝ) (x : Draws k P.L) :
    (Haar.kernel P S a x).MW =
      signedControl P k 0 * (Full.kernel P S a x).MW := by
  simp only [Coeff.MW, Haar.kernel, Full.kernel, Prod.fst_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Haar.cook, Full.cook, Haar.sandwich, Full.sandwich,
    ← Matrix.mul_assoc, signedControl_mul_botProj P S]

private theorem commute_integral_mark {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Coeff k P) (M : CMatrix (OmegaOut2 P k))
    (h : ∀ x, Commute M (f x).MW) :
    Commute M (∫ x, f x ∂μ).MW := by
  by_cases hf : Integrable f μ
  · let L : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
      toFun := fun x => M * x.MW
      map_add' := fun x y => by
        change M * (x.MW + y.MW) = _
        rw [Matrix.mul_add]
      map_smul' := fun a x => by
        change M * (a • x.MW) = a • (M * x.MW)
        rw [Matrix.mul_smul] }
    let R : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
      toFun := fun x => x.MW * M
      map_add' := fun x y => by
        change (x.MW + y.MW) * M = _
        rw [Matrix.add_mul]
      map_smul' := fun a x => by
        change (a • x.MW) * M = a • (x.MW * M)
        rw [Matrix.smul_mul] }
    change L (∫ x, f x ∂μ) = R (∫ x, f x ∂μ)
    refine Eq.trans (L.integral_comp_comm hf).symm (Eq.trans ?_ (R.integral_comp_comm hf))
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (h x).eq)
  · rw [integral_undef hf]
    exact Commute.zero_right _

private theorem project_integral_mark {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → Coeff k P) (M : CMatrix (OmegaOut2 P k))
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, (f x).MW = M * (g x).MW) :
    (∫ x, f x ∂μ).MW = M * (∫ x, g x ∂μ).MW := by
  let L : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
    toFun := fun x => x.MW
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let R : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
    toFun := fun x => M * x.MW
    map_add' := fun x y => by
      change M * (x.MW + y.MW) = _
      rw [Matrix.mul_add]
    map_smul' := fun a x => by
      change M * (a • x.MW) = a • (M * x.MW)
      rw [Matrix.mul_smul] }
  change L (∫ x, f x ∂μ) = R (∫ x, g x ∂μ)
  refine Eq.trans (L.integral_comp_comm hf).symm (Eq.trans ?_ (R.integral_comp_comm hg))
  exact integral_congr_ae (Filter.Eventually.of_forall h)

/-- The restricted marked-path test equals the projection of the path-only test. -/
theorem signed_MW {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) :
    (Haar.tests P S HP.a i₀).MW =
      signedControl P k 0 * (Full.tests P S HP.a i₀).MW ∧
    Commute (signedControl P k 0) (Full.tests P S HP.a i₀).MW := by
  constructor
  · exact project_integral_mark P _ (Haar.kernel P S HP.a) (Full.kernel P S HP.a)
      (signedControl P k 0) (Haar.tests_integrable P S HP hlam hc i₀)
      (Full.tests_integrable P S HP hlam hc i₀) (signed_kernel_MW P S HP.a)
  · exact commute_integral_mark P _ (Full.kernel P S HP.a) _
      (signedControl_commute_mark_kernel P S 0 HP.a)

end
end Indefinite.LApp.Haar.Full
