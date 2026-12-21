import Indefinite.V2HaarFullSignedDefs
import Indefinite.V2HaarFullXorTests
import Indefinite.V2HaarHaarTransfer

/-!
# Restricting the second output test to the returned control

Selection of the returned control commutes with the second output observable
at each record. Its product with the path-only test is exactly the
control-restricted test. The identities pass through the common integral.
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
open private commute_integral_second from Indefinite.V2HaarFullXorTests

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ}
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

theorem signedControl_matrix (k : ℕ) (c : Fin 2) :
    signedControl P k c =
      (((Matrix.single c c (1 : ℂ) : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
        (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (RefEnv2 P.L k)) := by
  ext ω ω'
  simp only [signedControl, outRefOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ω.1.2 = ω'.1.2 <;> by_cases h2 : ω.2.1 = ω'.2.1 <;>
    by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]

theorem signedControl_commute_lift (c : Fin 2) (X : CMatrix (RefEnv2 P.L k)) :
    Commute (signedControl P k c) (lift P X) := by
  unfold Commute SemiconjBy
  simp only [signedControl_matrix, lift, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem signedControl_commute_target (k : ℕ) (c : Fin 2) (T : CMatrix (Fin D)) :
    Commute (signedControl P k c)
      (outRefOp P (Lab2 k) (Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ T) ⊗ₖ (1 : CMatrix (Ref k)))) := by
  unfold Commute SemiconjBy
  simp only [signedControl, outRefOp_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem signedControl_mul_pathProj (c : Fin 2) :
    signedControl P k c * outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) := by
  simp only [signedControl, ctrlPathProj, wtCtrlPathProj, outRefOp_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem signedControl_commute_op1 (c : Fin 2) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (signedControl P k c) ((wtOutRegs P S).op1 a A) := by
  by_cases ha : a = .out
  · subst a
    unfold Commute SemiconjBy
    simp only [signedControl_matrix, wtOutRegs, TC.Regs.cfg_op1_out, wtOutDataLens,
        TC.Lens.op_fst, TC.Lens.op_snd, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
  · rw [wtOutRegs_op1_of_ne_out P S ha]
    exact signedControl_commute_lift P c _

theorem signedControl_commute_op2 (c : Fin 2) {a b : TC.Addr P.L} (hab : a ≠ b)
    (A : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (signedControl P k c) ((wtOutRegs P S).op2 a b A) :=
  commute_op2_of_commute_op1 _ (signedControl_commute_op1 P S c) hab A

theorem signedControl_commute_jOut (c : Fin 2) (z : Weights k P.L) (s : Fin P.L) :
    Commute (signedControl P k c) (Weights.jOut P S z s) := by
  unfold Weights.jOut
  exact ((signedControl_commute_lift P c _).mul_right
    (signedControl_commute_op2 P S c (by simp) _)).mul_right (signedControl_commute_lift P c _)

theorem signedControl_commute_second (c : Fin 2) (z : Weights k P.L) :
    Commute (signedControl P k c) (second P S z) := by
  unfold second
  refine Commute.sum_right _ _ _ fun s _ => ?_
  refine Commute.sum_right _ _ _ fun t _ => ?_
  exact (((signedControl_commute_lift P c _).mul_right
    (signedControl_commute_jOut P S c z s)).mul_right (signedControl_commute_lift P c _)).smul_right _

theorem signedControl_commute_record (c : Fin 2) (R : CMatrix (RefEnv2 P.L k)) (z : Weights k P.L) :
    Commute (signedControl P k c)
      (sandwich P S R (lift P R) (rawTests P S z)).Msecond := by
  change Commute (signedControl P k c) (outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) *
    ((lift P R)ᴴ * second P S z * lift P R))
  rw [lift_conjTranspose]
  exact (signedControl_commute_target P k c (S.pathProj .zero)).mul_right
    (((signedControl_commute_lift P c Rᴴ).mul_right
      (signedControl_commute_second P S c z)).mul_right (signedControl_commute_lift P c R))

theorem signedControl_commute_kernel (c : Fin 2) (a : ℝ) (x : Draws k P.L) :
    Commute (signedControl P k c) (kernel P S a x).Msecond := by
  simp only [Coeff.Msecond, kernel, Prod.snd_sum, Prod.fst_sum]
  refine Commute.sum_right _ _ _ fun b _ => ?_
  exact signedControl_commute_record P S c (rawRef b x) (weights b (inputs P.pattern a b x))

theorem signed_kernel_Msecond (a : ℝ) (x : Draws k P.L) :
    (Haar.kernel P S a x).Msecond =
      signedControl P k 1 * (Full.kernel P S a x).Msecond := by
  simp only [Coeff.Msecond, Haar.kernel, Full.kernel, Prod.snd_sum, Prod.fst_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Haar.cook, Full.cook, Haar.sandwich, Full.sandwich,
    ← Matrix.mul_assoc, signedControl_mul_pathProj P S]

private theorem project_integral_second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → Coeff k P) (M : CMatrix (OmegaOut2 P k))
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, (f x).Msecond = M * (g x).Msecond) :
    (∫ x, f x ∂μ).Msecond = M * (∫ x, g x ∂μ).Msecond := by
  let L : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
    toFun := fun x => x.Msecond
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let R : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
    toFun := fun x => M * x.Msecond
    map_add' := fun x y => by
      change M * (x.Msecond + y.Msecond) = _
      rw [Matrix.mul_add]
    map_smul' := fun a x => by
      change M * (a • x.Msecond) = a • (M * x.Msecond)
      rw [Matrix.mul_smul] }
  change L (∫ x, f x ∂μ) = R (∫ x, g x ∂μ)
  refine Eq.trans (L.integral_comp_comm hf).symm (Eq.trans ?_ (R.integral_comp_comm hg))
  exact integral_congr_ae (Filter.Eventually.of_forall h)

/-- Exact operator projection and commutation for the two Haar tests. -/
theorem signed_Msecond {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) :
    (Haar.tests P S HP.a i₀).Msecond =
      signedControl P k 1 * (Full.tests P S HP.a i₀).Msecond ∧
    Commute (signedControl P k 1) (Full.tests P S HP.a i₀).Msecond := by
  constructor
  · exact project_integral_second P _ (Haar.kernel P S HP.a) (Full.kernel P S HP.a)
      (signedControl P k 1) (Haar.tests_integrable P S HP hlam hc i₀)
      (Full.tests_integrable P S HP hlam hc i₀) (signed_kernel_Msecond P S HP.a)
  · exact commute_integral_second P _ (Full.kernel P S HP.a) _
      (signedControl_commute_kernel P S 1 HP.a)

end
end Indefinite.LApp.Haar.Full
