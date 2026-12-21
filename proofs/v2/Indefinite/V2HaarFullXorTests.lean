import Indefinite.V2HaarFullXor
import Indefinite.V2HaarFullUnequalTransfer
import Indefinite.LAppWeightsDefA

/-!
The nontrivial (second-order) returning-control XOR commutes with the sampled
operator. The argument is pointwise in the record and passes through the
joint integral. It applies to finite records and both versions of the
continuous sampler, including unequal lists.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Kronecker Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section

open LC

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ}
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

theorem controlXor_commute_op1 (π : Bool) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (controlXor P k π) ((wtOutRegs P S).op1 a A) := by
  by_cases ha : a = .out
  · subst a
    cases π
    · exact Commute.one_left _
    · unfold Commute SemiconjBy
      simp only [controlXor, if_true, wtOutRegs, TC.Regs.cfg_op1_out, wtOutDataLens,
        TC.Lens.op_fst, TC.Lens.op_snd, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
  · rw [wtOutRegs_op1_of_ne_out P S ha]
    exact controlXor_commute_lift P π _

theorem controlXor_commute_op2 (π : Bool) {a b : TC.Addr P.L} (hab : a ≠ b)
    (A : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (controlXor P k π) ((wtOutRegs P S).op2 a b A) :=
  commute_op2_of_commute_op1 _ (controlXor_commute_op1 P S π) hab A

theorem controlXor_commute_jOut (π : Bool) (z : Weights k P.L) (s : Fin P.L) :
    Commute (controlXor P k π) (Weights.jOut P S z s) := by
  unfold Weights.jOut
  exact ((controlXor_commute_lift P π _).mul_right
    (controlXor_commute_op2 P S π (by simp) _)).mul_right (controlXor_commute_lift P π _)

theorem controlXor_commute_second (π : Bool) (z : Weights k P.L) :
    Commute (controlXor P k π) (second P S z) := by
  unfold second
  refine Commute.sum_right _ _ _ fun s _ => ?_
  refine Commute.sum_right _ _ _ fun t _ => ?_
  exact (((controlXor_commute_lift P π _).mul_right
    (controlXor_commute_jOut P S π z s)).mul_right (controlXor_commute_lift P π _)).smul_right _

theorem controlXor_commute_record (π : Bool) (R : CMatrix (RefEnv2 P.L k)) (z : Weights k P.L) :
    Commute (controlXor P k π)
      (sandwich P S R (lift P R) (rawTests P S z)).Msecond := by
  change Commute (controlXor P k π) (outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) *
    ((lift P R)ᴴ * second P S z * lift P R))
  rw [lift_conjTranspose]
  exact (controlXor_commute_target P k π (S.pathProj .zero)).mul_right
    (((controlXor_commute_lift P π Rᴴ).mul_right
      (controlXor_commute_second P S π z)).mul_right (controlXor_commute_lift P π R))

theorem controlXor_commute_kernel (π : Bool) (a : ℝ) (x : Draws k P.L) :
    Commute (controlXor P k π) (kernel P S a x).Msecond := by
  simp only [Coeff.Msecond, kernel, Prod.snd_sum, Prod.fst_sum]
  refine Commute.sum_right _ _ _ fun b _ => ?_
  exact controlXor_commute_record P S π (rawRef b x) (weights b (inputs P.pattern a b x))

private theorem commute_integral_second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Coeff k P) (M : CMatrix (OmegaOut2 P k))
    (h : ∀ x, Commute M (f x).Msecond) :
    Commute M (∫ x, f x ∂μ).Msecond := by
  by_cases hf : Integrable f μ
  · let L : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
      toFun := fun x => M * x.Msecond
      map_add' := fun x y => by
        change M * (x.Msecond + y.Msecond) = _
        rw [Matrix.mul_add]
      map_smul' := fun a x => by
        change M * (a • x.Msecond) = a • (M * x.Msecond)
        rw [Matrix.mul_smul] }
    let R : Coeff k P →L[ℝ] CMatrix (OmegaOut2 P k) := LinearMap.toContinuousLinearMap {
      toFun := fun x => x.Msecond * M
      map_add' := fun x y => by
        change (x.Msecond + y.Msecond) * M = _
        rw [Matrix.add_mul]
      map_smul' := fun a x => by
        change (a • x.Msecond) * M = a • (x.Msecond * M)
        rw [Matrix.smul_mul] }
    change L (∫ x, f x ∂μ) = R (∫ x, f x ∂μ)
    refine Eq.trans (L.integral_comp_comm hf).symm (Eq.trans ?_ (R.integral_comp_comm hf))
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (h x).eq)
  · rw [integral_undef hf]
    exact Commute.zero_right _

theorem controlXor_commute_tests (π : Bool) (a : ℝ) (i₀ : TC.Dat k) :
    Commute (controlXor P k π) (tests P S a i₀).Msecond :=
  commute_integral_second P _ (kernel P S a) _ (controlXor_commute_kernel P S π a)

/-- The exact Haar tests have the same four inequalities with the returned
control convention of the manuscript. -/
theorem xorGood_tests_iff (p w u a : ℝ) (i₀ : TC.Dat k) :
    XorGood S p w u (tests P S a i₀) ↔ Good S p w u (tests P S a i₀) :=
  xorGood_iff S p w u _ (controlXor_commute_tests P S true a i₀)

namespace Unequal

theorem controlXor_commute_kernel (π : Bool) (θ a : ℝ) (x : Draws k P.L) :
    Commute (controlXor P k π) (kernel P S θ a x).Msecond := by
  simp only [Coeff.Msecond, kernel, Prod.snd_sum, Prod.fst_sum]
  refine Commute.sum_right _ _ _ fun b _ => ?_
  exact controlXor_commute_record P S π (rawRef b x)
    (Haar.Unequal.weights P.pattern θ b (inputs P.pattern a b x))

variable {cs : TC.HighConsts} (HP : TC.HighParams cs k)

theorem controlXor_commute_tests (π : Bool) (i₀ : TC.Dat k) :
    Commute (controlXor P k π) (tests P S HP i₀).Msecond :=
  commute_integral_second P _ (kernel P S (cs.lam / HP.β) HP.a) _
    (controlXor_commute_kernel P S π (cs.lam / HP.β) HP.a)

theorem xorGood_tests_iff (p w u : ℝ) (i₀ : TC.Dat k) :
    XorGood S p w u (tests P S HP i₀) ↔ Good S p w u (tests P S HP i₀) :=
  xorGood_iff S p w u _ (controlXor_commute_tests P S HP true i₀)

end Unequal

variable {P S} {p : ℝ}

theorem controlXor_commute_ofWeight (π : Bool) (W : WeightData S p P) :
    Commute (controlXor P k π) (ofWeight W).Msecond := by
  rw [ofWeight_eq_records]
  simp only [Coeff.Msecond, Prod.snd_sum, Prod.fst_sum]
  refine Commute.sum_right _ _ _ fun r _ => ?_
  exact controlXor_commute_record P S π (W.sampRefEnv r) (recordWeights W r)

theorem xorGood_ofWeight_iff (w u : ℝ) (W : WeightData S p P) :
    XorGood S p w u (ofWeight W) ↔ Good S p w u (ofWeight W) :=
  xorGood_iff S p w u _ (controlXor_commute_ofWeight true W)

end
end Indefinite.LApp.Haar.Full
