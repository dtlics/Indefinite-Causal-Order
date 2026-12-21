import Indefinite.LAppDesign

/-!
# Uniform mixtures of rotations of a projective design

An arbitrary finite family of unitary rotations of one weighted projective 3-design
can be pooled into a single weighted projective 3-design. Independent draws from
the pooled design split exactly into uniform rotation labels and independent
draws from the original design. The test function in this identity
may depend on the entire tuple of outcomes.
-/

open scoped Matrix
open Matrix QIT

namespace Indefinite.LApp.Design

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Design ι)

theorem third_moment_rot (U : Matrix.unitaryGroup ι ℂ) :
    ∑ j, (D.w j : ℂ) • Design.tpow
      (vecMulVec ((U : CMatrix ι) *ᵥ D.g j) (star ((U : CMatrix ι) *ᵥ D.g j))) 3 =
      (Nat.choose (Fintype.card ι + 2) 3 : ℂ)⁻¹ • symmetricProjectionMatrix (a := ι) 3 := by
  calc
    _ = unitaryTwirlIntegrand 3
        (∑ j, (D.w j : ℂ) • Design.tpow (vecMulVec (D.g j) (star (D.g j))) 3) U := by
      simp only [← LAppDesignAux.integrand_eq, unitaryTwirlIntegrand, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [D.third_moment, unitaryTwirlIntegrand, Matrix.mul_smul, Matrix.smul_mul,
        unitaryTensorPowerMatrix_mul_symmetricProjectionMatrix, Matrix.mul_assoc,
        Matrix.mem_unitaryGroup_iff.mp (unitaryTensorPowerMatrix U 3).property,
        Matrix.mul_one]

variable {K : ℕ} [NeZero K] (U : Fin K → Matrix.unitaryGroup ι ℂ)

private theorem third_moment_rotMix :
    ∑ p : Fin (K * D.K),
      (((K : ℝ)⁻¹ * D.w (finProdFinEquiv.symm p).2 : ℝ) : ℂ) •
      Design.tpow (vecMulVec
        ((U (finProdFinEquiv.symm p).1 : CMatrix ι) *ᵥ D.g (finProdFinEquiv.symm p).2)
        (star ((U (finProdFinEquiv.symm p).1 : CMatrix ι) *ᵥ D.g (finProdFinEquiv.symm p).2))) 3 =
      (Nat.choose (Fintype.card ι + 2) 3 : ℂ)⁻¹ • symmetricProjectionMatrix (a := ι) 3 := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := K) (n := D.K)), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_smul]
  calc
    _ = ∑ _ : Fin K, (K : ℂ)⁻¹ •
        ((Nat.choose (Fintype.card ι + 2) 3 : ℂ)⁻¹ • symmetricProjectionMatrix (a := ι) 3) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.smul_sum, D.third_moment_rot]
    _ = _ := by
      have hK : (K : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne K)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, mul_inv_cancel₀ hK, one_smul]

/-- The disjoint union of `K` rotated copies, with equal mass assigned to each copy. -/
def rotMix : Design ι where
  K := K * D.K
  w p := (K : ℝ)⁻¹ * D.w (finProdFinEquiv.symm p).2
  g p := (U (finProdFinEquiv.symm p).1 : CMatrix ι) *ᵥ D.g (finProdFinEquiv.symm p).2
  w_nonneg _ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (D.w_nonneg _)
  g_unit _ := LAppDesignAux.unit_mulVec _ (D.g_unit _)
  third_moment := D.third_moment_rotMix U

theorem rotMix_K : (D.rotMix U).K = K * D.K := rfl

@[simp] theorem rotMix_w (i : Fin K) (j : Fin D.K) :
    (D.rotMix U).w (finProdFinEquiv (i, j)) = (K : ℝ)⁻¹ * D.w j := by
  simp only [rotMix, Equiv.symm_apply_apply]

@[simp] theorem rotMix_g (i : Fin K) (j : Fin D.K) :
    (D.rotMix U).g (finProdFinEquiv (i, j)) = (U i : CMatrix ι) *ᵥ D.g j := by
  simp only [rotMix, Equiv.symm_apply_apply]

private def rotMixEquiv (I : Type*) :
    ((I → Fin K) × (I → Fin D.K)) ≃ (I → Fin (D.rotMix U).K) where
  toFun p i := finProdFinEquiv (p.1 i, p.2 i)
  invFun p := (fun i => (finProdFinEquiv.symm (p i)).1, fun i => (finProdFinEquiv.symm (p i)).2)
  left_inv p := by ext <;> simp
  right_inv p := by funext i; exact (finProdFinEquiv (m := K) (n := D.K)).apply_symm_apply (p i)

/-- Exact expansion of every finite product of the mixed design, including for nonlinear
functions of multiple observations and the empty product. -/
theorem rotMix_sum {I E : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid E] [Module ℝ E]
    (f : (I → ι → ℂ) → E) :
    (∑ j : I → Fin (D.rotMix U).K, (∏ i, (D.rotMix U).w (j i)) • f (fun i => (D.rotMix U).g (j i))) =
    (Fintype.card (I → Fin K) : ℝ)⁻¹ •
      ∑ t : I → Fin K, ∑ j : I → Fin D.K, (∏ i, D.w (j i)) •
        f (fun i => (U (t i) : CMatrix ι) *ᵥ D.g (j i)) := by
  rw [← Equiv.sum_comp (D.rotMixEquiv U I), Fintype.sum_prod_type, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∏ i, (D.rotMix U).w (finProdFinEquiv (t i, j i))) •
    f (fun i => (D.rotMix U).g (finProdFinEquiv (t i, j i))) = _
  simp only [rotMix_g, rotMix_w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    inv_pow, mul_smul]

/-- The product weights for independent design draws have total mass one. -/
theorem sum_weight_pi (I : Type*) [Fintype I] [DecidableEq I] [Nonempty ι] :
    (∑ j : I → Fin D.K, ∏ i, D.w (j i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : I) j => D.w j)]
  simp [D.sum_w]

/-- A uniform pointwise bound is preserved by the independent design average. -/
theorem norm_sum_weight_pi_le {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (I → Fin D.K) → E} {B : ℝ}
    (h : ∀ j, ‖f j‖ ≤ B) : ‖∑ j, (∏ i, D.w (j i)) • f j‖ ≤ B := by
  calc
    _ ≤ ∑ j : I → Fin D.K, (∏ i, D.w (j i)) * B := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      have hw : 0 ≤ ∏ i, D.w (j i) := Finset.prod_nonneg fun i _ => D.w_nonneg _
      rw [norm_smul, Real.norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (h j) hw
    _ = B := by rw [← Finset.sum_mul, D.sum_weight_pi, one_mul]

end

end Indefinite.LApp.Design
