import Indefinite.V2HaarFullSignedCore

/-!
# The marked-path score on both control values

The W test uses input order zero. The control-zero component of the full
corrected output is unchanged. The other component contributes exactly
one inner product with the full tested vector, which we bound before
adding the derivative norm.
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
  (S : TC.Sectors k D)

/-- Agreement of the two corrections on the expected returned control. -/
theorem signedControl_corrected_false (p : ℝ) (θ : Theta2 k) :
    signedControl P k 0 *ᵥ Coeff.corrected S p P false θ =
      signedControl P k 0 *ᵥ corrected S p P false θ := by
  simp only [signedControl, Coeff.corrected, corrected, Matrix.mulVec_mulVec,
    outRefOp_conjTranspose, outRefOp_mul, wtCorr, wtCorrOut, wtAtCtrl, orderCtrl,
    Bool.false_eq_true, if_false, corr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_single,
    star_one, ← Matrix.mul_kronecker_mul, mul_add, mul_sub, Matrix.single_mul_single_same,
    Matrix.one_mul, mul_one, sub_self, Matrix.zero_kronecker, add_zero]

private theorem star_restrict (p : ℝ) (θ : Theta2 k) (x y : Coeff k P)
    (hproj : x.MW = signedControl P k 0 * y.MW)
    (hcomm : Commute (signedControl P k 0) y.MW) :
    let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
    let u := Coeff.corrected S p P false θ
    let v := corrected S p P false θ
    star u ⬝ᵥ ((Z * x.MW) *ᵥ u) =
      star (signedControl P k 0 *ᵥ v) ⬝ᵥ ((Z * y.MW) *ᵥ v) := by
  intro Z u v
  have hz := signedControl_parity P S 0
  have h := (hz.mul_right hcomm).eq
  have huv : signedControl P k 0 *ᵥ u = signedControl P k 0 *ᵥ v :=
    signedControl_corrected_false P S p θ
  have hp : (Z * x.MW) *ᵥ u = signedControl P k 0 *ᵥ ((Z * y.MW) *ᵥ v) := by
    unfold Z
    rw [hproj, ← Matrix.mul_assoc, ← hz.eq, Matrix.mul_assoc, h, ← Matrix.mulVec_mulVec,
      huv, Matrix.mulVec_mulVec, ← h, Matrix.mulVec_mulVec]
  rw [hp, ← huv, Matrix.star_mulVec, signedControl_hermitian, Matrix.dotProduct_mulVec]

/-- A pointwise bound on the wrong control suffices for any pair of
W tests related by projection. -/
theorem abs_aStar_sub_le {p ε : ℝ}
    (hwrong : ∀ θ : Theta2 k,
      ∑ ω, ‖(signedControl P k 1 *ᵥ corrected S p P false θ) ω‖ ^ 2 ≤ ε)
    (x y : Coeff k P)
    (hproj : x.MW = signedControl P k 0 * y.MW)
    (hcomm : Commute (signedControl P k 0) y.MW) :
    |aStar S p y - x.aStar S p| ≤
      Real.sqrt ε * L2 (haar2 k) (fun θ => y.MW *ᵥ corrected S p P false θ) := by
  let v := corrected S p P false
  let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  let w := fun θ => (Z * y.MW) *ᵥ v θ
  let q := fun (c : Fin 2) θ => signedControl P k c *ᵥ v θ
  let g := fun (c : Fin 2) θ => (star (q c θ) ⬝ᵥ w θ).re
  have hv : Continuous v := continuous_corrected S p P false
  have hw : Continuous w := continuous_const.matrix_mulVec hv
  have hq (c : Fin 2) : Continuous (q c) := continuous_const.matrix_mulVec hv
  have hg (c : Fin 2) : Integrable (g c) (haar2 k) :=
    integrable_compact_of_continuous _ (Complex.continuous_re.comp ((hq c).star.dotProduct hw))
  have hx : x.aStar S p = ∫ θ, g 0 θ ∂(haar2 k) := by
    unfold Coeff.aStar
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    exact congrArg Complex.re (star_restrict P S p θ x y hproj hcomm)
  have hy : aStar S p y = x.aStar S p + (∫ θ, g 1 θ ∂(haar2 k)) := by
    rw [hx, ← integral_add (hg 0) (hg 1)]
    unfold aStar
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    change (star (v θ) ⬝ᵥ w θ).re = (star (q 0 θ) ⬝ᵥ w θ).re + (star (q 1 θ) ⬝ᵥ w θ).re
    have h : q 0 θ + q 1 θ = v θ := by
      unfold q
      rw [← Matrix.add_mulVec, signedControl_add, Matrix.one_mulVec]
    rw [← Complex.add_re, ← add_dotProduct, ← star_add, h]
  have hmass : L2 (haar2 k) (q 1) ≤ Real.sqrt ε := by
    refine L2_le_of_forall_le _ (Real.sqrt_nonneg _) fun θ => ?_
    have hε : 0 ≤ ε := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hwrong θ)
    rw [Real.sq_sqrt hε]
    exact hwrong θ
  have hZ : Zᴴ * Z = 1 := by
    unfold Z
    rw [outRefOp_conjTranspose, (parityZ_isHermitian S).eq, outRefOp_mul,
      parityZ_mul_self, LCErrorTestsAux.outRefOp_one]
  have hnorm : L2 (haar2 k) w =
      L2 (haar2 k) (fun θ => y.MW *ᵥ corrected S p P false θ) := by
    refine L2_congr fun θ => ?_
    unfold w
    rw [← Matrix.mulVec_mulVec]
    exact LCResponseAAux.sum_normSq_mulVec_of_isometry hZ _
  rw [hy, add_sub_cancel_left, ← hnorm]
  exact (LowFull.abs_integral_inner_le (haar2 k) (hq 1) hw).trans
    (mul_le_mul_of_nonneg_right hmass (L2_nonneg _ _))

end
end Indefinite.LApp.Haar.Full
