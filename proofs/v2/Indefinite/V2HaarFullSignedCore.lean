import Indefinite.V2HaarFullSignedMass
import Indefinite.V2HaarFullCenteredDefs
import Indefinite.V2HaarResponseData
import Indefinite.V2HaarFullClosed
import Indefinite.V2HaarLowFullScoreCore

/-!
# Comparing the two signed second-order scores

On the correct control, the corrections agree exactly. Moving the control
projection across the observable leaves only the inner product against the
wrong-control component of the full corrected state.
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

theorem signedControl_add (k : ℕ) : signedControl P k 0 + signedControl P k 1 = 1 := by
  have h1 : (Matrix.single 0 0 1 : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [signedControl, signedControl, ← LCErrorTestsAux.outRefOp_add,
    ← Matrix.add_kronecker, ← Matrix.add_kronecker, h1, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one, LCErrorTestsAux.outRefOp_one]

theorem signedControl_hermitian (k : ℕ) (c : Fin 2) :
    (signedControl P k c)ᴴ = signedControl P k c := by
  simp only [signedControl, outRefOp_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one]

theorem signedControl_parity (c : Fin 2) :
    Commute (signedControl P k c) (outRefOp P (Lab2 k) (Lab2 k) (parityZ S)) := by
  simp only [Commute, SemiconjBy, signedControl, parityZ, outRefOp_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem signedControl_corrected (p : ℝ) (θ : Theta2 k) :
    signedControl P k 1 *ᵥ Coeff.corrected S p P true θ =
      signedControl P k 1 *ᵥ corrected S p P true θ := by
  simp only [signedControl, Coeff.corrected, corrected, Matrix.mulVec_mulVec,
    outRefOp_conjTranspose, outRefOp_mul, wtCorr, wtCorrOut, wtAtCtrl, orderCtrl,
    if_true, corr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_single,
    star_one, ← Matrix.mul_kronecker_mul, mul_add, mul_sub, Matrix.single_mul_single_same,
    Matrix.one_mul, mul_one, sub_self, Matrix.zero_kronecker, add_zero]

private theorem signed_restrict {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q Z M R : CMatrix Ω} {u v : Ω → ℂ}
    (hq : Qᴴ = Q) (hz : Commute Q Z) (hm : Commute Q M)
    (hr : R = Q * M) (huv : Q *ᵥ u = Q *ᵥ v) :
    star u ⬝ᵥ ((Z * R) *ᵥ u) = star (Q *ᵥ v) ⬝ᵥ ((Z * M) *ᵥ v) := by
  have h := (hz.mul_right hm).eq
  have hp : (Z * R) *ᵥ u = Q *ᵥ ((Z * M) *ᵥ v) := by
    rw [hr, ← Matrix.mul_assoc, ← hz.eq, Matrix.mul_assoc, h, ← Matrix.mulVec_mulVec,
      huv, Matrix.mulVec_mulVec, ← h, Matrix.mulVec_mulVec]
  calc
    _ = star (Q *ᵥ u) ⬝ᵥ ((Z * M) *ᵥ v) := by
      rw [hp, Matrix.star_mulVec, hq, Matrix.dotProduct_mulVec]
    _ = _ := by rw [huv]

private theorem signed_parity_sq (v : OmegaOut2 P k → ℂ) :
    ∑ i, ‖(outRefOp P (Lab2 k) (Lab2 k) (parityZ S) *ᵥ v) i‖ ^ 2 =
      ∑ i, ‖v i‖ ^ 2 := by
  rw [TC.sum_norm_sq_mulVec_eq, outRefOp_conjTranspose, (parityZ_isHermitian S).eq,
    outRefOp_mul, parityZ_mul_self, LCErrorTestsAux.outRefOp_one]
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec] using
    (TC.sum_norm_sq_mulVec_eq (1 : CMatrix (OmegaOut2 P k)) v).symm

/-- For any pair of tests related by the returned-control projection, the
signed means differ by at most √ε times the full observable's RMS norm. -/
theorem abs_aSecond_sub_le [NeZero D] {p ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hP : (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).ErrOn P ε)
    (x y : Coeff k P)
    (hproj : x.Msecond = signedControl P k 1 * y.Msecond)
    (hcomm : Commute (signedControl P k 1) y.Msecond) :
    |x.aSecond S p - aSecond S p y| ≤
      Real.sqrt ε * L2 (haar2 k) (fun θ => y.Msecond *ᵥ corrected S p P true θ) := by
  let v := corrected S p P true
  let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  let w := fun θ => (Z * y.Msecond) *ᵥ v θ
  let q := fun (c : Fin 2) θ => signedControl P k c *ᵥ v θ
  let g := fun (c : Fin 2) θ => (star (q c θ) ⬝ᵥ w θ).re
  have hv : Continuous v := continuous_corrected S p P true
  have hw : Continuous w := continuous_const.matrix_mulVec hv
  have hq (c : Fin 2) : Continuous (q c) := continuous_const.matrix_mulVec hv
  have hg (c : Fin 2) : Integrable (g c) (haar2 k) :=
    integrable_compact_of_continuous _ (Complex.continuous_re.comp ((hq c).star.dotProduct hw))
  have hx : x.aSecond S p = ∫ θ, g 1 θ ∂(haar2 k) := by
    unfold Coeff.aSecond
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    exact congrArg Complex.re (signed_restrict (signedControl_hermitian P k 1)
      (signedControl_parity P S 1) hcomm hproj (signedControl_corrected P S p θ))
  have hy : aSecond S p y = (∫ θ, g 0 θ ∂(haar2 k)) + x.aSecond S p := by
    rw [hx, ← integral_add (hg 0) (hg 1)]
    unfold aSecond
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    change (star (v θ) ⬝ᵥ w θ).re = (star (q 0 θ) ⬝ᵥ w θ).re + (star (q 1 θ) ⬝ᵥ w θ).re
    have h : q 0 θ + q 1 θ = v θ := by
      unfold q
      rw [← Matrix.add_mulVec, signedControl_add, Matrix.one_mulVec]
    rw [← Complex.add_re, ← add_dotProduct, ← star_add, h]
  have hmass : L2 (haar2 k) (q 0) ≤ Real.sqrt ε := by
    refine L2_le_of_forall_le _ (Real.sqrt_nonneg _) fun θ => ?_
    have h := signed_wrong_mass_of_errOn P S hp hP θ
    have hε : 0 ≤ ε := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h
    rw [Real.sq_sqrt hε]
    exact h
  have hnorm : L2 (haar2 k) w =
      L2 (haar2 k) (fun θ => y.Msecond *ᵥ corrected S p P true θ) := by
    refine L2_congr fun θ => ?_
    unfold w
    rw [← Matrix.mulVec_mulVec]
    exact signed_parity_sq P S _
  rw [hy, abs_sub_comm, add_sub_cancel_right, ← hnorm]
  exact (LowFull.abs_integral_inner_le (haar2 k) (hq 0) hw).trans
    (mul_le_mul_of_nonneg_right hmass (L2_nonneg _ _))

end
end Indefinite.LApp.Haar.Full
