import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Hermitian matrices in Hilbert–Schmidt coordinates (`UBHermCoord`)

Paper: Appendix G (`decoder.tex`), §G.2 "Preparing the middle ports": the middle ensemble has
"density proportional to `det(τ)^r` with respect to Hilbert–Schmidt volume on trace-one positive
matrices", and the integration by parts `(upper-ibp)` is justified there by "the density times
each function below ... vanishes at the boundary".

Plan: upper-bound outline §2.3 (W1 coordinates, W2 domain) and §5.2 module 11;
Tier C outline §5.5 (row `UBHermCoord`: Hermitian matrices `≅ ℝ^{d²}`, measure
preservation). The formal route (FLAG-2, FLAG-3) replaces the trace-one slice by the whole open
cone of positive definite matrices in the Euclidean space `HE d = ℝ^{d × d}`; the weight
`1_{X ≻ 0} det(X)^{4d} e^{-Tr X}` and the expectation are built in `UBWishart`, the integration by
parts in `UBWishartIBP`. This module provides the coordinates and the facts about the cone.

## Contents

* `HE d = EuclideanSpace ℝ (Fin d × Fin d)` (Lebesgue measure `volume`).
* `hermCoord d : HE d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ`, the real-linear isometry onto the
  Hermitian matrices for the Hilbert–Schmidt norm,
  `hermCoord d x i j = ((1 - i) x(i,j) + (1 + i) x(j,i)) / 2`
  (the plan's W1 uses the `√2`-convention on the upper triangle; any orthonormal coordinate
  system works, only the isometry property is used downstream).
  Its inverse on Hermitian matrices is `hermCoordInv d H (i,j) = Re H i j - Im H i j`.
* `Re Tr (ψ x ψ y) = ⟪x, y⟫` (`re_trace_hermCoord_mul`), entry and operator-norm bounds.
* `trR x`, `detR x`: the trace and the determinant of `ψ x`, both real; `detR` is smooth.
* `conjIso hU : HE d ≃ₗᵢ[ℝ] HE d`, unitary conjugation `X ↦ U X Uᴴ` in coordinates; it preserves
  `volume`, `trR`, `detR` and the cone.
* `posCone d = {x | (ψ x).PosDef}`: open, nonempty, boundary points have determinant `0`, and on
  it `0 < det ≤ Tr^d`, `‖x‖ ≤ Tr`, `|adj(ψ x)_{ab}| ≤ (d-1)! (1 + ‖x‖)^(d-1)`.

Consumers: `UBWishart` (weight, integrability, unitary invariance), and through it
`UBWishartIBP` (the linear field `x ↦ ψ⁻¹(Tr(ψ x) H - Tr(H) ψ x)`, `trRLin`, `contDiff_detR`,
`det_eq_zero_of_mem_frontier`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Indefinite
namespace UB

noncomputable section

/-- Hilbert–Schmidt coordinates of the Hermitian `d × d` matrices: `ℝ^{d × d}` with its Euclidean
structure and its Lebesgue measure `volume`. -/
abbrev HE (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

/-! ### The coordinate map `ψ = hermCoord d` and its inverse -/

/-- The Hermitian matrix with Hilbert–Schmidt coordinates `x`:
`hermCoord d x i j = ((1 - i) x(i,j) + (1 + i) x(j,i)) / 2`. On the diagonal this is `x(i,i)`;
for `i ≠ j` the real part is `(x(i,j) + x(j,i))/2` and the imaginary part `(x(j,i) - x(i,j))/2`. -/
def hermCoord (d : ℕ) : HE d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun x := Matrix.of fun i j =>
    ((1 - Complex.I) * (x (i, j) : ℂ) + (1 + Complex.I) * (x (j, i) : ℂ)) / 2
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' c x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
    ring

theorem hermCoord_apply (x : HE d) (i j : Fin d) :
    hermCoord d x i j =
      ((1 - Complex.I) * (x (i, j) : ℂ) + (1 + Complex.I) * (x (j, i) : ℂ)) / 2 :=
  rfl

/-- The coordinates of a matrix, `hermCoordInv d H (i,j) = Re H i j - Im H i j`. It is a left
inverse of `hermCoord d` (`hermCoordInv_hermCoord`) and a right inverse on Hermitian matrices
(`hermCoord_hermCoordInv`). -/
def hermCoordInv (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] HE d where
  toFun H := WithLp.toLp 2 fun p => (H p.1 p.2).re - (H p.1 p.2).im
  map_add' H K := by
    ext p
    simp only [PiLp.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_im]
    ring
  map_smul' c H := by
    ext p
    simp only [PiLp.smul_apply, Matrix.smul_apply, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem hermCoordInv_apply (H : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) :
    hermCoordInv d H p = (H p.1 p.2).re - (H p.1 p.2).im :=
  rfl

namespace UBHermCoordAux

/-- `ψ x i j` with its real and imaginary parts made explicit. -/
theorem hermCoord_apply_eq (x : HE d) (i j : Fin d) :
    hermCoord d x i j = (((x (i, j) + x (j, i)) / 2 : ℝ) : ℂ) +
      (((x (j, i) - x (i, j)) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [hermCoord_apply]
  push_cast
  ring

theorem re_hermCoord_apply (x : HE d) (i j : Fin d) :
    (hermCoord d x i j).re = (x (i, j) + x (j, i)) / 2 := by
  rw [hermCoord_apply_eq]
  simp

theorem im_hermCoord_apply (x : HE d) (i j : Fin d) :
    (hermCoord d x i j).im = (x (j, i) - x (i, j)) / 2 := by
  rw [hermCoord_apply_eq]
  simp

/-- A double sum whose summand symmetrizes to that of another double sum has the same value. -/
theorem sum_sum_eq_of_symm {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
    (G A : ι → ι → K) (h : ∀ i j, G i j + G j i = A i j + A j i) :
    ∑ i, ∑ j, G i j = ∑ i, ∑ j, A i j := by
  have hG : ∑ i, ∑ j, G j i = ∑ i, ∑ j, G i j := Finset.sum_comm
  have hA : ∑ i, ∑ j, A j i = ∑ i, ∑ j, A i j := Finset.sum_comm
  have h2 : ∑ i, ∑ j, (G i j + G j i) = ∑ i, ∑ j, (A i j + A j i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  simp only [Finset.sum_add_distrib, hG, hA] at h2
  linear_combination h2 / 2

theorem norm_sq_hermCoord_apply (x : HE d) (i j : Fin d) :
    ‖hermCoord d x i j‖ ^ 2 = (x (i, j) ^ 2 + x (j, i) ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_hermCoord_apply, im_hermCoord_apply]
  ring

/-- The Hilbert–Schmidt norm of `ψ x` is `‖x‖`. -/
theorem sum_norm_sq_hermCoord (x : HE d) :
    ∑ i, ∑ j, ‖hermCoord d x i j‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [norm_sq_hermCoord_apply]
  exact sum_sum_eq_of_symm _ _ fun i j => by ring

theorem sq_apply_le_norm_sq (x : HE d) (p : Fin d × Fin d) : x p ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun q => x q ^ 2) (fun q _ => sq_nonneg (x q))
    (Finset.mem_univ p)

/-- Cauchy–Schwarz, row by row: `‖A w‖₂² ≤ ‖A‖_HS² ‖w‖₂²`. -/
theorem sum_norm_sq_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    ∑ i, ‖(A *ᵥ w) i‖ ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(A *ᵥ w) i‖ ≤ ∑ j, ‖A i j‖ * ‖w j‖ := by
    calc ‖(A *ᵥ w) i‖ = ‖∑ j, A i j * w j‖ := rfl
      _ ≤ ∑ j, ‖A i j * w j‖ := norm_sum_le _ _
      _ = ∑ j, ‖A i j‖ * ‖w j‖ := by simp only [norm_mul]
  calc ‖(A *ᵥ w) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖w j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Hadamard-type bound: a determinant whose entries have modulus at most `B` has modulus at most
`n! Bⁿ`. -/
theorem norm_det_le_of_entry_le {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) {B : ℝ}
    (hB : ∀ i j, ‖N i j‖ ≤ B) : ‖N.det‖ ≤ (n.factorial : ℝ) * B ^ n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B ^ n) fun σ _ => ?_).trans ?_
  · rw [norm_mul, norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    calc ∏ i, ‖N (σ i) i‖ ≤ ∏ _i : Fin n, B :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hB _ _)
      _ = B ^ n := by simp
  · simp [Fintype.card_perm]

end UBHermCoordAux

open UBHermCoordAux

/-- W1: `ψ x` is Hermitian. -/
theorem hermCoord_isHermitian (x : HE d) : (hermCoord d x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  change (starRingEnd ℂ) (hermCoord d x j i) = hermCoord d x i j
  apply Complex.ext
  · rw [Complex.conj_re, re_hermCoord_apply, re_hermCoord_apply]
    ring
  · rw [Complex.conj_im, im_hermCoord_apply, im_hermCoord_apply]
    ring

/-- W1: `hermCoordInv` is a left inverse of `hermCoord`. -/
theorem hermCoordInv_hermCoord (x : HE d) : hermCoordInv d (hermCoord d x) = x := by
  ext p
  rcases p with ⟨i, j⟩
  simp only [hermCoordInv_apply, re_hermCoord_apply, im_hermCoord_apply]
  ring

theorem hermCoordInv_comp_hermCoord : (hermCoordInv d).comp (hermCoord d) = LinearMap.id :=
  LinearMap.ext hermCoordInv_hermCoord

/-- W1: on Hermitian matrices `hermCoordInv` is a right inverse of `hermCoord`. -/
theorem hermCoord_hermCoordInv {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    hermCoord d (hermCoordInv d H) = H := by
  have h1 : ∀ i j, (H j i).re = (H i j).re := fun i j => by
    have h := congrArg Complex.re (hH.apply i j)
    exact h
  have h2 : ∀ i j, (H j i).im = -(H i j).im := fun i j => by
    have h := congrArg Complex.im (hH.apply i j)
    change -(H j i).im = (H i j).im at h
    linarith
  ext i j
  apply Complex.ext
  · simp only [re_hermCoord_apply, hermCoordInv_apply]
    rw [h1 i j, h2 i j]
    ring
  · simp only [im_hermCoord_apply, hermCoordInv_apply]
    rw [h1 i j, h2 i j]
    ring

/-- W1: `ψ` is injective. -/
theorem hermCoord_injective : Function.Injective (hermCoord d) := fun x y h => by
  rw [← hermCoordInv_hermCoord x, h, hermCoordInv_hermCoord]

/-- The range of `ψ` is the set of Hermitian matrices. -/
theorem isHermitian_iff_exists_hermCoord {H : Matrix (Fin d) (Fin d) ℂ} :
    H.IsHermitian ↔ ∃ x : HE d, hermCoord d x = H :=
  ⟨fun hH => ⟨hermCoordInv d H, hermCoord_hermCoordInv hH⟩,
    fun ⟨x, hx⟩ => hx ▸ hermCoord_isHermitian x⟩

/-- W1: `Tr (ψ x ψ y) = ⟪x, y⟫`; in particular this trace is real. -/
theorem trace_hermCoord_mul (x y : HE d) :
    (hermCoord d x * hermCoord d y).trace = ((inner ℝ x y : ℝ) : ℂ) := by
  have hinner : inner ℝ x y = ∑ i, ∑ j, x (i, j) * y (i, j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hinner]
  push_cast
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine sum_sum_eq_of_symm _ _ fun i j => ?_
  simp only [hermCoord_apply]
  linear_combination ((x (i, j) : ℂ) * (y (j, i) : ℂ) + (x (j, i) : ℂ) * (y (i, j) : ℂ) -
    (x (i, j) : ℂ) * (y (i, j) : ℂ) - (x (j, i) : ℂ) * (y (j, i) : ℂ)) / 2 * Complex.I_sq

/-- W1 (spec name): `Re Tr (ψ x ψ y) = ⟪x, y⟫`, so `ψ` is an isometry for the Hilbert–Schmidt
norm. -/
theorem re_trace_hermCoord_mul (x y : HE d) :
    (hermCoord d x * hermCoord d y).trace.re = inner ℝ x y := by
  rw [trace_hermCoord_mul, Complex.ofReal_re]

/-- Every entry of `ψ x` has modulus at most `‖x‖`. -/
theorem norm_hermCoord_apply_le (x : HE d) (i j : Fin d) : ‖hermCoord d x i j‖ ≤ ‖x‖ := by
  have h1 := sq_apply_le_norm_sq x (i, j)
  have h2 := sq_apply_le_norm_sq x (j, i)
  have h : ‖hermCoord d x i j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_hermCoord_apply]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

section L2

open scoped Matrix.Norms.L2Operator

/-- W1 (spec name): `‖ψ x‖ ≤ ‖x‖` for the L2 operator norm (the operator norm is at most the
Hilbert–Schmidt norm, which is `‖x‖`). -/
theorem norm_hermCoord_le (x : HE d) : ‖hermCoord d x‖ ≤ ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq v,
    ← sum_norm_sq_hermCoord x]
  simp only [Matrix.ofLp_toEuclideanCLM]
  exact sum_norm_sq_mulVec_le _ _

end L2

theorem continuous_hermCoord : Continuous (hermCoord d) :=
  (hermCoord d).continuous_of_finiteDimensional

/-- Each entry of `ψ x` is a smooth (real-linear) function of `x`. -/
theorem contDiff_hermCoord_apply (i j : Fin d) :
    ContDiff ℝ ⊤ (fun x : HE d => hermCoord d x i j) := by
  have h := (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℂ i j ∘ₗ hermCoord d)).contDiff (𝕜 := ℝ) (n := ⊤)
  rw [LinearMap.coe_toContinuousLinearMap'] at h
  exact h

/-! ### Trace and determinant -/

/-- The trace of `ψ x`, a real number (`trace_hermCoord`). -/
def trR (x : HE d) : ℝ := (hermCoord d x).trace.re

/-- The determinant of `ψ x`, a real number (`det_hermCoord`). -/
def detR (x : HE d) : ℝ := (hermCoord d x).det.re

theorem trace_hermCoord (x : HE d) : (hermCoord d x).trace = (trR x : ℂ) := by
  have h : star (hermCoord d x).trace = (hermCoord d x).trace := by
    rw [← Matrix.trace_conjTranspose, (hermCoord_isHermitian x).eq]
  exact (Complex.conj_eq_iff_re.1 h).symm

theorem det_hermCoord (x : HE d) : (hermCoord d x).det = (detR x : ℂ) := by
  have h : star (hermCoord d x).det = (hermCoord d x).det := by
    rw [← Matrix.det_conjTranspose, (hermCoord_isHermitian x).eq]
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- The trace is the sum of the diagonal coordinates. -/
theorem trR_eq_sum (x : HE d) : trR x = ∑ i, x (i, i) := by
  simp only [trR, Matrix.trace, Matrix.diag_apply, hermCoord_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((1 - Complex.I) * (x (i, i) : ℂ) + (1 + Complex.I) * (x (i, i) : ℂ)) / 2 =
      (x (i, i) : ℂ) := by ring
  rw [h, Complex.ofReal_re]

/-- `trR` as a real linear form on `HE d`. -/
def trRLin (d : ℕ) : HE d →ₗ[ℝ] ℝ :=
  Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin d) ℝ ℂ ∘ₗ hermCoord d

theorem trRLin_apply (x : HE d) : trRLin d x = trR x :=
  rfl

theorem trR_hermCoordInv {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    trR (hermCoordInv d H) = H.trace.re := by
  rw [trR, hermCoord_hermCoordInv hH]

/-- `dim HE d = d²` (used for the trace of the identity in `UBWishartIBP`). -/
theorem finrank_HE (d : ℕ) : Module.finrank ℝ (HE d) = d * d := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]

/-- `|Tr ψ x| ≤ d ‖x‖` for every `x`. -/
theorem abs_trR_le (x : HE d) : |trR x| ≤ d * ‖x‖ := by
  rw [trR_eq_sum]
  calc |∑ i, x (i, i)| ≤ ∑ i, |x (i, i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (i, i)
    _ = d * ‖x‖ := by simp

theorem contDiff_trR : ContDiff ℝ ⊤ (trR (d := d)) := by
  have h := (LinearMap.toContinuousLinearMap (trRLin d)).contDiff (𝕜 := ℝ) (n := ⊤)
  rw [LinearMap.coe_toContinuousLinearMap'] at h
  exact h

/-- W2: `x ↦ det (ψ x)` is a polynomial in the coordinates, hence smooth (analytic). -/
theorem contDiff_detR : ContDiff ℝ ⊤ (detR (d := d)) := by
  have hdet : ContDiff ℝ ⊤ (fun x : HE d => (hermCoord d x).det) := by
    have h : (fun x : HE d => (hermCoord d x).det) = fun x => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, hermCoord d x (σ i) i :=
      funext fun x => Matrix.det_apply' _
    rw [h]
    exact ContDiff.sum fun σ _ =>
      contDiff_const.mul (contDiff_prod fun i _ => contDiff_hermCoord_apply (σ i) i)
  have h2 : (detR (d := d)) = fun x => Complex.reCLM ((hermCoord d x).det) :=
    funext fun x => (Complex.reCLM_apply _).symm
  rw [h2]
  exact Complex.reCLM.contDiff.comp hdet

theorem continuous_trR : Continuous (trR (d := d)) :=
  contDiff_trR.continuous

theorem continuous_detR : Continuous (detR (d := d)) :=
  contDiff_detR.continuous

/-- Adjugate entries of `ψ x` are cofactors, sums of `(d-1)!` products of `d - 1` entries of
modulus at most `‖x‖`. Holds for every `x` (also `d = 0, 1`). -/
theorem norm_adjugate_hermCoord_le (x : HE d) (a b : Fin d) :
    ‖(hermCoord d x).adjugate a b‖ ≤ ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Nat.add_sub_cancel]
    refine norm_det_le_of_entry_le _ fun i j => ?_
    exact (norm_hermCoord_apply_le x (b.succAbove i) (a.succAbove j)).trans
      (by linarith [norm_nonneg x])

/-! ### Unitary conjugation in coordinates -/

namespace UBHermCoordAux

/-- `x ↦ ψ⁻¹ (U ψ(x) Uᴴ)`, for any matrix `U`. -/
def conjLin (U : Matrix (Fin d) (Fin d) ℂ) : HE d →ₗ[ℝ] HE d where
  toFun x := hermCoordInv d (U * hermCoord d x * Uᴴ)
  map_add' x y := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem conjLin_apply (U : Matrix (Fin d) (Fin d) ℂ) (x : HE d) :
    conjLin U x = hermCoordInv d (U * hermCoord d x * Uᴴ) :=
  rfl

theorem hermCoord_conjLin (U : Matrix (Fin d) (Fin d) ℂ) (x : HE d) :
    hermCoord d (conjLin U x) = U * hermCoord d x * Uᴴ :=
  hermCoord_hermCoordInv (isHermitian_mul_mul_conjTranspose U (hermCoord_isHermitian x))

theorem conjLin_conjLin {W V : Matrix (Fin d) (Fin d) ℂ} (h : W * V = 1) (x : HE d) :
    conjLin W (conjLin V x) = x := by
  have h' : Vᴴ * Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one]
  rw [conjLin_apply W, hermCoord_conjLin V,
    show W * (V * hermCoord d x * Vᴴ) * Wᴴ = W * V * hermCoord d x * (Vᴴ * Wᴴ) by
      simp only [Matrix.mul_assoc],
    h, h', Matrix.one_mul, Matrix.mul_one, hermCoordInv_hermCoord]

theorem trace_conj_mul_conj {U A B : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ * (U * B * Uᴴ)).trace = (A * B).trace := by
  have h : U * A * Uᴴ * (U * B * Uᴴ) = U * (A * B * Uᴴ) := by
    calc U * A * Uᴴ * (U * B * Uᴴ) = U * (A * ((Uᴴ * U) * (B * Uᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = U * (A * B * Uᴴ) := by
          rw [hU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]
  rw [hU, Matrix.mul_one]

end UBHermCoordAux

open UBHermCoordAux in
/-- W1: unitary conjugation `X ↦ U X Uᴴ` in Hermitian coordinates, a linear isometry of `HE d`
(its inverse is conjugation by `Uᴴ`). -/
def conjIso {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    HE d ≃ₗᵢ[ℝ] HE d where
  toLinearEquiv := LinearEquiv.ofLinear (conjLin U) (conjLin Uᴴ)
    (by
      refine LinearMap.ext fun x => ?_
      show conjLin U (conjLin Uᴴ x) = x
      refine conjLin_conjLin ?_ x
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.1 hU)
    (by
      refine LinearMap.ext fun x => ?_
      show conjLin Uᴴ (conjLin U x) = x
      refine conjLin_conjLin ?_ x
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 hU)
  norm_map' := by
    intro x
    show ‖conjLin U x‖ = ‖x‖
    have hUU : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 hU
    have h1 : inner ℝ (conjLin U x) (conjLin U x) = inner ℝ x x := by
      rw [← re_trace_hermCoord_mul, ← re_trace_hermCoord_mul, hermCoord_conjLin,
        trace_conj_mul_conj hUU]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem conjIso_apply {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (x : HE d) : conjIso hU x = hermCoordInv d (U * hermCoord d x * Uᴴ) :=
  rfl

/-- W1 (spec name): `ψ (conjIso hU x) = U ψ(x) Uᴴ`. -/
theorem hermCoord_conjIso {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (x : HE d) :
    hermCoord d (conjIso hU x) = U * hermCoord d x * Uᴴ := by
  rw [conjIso_apply]
  exact hermCoord_hermCoordInv (isHermitian_mul_mul_conjTranspose U (hermCoord_isHermitian x))

/-- Measure preservation (plan X11): unitary conjugation preserves Lebesgue measure on `HE d`. -/
theorem measurePreserving_conjIso {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : MeasurePreserving (conjIso hU) :=
  (conjIso hU).measurePreserving

theorem trR_conjIso {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (x : HE d) : trR (conjIso hU x) = trR x := by
  simp only [trR, hermCoord_conjIso]
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU,
    Matrix.one_mul]

theorem detR_conjIso {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (x : HE d) : detR (conjIso hU x) = detR x := by
  simp only [detR, hermCoord_conjIso]
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hU, Matrix.det_one, mul_one]

/-! ### The positive cone -/

/-- W2: the open cone `Ω = {x | ψ x ≻ 0}`. -/
def posCone (d : ℕ) : Set (HE d) := {x | (hermCoord d x).PosDef}

theorem mem_posCone {x : HE d} : x ∈ posCone d ↔ (hermCoord d x).PosDef :=
  Iff.rfl

namespace UBHermCoordAux

/-- The quadratic form `(x, v) ↦ Re ⟨v, ψ(x) v⟩` is jointly continuous. -/
theorem continuous_qf :
    Continuous fun p : HE d × (Fin d → ℂ) => (star p.2 ⬝ᵥ (hermCoord d p.1 *ᵥ p.2)).re := by
  have hc : ∀ i j, Continuous fun p : HE d × (Fin d → ℂ) => hermCoord d p.1 i j :=
    fun i j => (contDiff_hermCoord_apply i j).continuous.comp continuous_fst
  have hv : ∀ j, Continuous fun p : HE d × (Fin d → ℂ) => p.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  exact continuous_finsetSum _ fun i _ =>
    (hv i).star.mul (continuous_finsetSum _ fun j _ => (hc i j).mul (hv j))

theorem continuous_qf_left (v : Fin d → ℂ) :
    Continuous fun x : HE d => (star v ⬝ᵥ (hermCoord d x *ᵥ v)).re :=
  continuous_qf.comp (continuous_id.prodMk continuous_const)

/-- `ψ x ≻ 0` iff the (real) quadratic form is positive on the unit sphere of the sup norm. -/
theorem posDef_iff_sphere (x : HE d) :
    (hermCoord d x).PosDef ↔ ∀ v ∈ Metric.sphere (0 : Fin d → ℂ) 1,
      0 < (star v ⬝ᵥ (hermCoord d x *ᵥ v)).re := by
  constructor
  · intro hx v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact hx.re_dotProduct_pos hv0
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hermCoord_isHermitian x) fun v hv => ?_
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin d → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := h _ hu
    simp only [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Complex.smul_re, smul_eq_mul] at h1
    have hi : 0 ≤ ‖v‖⁻¹ := (inv_pos.2 hn).le
    have hre : 0 < (star v ⬝ᵥ (hermCoord d x *ᵥ v)).re :=
      pos_of_mul_pos_right (pos_of_mul_pos_right h1 hi) hi
    rw [Complex.pos_iff]
    exact ⟨hre, ((hermCoord_isHermitian x).im_star_dotProduct_mulVec_self v).symm⟩

/-- `trR` is the sum of the eigenvalues. -/
theorem trR_eq_sum_eigenvalues {x : HE d} (hA : (hermCoord d x).IsHermitian) :
    trR x = ∑ i, hA.eigenvalues i := by
  have h : ((trR x : ℝ) : ℂ) = ((∑ i, hA.eigenvalues i : ℝ) : ℂ) := by
    rw [← trace_hermCoord, Complex.ofReal_sum]
    exact hA.trace_eq_sum_eigenvalues
  exact Complex.ofReal_injective h

/-- `detR` is the product of the eigenvalues. -/
theorem detR_eq_prod_eigenvalues {x : HE d} (hA : (hermCoord d x).IsHermitian) :
    detR x = ∏ i, hA.eigenvalues i := by
  have h : ((detR x : ℝ) : ℂ) = ((∏ i, hA.eigenvalues i : ℝ) : ℂ) := by
    rw [← det_hermCoord, Complex.ofReal_prod]
    exact hA.det_eq_prod_eigenvalues
  exact Complex.ofReal_injective h

/-- `Tr (A²) = Σ λᵢ²` for a Hermitian `A`. -/
theorem trace_mul_self_eq {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ((∑ i, hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  conv_lhs => rw [hA.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, sq]
  rfl

end UBHermCoordAux

/-- W2 (spec name): `Ω` is open. -/
theorem isOpen_posCone (d : ℕ) : IsOpen (posCone d) := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have h0 := (posDef_iff_sphere x₀).1 hx₀
  have hK : IsCompact (Metric.sphere (0 : Fin d → ℂ) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : Fin d → ℂ) 1,
      0 < (star v ⬝ᵥ (hermCoord d x *ᵥ v)).re :=
    hK.eventually_forall_of_forall_eventually fun v hv =>
      (continuous_qf.continuousAt (x := (x₀, v))).eventually (lt_mem_nhds (h0 v hv))
  filter_upwards [hev] with x hx
  exact (posDef_iff_sphere x).2 hx

theorem measurableSet_posCone (d : ℕ) : MeasurableSet (posCone d) :=
  (isOpen_posCone d).measurableSet

/-- `ψ⁻¹ 1 ∈ Ω`. -/
theorem hermCoordInv_one_mem_posCone (d : ℕ) : hermCoordInv d 1 ∈ posCone d := by
  rw [mem_posCone, hermCoord_hermCoordInv Matrix.isHermitian_one]
  exact Matrix.PosDef.one

/-- `Ω` is a nonempty open set, so it has positive Lebesgue measure. -/
theorem volume_posCone_pos (d : ℕ) : 0 < volume (posCone d) :=
  (isOpen_posCone d).measure_pos volume ⟨_, hermCoordInv_one_mem_posCone d⟩

theorem conjIso_mem_posCone_iff {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {x : HE d} :
    conjIso hU x ∈ posCone d ↔ x ∈ posCone d := by
  simp only [mem_posCone, hermCoord_conjIso]
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := ⟨U, hU⟩))

/-- W2 (spec name): at a point of `closure Ω \ Ω` the determinant vanishes (the closure lies in
the closed set of positive semidefinite matrices, and a PSD matrix with nonzero determinant is
positive definite). -/
theorem det_eq_zero_of_mem_frontier {x : HE d} (hx : x ∈ closure (posCone d) \ posCone d) :
    (hermCoord d x).det = 0 := by
  obtain ⟨hcl, hnot⟩ := hx
  have hS : IsClosed {y : HE d | ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ (hermCoord d y *ᵥ v)).re} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_qf_left v)
  have hsub : posCone d ⊆
      {y : HE d | ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ (hermCoord d y *ᵥ v)).re} :=
    fun y hy v => (mem_posCone.1 hy).posSemidef.re_dotProduct_nonneg v
  have hxS := closure_minimal hsub hS hcl
  have hpsd : (hermCoord d x).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermCoord_isHermitian x) fun v => ?_
    rw [Complex.nonneg_iff]
    exact ⟨hxS v, ((hermCoord_isHermitian x).im_star_dotProduct_mulVec_self v).symm⟩
  by_contra hdet
  exact hnot (hpsd.posDef_iff_det_ne_zero.2 hdet)

theorem detR_eq_zero_of_mem_frontier {x : HE d} (hx : x ∈ closure (posCone d) \ posCone d) :
    detR x = 0 := by
  rw [detR, det_eq_zero_of_mem_frontier hx, Complex.zero_re]

/-- On `Ω`: `0 < det ψ x` (product of the positive eigenvalues). -/
theorem detR_pos {x : HE d} (hx : x ∈ posCone d) : 0 < detR x := by
  have h := (mem_posCone.1 hx).det_pos
  rw [det_hermCoord] at h
  exact Complex.zero_lt_real.1 h

/-- On `Ω`: `det ψ x ≤ (Tr ψ x)^d` (each eigenvalue is at most the trace). -/
theorem detR_le_trR_pow {x : HE d} (hx : x ∈ posCone d) : detR x ≤ trR x ^ d := by
  have hA : (hermCoord d x).PosDef := hx
  have hH := hA.isHermitian
  have hpos : ∀ i, 0 ≤ hH.eigenvalues i := fun i => (hA.eigenvalues_pos i).le
  rw [detR_eq_prod_eigenvalues hH, trR_eq_sum_eigenvalues hH]
  calc ∏ i, hH.eigenvalues i ≤ ∏ _i : Fin d, ∑ j, hH.eigenvalues j :=
        Finset.prod_le_prod (fun i _ => hpos i)
          (fun i _ => Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
    _ = (∑ j, hH.eigenvalues j) ^ d := by simp

/-- On `Ω`: `‖x‖ ≤ Tr ψ x` (`‖x‖² = Σ λᵢ² ≤ (Σ λᵢ)²` for `λᵢ ≥ 0`). -/
theorem norm_le_trR {x : HE d} (hx : x ∈ posCone d) : ‖x‖ ≤ trR x := by
  have hA : (hermCoord d x).PosDef := hx
  have hH := hA.isHermitian
  have hpos : ∀ i, 0 ≤ hH.eigenvalues i := fun i => (hA.eigenvalues_pos i).le
  have hsq : ‖x‖ ^ 2 = ∑ i, hH.eigenvalues i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← re_trace_hermCoord_mul, trace_mul_self_eq hH,
      Complex.ofReal_re]
  have hle : ∑ i, hH.eigenvalues i ^ 2 ≤ (∑ i, hH.eigenvalues i) ^ 2 := by
    calc ∑ i, hH.eigenvalues i ^ 2 ≤ ∑ i, hH.eigenvalues i * ∑ j, hH.eigenvalues j :=
          Finset.sum_le_sum fun i _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)) (hpos i)
      _ = (∑ i, hH.eigenvalues i) ^ 2 := by rw [← Finset.sum_mul, sq]
  rw [trR_eq_sum_eigenvalues hH]
  refine (sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun i _ => hpos i)).1 ?_
  rw [hsq]
  exact hle

/-- W2 (spec name): the bounds on `Ω` used for integrability in `UBWishart`. -/
theorem posCone_bounds {x : HE d} (hx : x ∈ posCone d) :
    0 < detR x ∧ detR x ≤ trR x ^ d ∧ ‖x‖ ≤ trR x ∧
      ∀ a b : Fin d,
        ‖(hermCoord d x).adjugate a b‖ ≤ ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) :=
  ⟨detR_pos hx, detR_le_trR_pow hx, norm_le_trR hx, norm_adjugate_hermCoord_le x⟩

/-- For `d ≥ 1` the trace is positive on `Ω`. -/
theorem trR_pos [NeZero d] {x : HE d} (hx : x ∈ posCone d) : 0 < trR x := by
  have h := hx.trace_pos
  rw [trace_hermCoord] at h
  exact Complex.zero_lt_real.1 h

end

end UB
end Indefinite
