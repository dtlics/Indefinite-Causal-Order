import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tier C shared layer, part A: the L2 operator norm of complex matrices (`TCOpNormA`)

First half of the shared module `TCOpNorm` (master plan Tier C outline, Part 5.1, row
`TCOpNorm`: "L2 operator-norm scope; Kronecker, block and Schur-test norms; `norm_le_of_gram`").
The detailed specification is upper-bound outline, Part 5.2, module 1 (`UBOpNorm`) and the
generic tools G1.1–G1.5 of Part 2.0. Consumers import `Indefinite.TCOpNorm`, which imports this
file; the second half (Kronecker, blocks, Schur tests, commutators) lives there.

The paper uses these facts without comment: in the proof of Theorem 5 (`ports.tex`, the
estimate of `‖M − V‖` after `eq:finite`), in Lemma 11 (`decoder.tex`, `lem:upper-crossing`,
`‖QT‖² = 1 − γ²` and `‖WQ‖ ≤ √a_A`) and in Appendix G (`app:crossing-final`).

## The scope (binding for all consumers)

* `‖K‖` for `K : Matrix m n ℂ` (rectangular allowed) is Mathlib's L2 operator norm. Every
  consumer writes `open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder` (and
  `Kronecker` for `⊗ₖ`).
* This file registers `l2CStarAlgebra` as a *scoped instance of `Matrix.Norms.L2Operator`*. So
  opening that scope also makes `Matrix n n ℂ` a `CStarAlgebra`, and Mathlib's C⋆-algebra API
  (`CStarRing.norm_star_mul_self`, `IsSelfAdjoint.le_algebraMap_norm_self`,
  `CStarAlgebra.norm_le_iff_le_algebraMap`, the isometric functional calculus `norm_cfc_le`, …)
  applies to square complex matrices. The instance is built from the scoped L2 instances, so
  there is no diamond. Never declare a global norm or C⋆-algebra instance on matrices.
* The Euclidean norm of a plain vector `v : n → ℂ` is `‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖`
  or, squared, `∑ i, ‖v i‖ ^ 2`. Never write `‖v‖` for `v : n → ℂ`: that is the sup norm.
* Loewner bounds use complex scalars, `A ≤ (c : ℂ) • 1` with `c : ℝ`. The C⋆-algebra API states
  them with `algebraMap ℝ _ c`; convert with `Algebra.algebraMap_eq_smul_one` and
  `RCLike.real_smul_eq_coe_smul`.

## Contents

* `l2CStarAlgebra` (the scoped instance), `norm_one_le`, `norm_smul_one_le`, `norm_smul_one_eq`;
* vectors: `norm_mulVec_le`, `sum_norm_sq_mulVec_le`, `norm_le_of_mulVec_le`,
  `norm_le_of_sum_norm_sq_le`, `sum_norm_sq_mulVec_eq`, `re_dotProduct_mulVec_le_of_le`;
* Gram operators (G1.3): `conjTranspose_mul_self_le`, `mul_conjTranspose_le`, `norm_le_of_gram`;
* Hermitian matrices (G1.4): `isHermitian_norm_le_iff`, `isHermitian_abs_eigenvalues_le_norm`,
  `norm_le_of_le_le`, `isHermitian_le_norm_smul_one`, `isHermitian_neg_norm_smul_one_le`,
  `norm_le_norm_of_nonneg_of_le`;
* isometries and projections (G1.1, G1.5): `norm_le_one_of_isometry`, `norm_isometry_mul`,
  `norm_mul_conjTranspose_isometry`, `norm_mul_proj`, `norm_isometry_conj`,
  `norm_le_one_of_isProj`.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace Indefinite.TC

/-! ### The scope -/

open scoped Matrix.Norms.L2Operator in
/-- Square complex matrices with the L2 operator norm form a C⋆-algebra. It is registered as a
scoped instance of `Matrix.Norms.L2Operator` (below), so it is active exactly when the L2
operator norm is. Its norm, ring and algebra structures are the scoped L2 instances. -/
@[instance_reducible]
noncomputable def l2CStarAlgebra {n : Type*} [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) := ⟨⟩

scoped[Matrix.Norms.L2Operator] attribute [instance] Indefinite.TC.l2CStarAlgebra

open scoped Matrix.Norms.L2Operator

noncomputable section

variable {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- `‖1‖ ≤ 1`. (Equality holds for nonempty `n`; the inequality needs no hypothesis.) -/
theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ n))

/-- `‖c · 1‖ ≤ ‖c‖`. -/
theorem norm_smul_one_le (c : ℂ) : ‖c • (1 : Matrix n n ℂ)‖ ≤ ‖c‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg c) norm_one_le

/-- `‖c · 1‖ = ‖c‖` for nonempty `n` (for instance `‖(1 - γ²) · 1‖ = 1 - γ²` in Lemma 11). -/
theorem norm_smul_one_eq [Nonempty n] (c : ℂ) : ‖c • (1 : Matrix n n ℂ)‖ = ‖c‖ := by
  rw [norm_smul, norm_one, mul_one]

/-! ### Vectors -/

/-- The operator norm bounds the Euclidean norm of the image of a vector. -/
theorem norm_mulVec_le (K : Matrix m n ℂ) (v : n → ℂ) :
    ‖(WithLp.toLp 2 (K *ᵥ v) : EuclideanSpace ℂ m)‖ ≤
      ‖K‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap K).le_opNorm (WithLp.toLp 2 v)

/-- The squared Euclidean norm of `WithLp.toLp 2 v` as a sum. -/
private lemma norm_toLp_sq (v : n → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

/-- `norm_mulVec_le` with squared Euclidean norms written as sums. -/
theorem sum_norm_sq_mulVec_le (K : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖(K *ᵥ v) i‖ ^ 2 ≤ ‖K‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  rw [← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le K v) 2

/-- An operator-norm bound from a bound on all vectors. -/
theorem norm_le_of_mulVec_le {K : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : n → ℂ, ‖(WithLp.toLp 2 (K *ᵥ v) : EuclideanSpace ℂ m)‖ ≤
      c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖) :
    ‖K‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun x => h (WithLp.ofLp x)

/-- `norm_le_of_mulVec_le` with squared Euclidean norms written as sums. -/
theorem norm_le_of_sum_norm_sq_le {K : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : n → ℂ, ∑ i, ‖(K *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ‖K‖ ≤ c := by
  refine norm_le_of_mulVec_le hc fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow, norm_toLp_sq,
    norm_toLp_sq]
  exact h v

/-- `Re ⟨w, w⟩ = ∑ |wᵢ|²`. -/
private lemma re_star_dotProduct_self (w : n → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `‖K v‖² = ⟨v, Kᴴ K v⟩`. -/
theorem sum_norm_sq_mulVec_eq (K : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖(K *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Kᴴ * K) *ᵥ v)).re := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    re_star_dotProduct_self]

/-- A Loewner upper bound `A ≤ c · 1` bounds the quadratic form of `A`. -/
theorem re_dotProduct_mulVec_le_of_le {A : Matrix n n ℂ} {c : ℝ}
    (h : A ≤ (c : ℂ) • (1 : Matrix n n ℂ)) (v : n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ c * ∑ i, ‖v i‖ ^ 2 := by
  have h0 := (Matrix.le_iff.mp h).re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, RCLike.re_to_complex, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
    re_star_dotProduct_self] at h0
  linarith

/-! ### Gram operators (G1.3) -/

/-- `algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) · 1`. -/
private lemma algebraMap_real_eq (r : ℝ) :
    algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) • (1 : Matrix n n ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) r (1 : Matrix n n ℂ)

/-- A Hermitian matrix lies below its norm times the identity (from the C⋆-algebra API). -/
private lemma le_norm_smul_one_aux {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A ≤ ((‖A‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [← algebraMap_real_eq]
  exact IsSelfAdjoint.le_algebraMap_norm_self (A := Matrix n n ℂ) hA.isSelfAdjoint

/-- **G1.3.** `Kᴴ K ≤ ‖K‖² · 1` in the Loewner order. -/
theorem conjTranspose_mul_self_le (K : Matrix m n ℂ) :
    Kᴴ * K ≤ ((‖K‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h := le_norm_smul_one_aux (Matrix.isHermitian_conjTranspose_mul_self K)
  rwa [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at h

/-- `K Kᴴ ≤ ‖K‖² · 1` in the Loewner order. -/
theorem mul_conjTranspose_le (K : Matrix m n ℂ) :
    K * Kᴴ ≤ ((‖K‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
  have h := conjTranspose_mul_self_le Kᴴ
  rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h

/-- **Norm from a Gram bound.** If `Kᴴ K ≤ c² · 1` with `c ≥ 0`, then `‖K‖ ≤ c`. This is the
converse of `conjTranspose_mul_self_le`; with the stack of a Kraus family it turns a defect
bound `∑ⱼ Kⱼᴴ Kⱼ ≤ δ² · 1` into a norm bound. -/
theorem norm_le_of_gram {K : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : Kᴴ * K ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) : ‖K‖ ≤ c := by
  refine norm_le_of_sum_norm_sq_le hc fun v => ?_
  rw [sum_norm_sq_mulVec_eq]
  exact re_dotProduct_mulVec_le_of_le h v

/-! ### Hermitian matrices (G1.4) -/

/-- The norm of a Hermitian matrix is the largest absolute value of its eigenvalues. -/
theorem isHermitian_norm_le_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, |hA.eigenvalues i| ≤ c := by
  have hnorm : ‖A‖ = ‖(RCLike.ofReal ∘ hA.eigenvalues : n → ℂ)‖ := by
    calc ‖A‖ = ‖Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))‖ := by
          conv_lhs => rw [hA.spectral_theorem]
      _ = ‖(hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)‖ := by
          rw [Unitary.conjStarAlgAut_apply]
          rfl
      _ = ‖(hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)‖ :=
          CStarRing.norm_mul_coe_unitary _ _
      _ = ‖Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)‖ :=
          CStarRing.norm_coe_unitary_mul _ _
      _ = ‖(RCLike.ofReal ∘ hA.eigenvalues : n → ℂ)‖ := Matrix.l2_opNorm_diagonal _
  rw [hnorm, pi_norm_le_iff_of_nonneg hc]
  simp only [Function.comp_apply, RCLike.norm_ofReal]

/-- Every eigenvalue of a Hermitian matrix is bounded in absolute value by its norm. -/
theorem isHermitian_abs_eigenvalues_le_norm {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ ‖A‖ :=
  (isHermitian_norm_le_iff hA (norm_nonneg A)).1 le_rfl i

/-- **G1.4.** A Hermitian matrix with `-c · 1 ≤ A ≤ c · 1` has norm at most `c`. (The hypothesis
`0 ≤ c` is needed when `n` is empty.) -/
theorem norm_le_of_le_le {A : Matrix n n ℂ} {c : ℝ} (hA : A.IsHermitian) (hc : 0 ≤ c)
    (h₁ : -((c : ℂ) • (1 : Matrix n n ℂ)) ≤ A) (h₂ : A ≤ (c : ℂ) • (1 : Matrix n n ℂ)) :
    ‖A‖ ≤ c := by
  rw [isHermitian_norm_le_iff hA hc]
  intro i
  have hu := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)
  rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow] at hu
  have hev := hA.eigenvalues_eq i
  have hup := re_dotProduct_mulVec_le_of_le h₂ (WithLp.ofLp (hA.eigenvectorBasis i))
  have hlow := re_dotProduct_mulVec_le_of_le (neg_le.mp h₁) (WithLp.ofLp (hA.eigenvectorBasis i))
  rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, ← hu, mul_one] at hlow
  rw [← hu, mul_one] at hup
  rw [RCLike.re_to_complex] at hev
  rw [abs_le, hev]
  exact ⟨by linarith, hup⟩

/-- A Hermitian matrix lies below its norm times the identity. -/
theorem isHermitian_le_norm_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A ≤ ((‖A‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) :=
  le_norm_smul_one_aux hA

/-- A Hermitian matrix lies above minus its norm times the identity. -/
theorem isHermitian_neg_norm_smul_one_le {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    -(((‖A‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) ≤ A := by
  have h := le_norm_smul_one_aux hA.neg
  rw [norm_neg] at h
  exact neg_le.mp h

/-- **G1.4, consequence.** The norm is monotone on positive semidefinite matrices. -/
theorem norm_le_norm_of_nonneg_of_le {A B : Matrix n n ℂ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le hA hAB

/-! ### Isometries and projections (G1.1, G1.5) -/

omit [DecidableEq m] in
/-- **G1.1.** An isometry has norm at most one. -/
theorem norm_le_one_of_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self V, hV]
    exact norm_one_le
  nlinarith [norm_nonneg V]

/-- **G1.1.** Left multiplication by an isometry preserves the norm. -/
theorem norm_isometry_mul {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (K : Matrix n l ℂ) :
    ‖V * K‖ = ‖K‖ := by
  apply le_antisymm
  · calc ‖V * K‖ ≤ ‖V‖ * ‖K‖ := Matrix.l2_opNorm_mul V K
      _ ≤ 1 * ‖K‖ := mul_le_mul_of_nonneg_right (norm_le_one_of_isometry hV) (norm_nonneg K)
      _ = ‖K‖ := one_mul _
  · calc ‖K‖ = ‖Vᴴ * (V * K)‖ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
      _ ≤ ‖Vᴴ‖ * ‖V * K‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖V‖ * ‖V * K‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 * ‖V * K‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_isometry hV) (norm_nonneg _)
      _ = ‖V * K‖ := one_mul _

/-- **G1.1.** Right multiplication by the adjoint of an isometry preserves the norm. -/
theorem norm_mul_conjTranspose_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1)
    (K : Matrix l n ℂ) : ‖K * Vᴴ‖ = ‖K‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (K * Vᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, norm_isometry_mul hV, Matrix.l2_opNorm_conjTranspose]

/-- **G1.5.** `‖K J Jᴴ‖ = ‖K J‖` for an isometry `J`. -/
theorem norm_mul_proj {J : Matrix m n ℂ} (hJ : Jᴴ * J = 1) (K : Matrix l m ℂ) :
    ‖K * J * Jᴴ‖ = ‖K * J‖ :=
  norm_mul_conjTranspose_isometry hJ (K * J)

/-- Conjugation by an isometry preserves the norm (in particular unitary invariance; for
`U ∈ Matrix.unitaryGroup n ℂ` use `star U * U = 1`). -/
theorem norm_isometry_conj {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) :
    ‖V * A * Vᴴ‖ = ‖A‖ := by
  rw [norm_mul_conjTranspose_isometry hV, norm_isometry_mul hV]

/-- An orthogonal projection (Hermitian idempotent) has norm at most one. -/
theorem norm_le_one_of_isProj {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖P‖ ≤ 1 := by
  have h : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self P, hP.eq, hPP]
  nlinarith [norm_nonneg P]

end

end Indefinite.TC
