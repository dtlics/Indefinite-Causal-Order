import Indefinite.TCOpNormA
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-!
# Tier C shared layer: operator norms of complex matrices (`TCOpNorm`)

Master plan Tier C outline, Part 5.1, row `TCOpNorm` ("L2 operator-norm scope;
Kronecker, block and Schur-test norms; `norm_le_of_gram`"). Detailed specification:
upper-bound outline, Part 5.2, module 1 (`UBOpNorm`) and the generic tools G1 of Part 2.0;
the block and stack bounds serve lower-bound appendix outline ([H17](1) `stack_gram_le`,
`block_schur_test`, and the partial-transpose bound `norm_ptAt_le`).

This module imports `Indefinite.TCOpNormA` (the scope, vectors, Gram operators, Hermitian
matrices, isometries; read its header for the conventions) and adds:

* **blocks and reindexing**: `norm_submatrix_le`, `norm_reindex`;
* **Kronecker products** (G1.2): `norm_kronecker_one_le`, `norm_one_kronecker_le`,
  `kronecker_one_le_kronecker_one`, `norm_kronecker_le`;
* **Schur tests**: `norm_le_block_schur`, `norm_le_schur`, `norm_le_card_mul_of_blocks_le`,
  and the stack bound `norm_sq_le_of_gram_blocks`;
* **commutators** (G1.6, G1.7): `lie_mul_eq`, `lie_conjTranspose`, `lie_eq_of_mul_eq_one`,
  `norm_lie_mul_le`, `norm_lie_conjTranspose`, `norm_lie_le_of_mul_eq_one`,
  `norm_lie_le_of_sq_eq`.

Paper passages: Appendix G (`decoder.tex`, `app:crossing-final`: the commutator `[P, K]` "passes
to adjoints, products … and bounded inverses, since `[P,K⁻¹] = −K⁻¹[P,K]K⁻¹`", and
`(2 − 2‖Y‖)‖[P,Y]‖ ≤ ‖[P,X]‖` for `X = 2Y + Y²`); Section 4 (`ports.tex`, the four-block
estimate of `W L [S,K] T` after `eq:finite`); Appendix E (`sampling.tex`, "this stack has
squared norm at most `1 + K/N` since the off-diagonal Gram blocks have norm `1/N`"); Appendix C
(`locations.tex`, "bound the `n`-by-`n` block matrix by its largest block norm times `n`").

Conventions: block matrices are indexed with the block index first, `Matrix (ι × m) (κ × n) ℂ`,
and the `(i, j)` block is `M.submatrix (Prod.mk i) (Prod.mk j)`; for the other order reindex with
`Equiv.prodComm` and `norm_reindex`. Commutators are Mathlib's ring bracket
`⁅A, B⁆ = A * B - B * A` (`Ring.lie_def`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.TC

noncomputable section

variable {l m n m' n' w ι κ : Type*}
  [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n'] [Fintype w] [DecidableEq w]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Blocks and reindexing -/

/-- **Blocks.** A submatrix along injective row and column maps (for instance the block
`M.submatrix (Prod.mk i) (Prod.mk j)`) has norm at most that of the whole matrix. -/
theorem norm_submatrix_le (K : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) : ‖K.submatrix f g‖ ≤ ‖K‖ := by
  have hKPQ : K.submatrix f g =
      (1 : Matrix m m ℂ).submatrix f id * K * (1 : Matrix n n ℂ).submatrix id g := by
    have h1 := Matrix.submatrix_mul (1 : Matrix m m ℂ) K f id id Function.bijective_id
    have h2 := Matrix.submatrix_mul ((1 : Matrix m m ℂ) * K) (1 : Matrix n n ℂ) f id g
      Function.bijective_id
    rw [Matrix.one_mul, Matrix.submatrix_id_id] at h1
    rw [Matrix.mul_one, Matrix.one_mul] at h2
    rw [h2, h1]
  have hQ : ((1 : Matrix n n ℂ).submatrix id g)ᴴ * (1 : Matrix n n ℂ).submatrix id g = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) g id g Function.bijective_id,
      Matrix.one_mul, Matrix.submatrix_one g hg]
  have hP : ((1 : Matrix m m ℂ).submatrix id f)ᴴ * (1 : Matrix m m ℂ).submatrix id f = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul (1 : Matrix m m ℂ) (1 : Matrix m m ℂ) f id f Function.bijective_id,
      Matrix.one_mul, Matrix.submatrix_one f hf]
  have hPn : ‖(1 : Matrix m m ℂ).submatrix f id‖ ≤ 1 := by
    have e : (1 : Matrix m m ℂ).submatrix f id = ((1 : Matrix m m ℂ).submatrix id f)ᴴ := by
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    rw [e, Matrix.l2_opNorm_conjTranspose]
    exact norm_le_one_of_isometry hP
  rw [hKPQ]
  calc ‖(1 : Matrix m m ℂ).submatrix f id * K * (1 : Matrix n n ℂ).submatrix id g‖
      ≤ ‖(1 : Matrix m m ℂ).submatrix f id * K‖ * ‖(1 : Matrix n n ℂ).submatrix id g‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(1 : Matrix m m ℂ).submatrix f id‖ * ‖K‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) (norm_le_one_of_isometry hQ) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖K‖) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPn (norm_nonneg _)) zero_le_one
    _ = ‖K‖ := by ring

/-- **Reindexing** preserves the norm (G1.2: "`Matrix.reindex` invariance"). -/
theorem norm_reindex (e : m ≃ m') (f : n ≃ n') (K : Matrix m n ℂ) :
    ‖Matrix.reindex e f K‖ = ‖K‖ := by
  apply le_antisymm
  · rw [Matrix.reindex_apply]
    exact norm_submatrix_le K e.symm.injective f.symm.injective
  · calc ‖K‖ = ‖(Matrix.reindex e f K).submatrix e f‖ := by
          congr 1
          ext i j
          simp
      _ ≤ ‖Matrix.reindex e f K‖ := norm_submatrix_le _ e.injective f.injective

/-! ### Auxiliary lemmas -/

namespace TCOpNormAux

/-- Tensoring with the identity on a second register is Loewner monotone. -/
theorem kronecker_one_le_kronecker_one_aux {A B : Matrix n n ℂ} (h : A ≤ B) :
    A ⊗ₖ (1 : Matrix w w ℂ) ≤ B ⊗ₖ (1 : Matrix w w ℂ) := by
  rw [Matrix.le_iff] at h ⊢
  have e : B ⊗ₖ (1 : Matrix w w ℂ) - A ⊗ₖ (1 : Matrix w w ℂ) =
      (B - A) ⊗ₖ (1 : Matrix w w ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [sub_mul]
  rw [e]
  exact h.kronecker Matrix.PosSemidef.one

/-- Tensoring with the identity on a first register is Loewner monotone. -/
theorem one_kronecker_le_one_kronecker_aux {A B : Matrix n n ℂ} (h : A ≤ B) :
    (1 : Matrix w w ℂ) ⊗ₖ A ≤ (1 : Matrix w w ℂ) ⊗ₖ B := by
  rw [Matrix.le_iff] at h ⊢
  have e : (1 : Matrix w w ℂ) ⊗ₖ B - (1 : Matrix w w ℂ) ⊗ₖ A =
      (1 : Matrix w w ℂ) ⊗ₖ (B - A) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [mul_sub]
  rw [e]
  exact Matrix.PosSemidef.one.kronecker h

/-- The scalar Schur test: if `xᵢ ≤ ∑ⱼ bᵢⱼ tⱼ` with nonnegative weights whose row sums are at
most `R ≥ 0` and whose column sums are at most `C`, then `∑ᵢ xᵢ² ≤ R C ∑ⱼ tⱼ²`. -/
theorem schur_aux (b : ι → κ → ℝ) (x : ι → ℝ) (t : κ → ℝ) {R C : ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ ∑ j, b i j * t j)
    (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, b i j ≤ R) (hC : ∀ j, ∑ i, b i j ≤ C) :
    ∑ i, x i ^ 2 ≤ R * C * ∑ j, t j ^ 2 := by
  have hCS : ∀ i, (∑ j, b i j * t j) ^ 2 ≤ (∑ j, b i j) * ∑ j, b i j * t j ^ 2 := by
    intro i
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro j _
      exact hb i j
    · intro j _
      exact mul_nonneg (hb i j) (sq_nonneg _)
    · intro j _
      exact le_of_eq (by ring)
  calc ∑ i, x i ^ 2 ≤ ∑ i, (∑ j, b i j * t j) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hx0 i) (hx i) 2
    _ ≤ ∑ i, R * ∑ j, b i j * t j ^ 2 :=
        Finset.sum_le_sum fun i _ => (hCS i).trans (mul_le_mul_of_nonneg_right (hR i)
          (Finset.sum_nonneg fun j _ => mul_nonneg (hb i j) (sq_nonneg _)))
    _ = R * ∑ j, (∑ i, b i j) * t j ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ R * ∑ j, C * t j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)) hR0
    _ = R * C * ∑ j, t j ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- A block row of a block matrix acting on a vector. -/
theorem mulVec_prod_apply (M : Matrix (ι × m) (κ × n) ℂ) (v : κ × n → ℂ) (i : ι) (a : m) :
    (M *ᵥ v) (i, a) = ∑ j, (M.submatrix (Prod.mk i) (Prod.mk j) *ᵥ fun b => v (j, b)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.submatrix_apply]

/-- The squared Euclidean norm of `WithLp.toLp 2 v` as a sum. -/
theorem norm_toLp_sq_aux (v : n → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

/-- A matrix with an empty block row index is zero. -/
theorem eq_zero_of_isEmpty_left [IsEmpty ι] (M : Matrix (ι × m) n ℂ) : M = 0 := by
  ext ⟨i, _⟩ _
  exact (IsEmpty.false i).elim

/-- A matrix with an empty block column index is zero. -/
theorem eq_zero_of_isEmpty_right [IsEmpty κ] (M : Matrix m (κ × n) ℂ) : M = 0 := by
  ext _ ⟨j, _⟩
  exact (IsEmpty.false j).elim

end TCOpNormAux

/-! ### Kronecker products (G1.2) -/

/-- **G1.2.** An operator acting as the identity on another register: `‖K ⊗ 1‖ ≤ ‖K‖`
(equality when `w` is nonempty). -/
theorem norm_kronecker_one_le (K : Matrix m n ℂ) : ‖K ⊗ₖ (1 : Matrix w w ℂ)‖ ≤ ‖K‖ := by
  refine norm_le_of_gram (norm_nonneg K) ?_
  have h1 : (K ⊗ₖ (1 : Matrix w w ℂ))ᴴ * (K ⊗ₖ (1 : Matrix w w ℂ)) =
      (Kᴴ * K) ⊗ₖ (1 : Matrix w w ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have h2 : ((‖K‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (n × w) (n × w) ℂ) =
      (((‖K‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) ⊗ₖ (1 : Matrix w w ℂ) := by
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  rw [h1, h2]
  exact TCOpNormAux.kronecker_one_le_kronecker_one_aux (conjTranspose_mul_self_le K)

/-- **G1.2.** The identity on a first register: `‖1 ⊗ K‖ ≤ ‖K‖`. -/
theorem norm_one_kronecker_le (K : Matrix m n ℂ) : ‖(1 : Matrix w w ℂ) ⊗ₖ K‖ ≤ ‖K‖ := by
  refine norm_le_of_gram (norm_nonneg K) ?_
  have h1 : ((1 : Matrix w w ℂ) ⊗ₖ K)ᴴ * ((1 : Matrix w w ℂ) ⊗ₖ K) =
      (1 : Matrix w w ℂ) ⊗ₖ (Kᴴ * K) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have h2 : ((‖K‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (w × n) (w × n) ℂ) =
      (1 : Matrix w w ℂ) ⊗ₖ (((‖K‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
  rw [h1, h2]
  exact TCOpNormAux.one_kronecker_le_one_kronecker_aux (conjTranspose_mul_self_le K)

/-- Tensoring with the identity on a second register is monotone in the Loewner order (with
`((c : ℂ) • 1) ⊗ₖ 1 = (c : ℂ) • 1` this carries a Gram bound `∑ⱼ Kⱼᴴ Kⱼ ≤ δ² · 1` to the
operators `Kⱼ ⊗ 1`). -/
theorem kronecker_one_le_kronecker_one {A B : Matrix n n ℂ} (h : A ≤ B) :
    A ⊗ₖ (1 : Matrix w w ℂ) ≤ B ⊗ₖ (1 : Matrix w w ℂ) :=
  TCOpNormAux.kronecker_one_le_kronecker_one_aux h

/-- The norm of a Kronecker product is at most the product of the norms. -/
theorem norm_kronecker_le (A : Matrix m n ℂ) (B : Matrix m' n' ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix m' m' ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (norm_kronecker_one_le A)
    (norm_one_kronecker_le B) (norm_nonneg _) (norm_nonneg _))

/-! ### Schur tests -/

/-- **Block Schur test.** For a matrix with block rows indexed by `ι` and block columns by `κ`,
if the block norms have row sums at most `R` and column sums at most `C`, then
`‖M‖ ≤ √(R C)`. -/
theorem norm_le_block_schur (M : Matrix (ι × m) (κ × n) ℂ) {R C : ℝ}
    (hR : ∀ i, ∑ j, ‖M.submatrix (Prod.mk i) (Prod.mk j)‖ ≤ R)
    (hC : ∀ j, ∑ i, ‖M.submatrix (Prod.mk i) (Prod.mk j)‖ ≤ C) :
    ‖M‖ ≤ Real.sqrt (R * C) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [TCOpNormAux.eq_zero_of_isEmpty_left M, norm_zero]
    exact Real.sqrt_nonneg _
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · rw [TCOpNormAux.eq_zero_of_isEmpty_right M, norm_zero]
    exact Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun j _ => norm_nonneg _).trans (hR i₀)
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans (hC j₀)
  refine norm_le_of_sum_norm_sq_le (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (mul_nonneg hR0 hC0)]
  have hx : ∀ i, ‖(WithLp.toLp 2 (fun a => (M *ᵥ v) (i, a)) : EuclideanSpace ℂ m)‖ ≤
      ∑ j, ‖M.submatrix (Prod.mk i) (Prod.mk j)‖ *
        ‖(WithLp.toLp 2 (fun b => v (j, b)) : EuclideanSpace ℂ n)‖ := by
    intro i
    have e : (WithLp.toLp 2 (fun a => (M *ᵥ v) (i, a)) : EuclideanSpace ℂ m) =
        ∑ j, (WithLp.toLp 2 (M.submatrix (Prod.mk i) (Prod.mk j) *ᵥ fun b => v (j, b)) :
          EuclideanSpace ℂ m) := by
      rw [← WithLp.toLp_sum]
      congr 1
      funext a
      rw [TCOpNormAux.mulVec_prod_apply, Finset.sum_apply]
    rw [e]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mulVec_le _ _)
  have hL : ∑ p : ι × m, ‖(M *ᵥ v) p‖ ^ 2 =
      ∑ i, ‖(WithLp.toLp 2 (fun a => (M *ᵥ v) (i, a)) : EuclideanSpace ℂ m)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      (TCOpNormAux.norm_toLp_sq_aux (fun a => (M *ᵥ v) (i, a))).symm
  have hRt : ∑ p : κ × n, ‖v p‖ ^ 2 =
      ∑ j, ‖(WithLp.toLp 2 (fun b => v (j, b)) : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ =>
      (TCOpNormAux.norm_toLp_sq_aux (fun b => v (j, b))).symm
  rw [hL, hRt]
  exact TCOpNormAux.schur_aux (fun i j => ‖M.submatrix (Prod.mk i) (Prod.mk j)‖)
    (fun i => ‖(WithLp.toLp 2 (fun a => (M *ᵥ v) (i, a)) : EuclideanSpace ℂ m)‖)
    (fun j => ‖(WithLp.toLp 2 (fun b => v (j, b)) : EuclideanSpace ℂ n)‖)
    (fun i j => norm_nonneg _) (fun i => norm_nonneg _) hx hR0 hR hC

/-- **Schur test** (entrywise): if the absolute row sums are at most `R` and the absolute column
sums at most `C`, then `‖M‖ ≤ √(R C)`. -/
theorem norm_le_schur (M : Matrix m n ℂ) {R C : ℝ}
    (hR : ∀ i, ∑ j, ‖M i j‖ ≤ R) (hC : ∀ j, ∑ i, ‖M i j‖ ≤ C) :
    ‖M‖ ≤ Real.sqrt (R * C) := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · have hM : M = 0 := by
      ext i _
      exact (IsEmpty.false i).elim
    rw [hM, norm_zero]
    exact Real.sqrt_nonneg _
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · have hM : M = 0 := by
      ext _ j
      exact (IsEmpty.false j).elim
    rw [hM, norm_zero]
    exact Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun j _ => norm_nonneg _).trans (hR i₀)
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans (hC j₀)
  refine norm_le_of_sum_norm_sq_le (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (mul_nonneg hR0 hC0)]
  refine TCOpNormAux.schur_aux (fun i j => ‖M i j‖) (fun i => ‖(M *ᵥ v) i‖) (fun j => ‖v j‖)
    (fun i j => norm_nonneg _) (fun i => norm_nonneg _) (fun i => ?_) hR0 hR hC
  calc ‖(M *ᵥ v) i‖ = ‖∑ j, M i j * v j‖ := rfl
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ = ∑ j, ‖M i j‖ * ‖v j‖ := by simp_rw [norm_mul]

/-- A square block matrix with `|ι|` block rows and columns has norm at most `|ι|` times the
largest block norm (Appendix C: the partial transpose costs at most `n`). -/
theorem norm_le_card_mul_of_blocks_le (M : Matrix (ι × m) (ι × n) ℂ) {c : ℝ}
    (h : ∀ i j, ‖M.submatrix (Prod.mk i) (Prod.mk j)‖ ≤ c) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * c := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [TCOpNormAux.eq_zero_of_isEmpty_left M, norm_zero]
    simp
  have hc : 0 ≤ c := (norm_nonneg _).trans (h i₀ i₀)
  have hrow : ∀ i, ∑ j, ‖M.submatrix (Prod.mk i) (Prod.mk j)‖ ≤ (Fintype.card ι : ℝ) * c :=
    fun i => (Finset.sum_le_sum fun j _ => h i j).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hcol : ∀ j, ∑ i, ‖M.submatrix (Prod.mk i) (Prod.mk j)‖ ≤ (Fintype.card ι : ℝ) * c :=
    fun j => (Finset.sum_le_sum fun i _ => h i j).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hb := norm_le_block_schur M hrow hcol
  rwa [Real.sqrt_mul_self (mul_nonneg (Nat.cast_nonneg _) hc)] at hb

/-- **Stack norm from Gram blocks.** Let `S` stack the blocks `Sᵢ = S.submatrix (Prod.mk i) id`.
Then `‖S‖² = ‖S Sᴴ‖`, and the `(i, j)` block of `S Sᴴ` is `Sᵢ Sⱼᴴ`; so `‖S‖² ≤ R` as soon as
every row of Gram-block norms sums to at most `R` (LApp [H17](1): diagonal blocks of norm `1`,
off-diagonal blocks of norm `1/N`, hence `‖S‖² ≤ 1 + K/N`). The hypothesis `0 ≤ R` is needed
when `ι` is empty. -/
theorem norm_sq_le_of_gram_blocks (S : Matrix (ι × m) n ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i, ∑ j, ‖S.submatrix (Prod.mk i) id * (S.submatrix (Prod.mk j) id)ᴴ‖ ≤ R) :
    ‖S‖ ^ 2 ≤ R := by
  have hSS : ‖S * Sᴴ‖ = ‖S‖ ^ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Sᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
    rw [h, sq]
  have hblk : ∀ i j, (S * Sᴴ).submatrix (Prod.mk i) (Prod.mk j) =
      S.submatrix (Prod.mk i) id * (S.submatrix (Prod.mk j) id)ᴴ := fun i j => by
    rw [Matrix.submatrix_mul S Sᴴ (Prod.mk i) id (Prod.mk j) Function.bijective_id,
      Matrix.conjTranspose_submatrix]
  have hrow : ∀ i, ∑ j, ‖(S * Sᴴ).submatrix (Prod.mk i) (Prod.mk j)‖ ≤ R := fun i => by
    simp only [hblk]
    exact hR i
  have hcol : ∀ j, ∑ i, ‖(S * Sᴴ).submatrix (Prod.mk i) (Prod.mk j)‖ ≤ R := fun j => by
    simp only [hblk]
    calc ∑ i, ‖S.submatrix (Prod.mk i) id * (S.submatrix (Prod.mk j) id)ᴴ‖
        = ∑ i, ‖S.submatrix (Prod.mk j) id * (S.submatrix (Prod.mk i) id)ᴴ‖ :=
          Finset.sum_congr rfl fun i _ => by
            rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose]
      _ ≤ R := hR j
  have hb := norm_le_block_schur (S * Sᴴ) hrow hcol
  rwa [Real.sqrt_mul_self hR0, hSS] at hb

/-! ### Commutators (G1.6, G1.7) -/

/-- **G1.6.** Leibniz rule: `[P, A B] = [P, A] B + A [P, B]`. -/
theorem lie_mul_eq (P A B : Matrix n n ℂ) : ⁅P, A * B⁆ = ⁅P, A⁆ * B + A * ⁅P, B⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

omit [DecidableEq n] in
/-- **G1.6.** Adjoints: `[P, Aᴴ] = -[P, A]ᴴ` for Hermitian `P`. -/
theorem lie_conjTranspose {P : Matrix n n ℂ} (hP : P.IsHermitian) (A : Matrix n n ℂ) :
    ⁅P, Aᴴ⁆ = -(⁅P, A⁆)ᴴ := by
  simp only [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP.eq, neg_sub]

/-- **G1.6.** Inverses: if `F K = 1`, then `[P, F] = -F [P, K] F` (the paper's
`[P, K⁻¹] = -K⁻¹ [P, K] K⁻¹`; also `[P, f] = -f [P, Y] f` for `f (1 + Y) = 1`). -/
theorem lie_eq_of_mul_eq_one (P : Matrix n n ℂ) {F K : Matrix n n ℂ} (h : F * K = 1) :
    ⁅P, F⁆ = -(F * ⁅P, K⁆ * F) := by
  have h' : K * F = 1 := mul_eq_one_comm.mp h
  simp only [Ring.lie_def]
  have e : F * (P * K - K * P) * F = F * P * (K * F) - F * K * (P * F) := by noncomm_ring
  rw [e, h, h', mul_one, one_mul, neg_sub]

/-- **G1.6.** `‖[P, A B]‖ ≤ ‖[P, A]‖ ‖B‖ + ‖A‖ ‖[P, B]‖`. -/
theorem norm_lie_mul_le (P A B : Matrix n n ℂ) :
    ‖⁅P, A * B⁆‖ ≤ ‖⁅P, A⁆‖ * ‖B‖ + ‖A‖ * ‖⁅P, B⁆‖ := by
  rw [lie_mul_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- **G1.6.** The commutator norm passes to adjoints when `P` is Hermitian. -/
theorem norm_lie_conjTranspose {P : Matrix n n ℂ} (hP : P.IsHermitian) (A : Matrix n n ℂ) :
    ‖⁅P, Aᴴ⁆‖ = ‖⁅P, A⁆‖ := by
  rw [lie_conjTranspose hP, norm_neg, Matrix.l2_opNorm_conjTranspose]

/-- **G1.6.** The commutator norm passes to bounded inverses: if `F K = 1`, then
`‖[P, F]‖ ≤ ‖F‖² ‖[P, K]‖`. -/
theorem norm_lie_le_of_mul_eq_one (P : Matrix n n ℂ) {F K : Matrix n n ℂ} (h : F * K = 1) :
    ‖⁅P, F⁆‖ ≤ ‖F‖ ^ 2 * ‖⁅P, K⁆‖ := by
  rw [lie_eq_of_mul_eq_one P h, norm_neg]
  calc ‖F * ⁅P, K⁆ * F‖ ≤ ‖F * ⁅P, K⁆‖ * ‖F‖ := norm_mul_le _ _
    _ ≤ ‖F‖ * ‖⁅P, K⁆‖ * ‖F‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖F‖ ^ 2 * ‖⁅P, K⁆‖ := by ring

/-- **G1.7.** Reverse triangle inequality for `X = 2Y + Y²` (UB F3): if `(1 + Y)² = 1 + X`, then
`(2 - 2‖Y‖) ‖[P, Y]‖ ≤ ‖[P, X]‖`. -/
theorem norm_lie_le_of_sq_eq (P : Matrix n n ℂ) {X Y : Matrix n n ℂ}
    (h : (1 + Y) ^ 2 = 1 + X) : (2 - 2 * ‖Y‖) * ‖⁅P, Y⁆‖ ≤ ‖⁅P, X⁆‖ := by
  have hX : X = Y + Y + Y * Y := by
    have e : (1 + Y) ^ 2 = 1 + (Y + Y + Y * Y) := by noncomm_ring
    rw [e] at h
    exact (add_left_cancel h).symm
  have hlie : ⁅P, Y⁆ + ⁅P, Y⁆ = ⁅P, X⁆ - (⁅P, Y⁆ * Y + Y * ⁅P, Y⁆) := by
    rw [hX]
    simp only [Ring.lie_def]
    noncomm_ring
  have h2 : ‖⁅P, Y⁆ + ⁅P, Y⁆‖ = 2 * ‖⁅P, Y⁆‖ := by
    rw [← two_smul ℂ ⁅P, Y⁆, norm_smul, Complex.norm_two]
  have h3 : ‖⁅P, Y⁆ + ⁅P, Y⁆‖ ≤ ‖⁅P, X⁆‖ + (‖⁅P, Y⁆‖ * ‖Y‖ + ‖Y‖ * ‖⁅P, Y⁆‖) := by
    rw [hlie]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
  have e1 : (2 - 2 * ‖Y‖) * ‖⁅P, Y⁆‖ = 2 * ‖⁅P, Y⁆‖ - 2 * (‖Y‖ * ‖⁅P, Y⁆‖) := by ring
  have e2 : ‖⁅P, Y⁆‖ * ‖Y‖ = ‖Y‖ * ‖⁅P, Y⁆‖ := mul_comm _ _
  rw [e1]
  linarith [h2, h3, e2]

end

end Indefinite.TC
