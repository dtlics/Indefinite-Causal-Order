import Indefinite.LCHaar
import Indefinite.Visibility
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Hidden Haar blocks: visible blocks, hidden rows, defects and second moments (`TCHaarBlocks`)

**Paper.**
* Appendix B (`force.tex`), subsection `sec:both`: the overlap matrices `X, Y, Z` are the leading
  `n × n` blocks of independent Haar unitaries of size `2n`; each is a contraction.  For the
  ideal switch the cross block is `f^id_{ai,gj} = p η² X_{aj} Ȳ_{gi} ‖Z‖²_HS / n³`
  (eq. `(cross)`); each hidden block has expected squared Hilbert–Schmidt norm `n/2`, so
  independence gives the ideal mean `p η²/8`.
* Appendix B, subsection `sec:completion` (fixed error): the hidden blocks come from unitaries
  of size `n + r` with `r/n` a small constant, and the ideal score is `η² [n/(n+r)]³`.
* Appendix C (`locations.tex`, `app:locations`): `X, Y, Z` are the upper-left `n × n` blocks of
  independent Haar unitaries of size `n + r`; `H_M` is the remaining `r` rows of the first `n`
  columns and `D_M = H_M† H_M = I − M† M`.  Eq. `(score)` holds since `E ‖M‖²_HS = n²/(n+r)`;
  eq. `(haaribp)` produces the factors `conj(M̂_{kj}) M̂_{kl}` of a hidden row `k`, whose sum over
  the hidden rows is `(D_M)_{jl}`; the row filters `D̃_M = H_M† diag(z) H_M` need `‖H_M‖ ≤ 1`.

**Plan.** Tier C outline Part 5.1 (row `TCHaarBlocks`: "`block`, `hiddenRows`,
`defect = hiddenRowsᴴ·hiddenRows`; `∫ hsNormSq block = n²/(n+r)`; product integral ([L2](4))"),
Part 4 R14 (this module replaces `LAppHaarBlocks` and the Haar-block internals of `LCScore`) and
Part 6 X12; lower-bound appendix outline §5.1 (`LAppHaarBlocks`), Def B.1, [L2](4), [L3], [L10](3)
and [X1]; lower-bound outline D11, C26 and E2.  Consumers: `LCFamily1` (environment vectors
from the rows of `X̂, Ŷ, Ẑ`), `LCScore` (ideal mean, [L2](4)), `LAppHaarIBP` ([L3]: hidden rows
and defects) and `LAppFixedScore` ([X1]: `r = ⌈ρn⌉`).

## Conventions

* **Types.**  The visible size is `n = card ι` and the number of hidden rows is `r = card κ`; a
  hidden unitary is `M̂ : LC.U (ι ⊕ κ)` (the `LCHaar` convention for unitaries of size `n + r`),
  with the visible indices on the left summand.  In the families `ι = Bits k` (so `n = 2^k`);
  `κ = Bits k` or `Fin n` for `r = n` (Lemma 9, Lemma 4), `κ = Fin ⌈ρn⌉₊` at fixed error.
* **Blocks.**  `block M̂ = M̂.toBlocks₁₁` is the visible block `M = (M̂_{aj})_{a,j ≤ n}`,
  `hiddenRows M̂ = M̂.toBlocks₂₁ : Matrix κ ι ℂ` is `H_M` (rows `κ`, columns `ι`, the layout of
  `LAppRowWeights.weightedDefect`), and `defect M̂ = 1 − Mᴴ M` is `D_M`; `defect_eq` gives the
  form `H_Mᴴ H_M` and `defect_apply` its entries `∑_k conj(M̂_{kj}) M̂_{kl}`.
* **Hidden triples.**  `HiddenTriple ι κ = U × U × U` (right nested) carries `(X̂, Ŷ, Ẑ)` as
  `θ.1, θ.2.1, θ.2.2`, with the independent Haar measure `haarTriple ι κ`.  A family whose
  parameter space has further independent factors (terminal pairs, coins) should take
  `Θ = HiddenTriple ι κ × Ω` with `(haarTriple ι κ).prod ν`; then `Prod.fst` is measure
  preserving (`measurePreserving_fst`, `ν` a probability measure) and `integral_blockScore_comp`
  applies.  Every statement about `haar`/`haarTriple` assumes `[Nonempty (ι ⊕ κ)]`, which
  instance search finds from `[Nonempty ι]` (e.g. `ι = Bits k`).
* **Norms.**  `‖·‖_HS²` is the project's `Indefinite.hsNormSq` (`Visibility`).  Operator norms
  are L2 operator norms (`open scoped Matrix.Norms.L2Operator`, as in `TCOpNorm` and
  `LAppRowWeights`), opened only in the section `Norms`.  Continuity statements use the default
  (product) topology on matrices.
* **Integrals** are real-valued Bochner integrals of continuous functions on compact groups.

## Main statements

* `sum_star_mul_col_unitary`, `sum_star_mul_row_unitary`: columns and rows of a unitary are
  orthonormal (`LCFamily1`: the environment vectors `X̂_{a,·} ⊗ conj Ẑ_{u,·}` are orthonormal);
* `block_apply`, `hiddenRows_apply`; `gram_block_add_gram_hiddenRows : MᴴM + H_MᴴH_M = 1`;
  `defect_eq`, `defect_apply`, `defect_posSemidef`, `defect_isHermitian`;
* `norm_block_le`, `norm_hiddenRows_le`, `norm_defect_le` (all `≤ 1`; L2 operator norm);
* `continuous_block`, `continuous_hiddenRows`, `continuous_defect`, `continuous_hsNormSq_block`,
  `integrable_hsNormSq_block`; `hsNormSq_nonneg`, `ofReal_hsNormSq`, `hsNormSq_block_eq`;
* `integral_normSq_block_apply : E |M̂_{aj}|² = 1/(n+r)` and
  `integral_hsNormSq_block : E ‖M‖²_HS = n²/(n+r)` (eq. `(score)`);
* `integral_score_product : E ‖X‖²‖Y‖²‖Z‖² = (n²/(n+r))³` ([L2](4)), and for the normalized
  score `blockScore θ = ‖X‖²‖Y‖²‖Z‖²/n³` (`blockScore_nonneg`, `continuous_blockScore`):
  `integral_blockScore = (n/(n+r))³`, `integral_blockScore_comp` (any parameter space mapping
  measure-preservingly onto the triple), `integrable_blockScore`, `integrable_blockScore_comp`;
* `r = n` (C26): `blockRatio_cube_of_card_eq : (n/(n+r))³ = 1/8` and
  `integral_blockScore_of_card_eq : E blockScore = 1/8`;
* `blockRatio_cube_ge : (1/(1+ρ))³ − 3/n ≤ (n/(n+r))³` for `r ≤ ρn + 1` ([X1], with
  `r = ⌈ρn⌉₊` by `Nat.ceil_lt_add_one`).

## Proof routes

* `norm_block_le`, `norm_hiddenRows_le`.  Either compress: `block M̂ = Eᴴ M̂ E` and
  `hiddenRows M̂ = Fᴴ M̂ E` with the isometries `E = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).submatrix id
  Sum.inl`, `F = (1 : …).submatrix id Sum.inr` (`Matrix.submatrix_mul`, `Matrix.submatrix_one`),
  then `Matrix.l2_opNorm_mul`, `‖E‖² = ‖EᴴE‖ = ‖1‖ ≤ 1` (`Matrix.l2_opNorm_conjTranspose_mul_self`)
  and `‖M̂‖ = 1` (`CStarRing.norm_of_mem_unitary` with the scoped `Matrix.instCStarRing`; for an
  empty index type all norms vanish) — the argument of `TCOpNorm.norm_submatrix_le`, which must
  be copied, since `TCOpNorm` is not imported here.  Or bound vectors: `Matrix.l2_opNorm_def`, `ContinuousLinearMap.opNorm_le_bound`, and
  `‖block M̂ x‖² + ‖hiddenRows M̂ x‖² = ‖x‖²` from `gram_block_add_gram_hiddenRows`.
* `integral_hsNormSq_block`.  Rewrite with `hsNormSq_block_eq`, apply `integral_finsetSum`
  twice (each entry is continuous, `LC.integrable_compact_of_continuous`), then
  `integral_normSq_block_apply`, `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul` and
  `n · (n · 1/(n+r)) = n²/(n+r)` (`ring`).
* `blockRatio_cube_ge`.  With `a = 1/(1+ρ) ∈ (0,1]` and `b = n/(n+r) ∈ [0,1]`:
  `b ≥ n/(n(1+ρ)+1)`, so `a − b ≤ 1/((1+ρ)(n(1+ρ)+1)) ≤ 1/n`; if `a ≤ b` the claim is
  `a³ ≤ b³ + 3/n`, else `a³ − b³ = (a − b)(a² + ab + b²) ≤ 3 (a − b) ≤ 3/n`.

Private helpers, if any, go in the namespace `Indefinite.TC.TCHaarBlocksAux`.
-/

open MeasureTheory
open scoped Matrix ComplexOrder

namespace Indefinite.TC

noncomputable section

/-! ### Rows and columns of a unitary -/

section Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The columns of a unitary are orthonormal: `∑_c conj(M_{cj}) M_{cj'} = δ_{jj'}`. -/
theorem sum_star_mul_col_unitary (M : LC.U ι) (j j' : ι) :
    ∑ c, star ((M : Matrix ι ι ℂ) c j) * (M : Matrix ι ι ℂ) c j' = if j = j' then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp M.2) j) j'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa only [Matrix.star_apply] using h

/-- The rows of a unitary are orthonormal: `∑_c conj(M_{ac}) M_{a'c} = δ_{aa'}` (in `LCFamily1`
the untagged environment vectors `X̂_{a,·} ⊗ conj Ẑ_{u,·}` are orthonormal). -/
theorem sum_star_mul_row_unitary (M : LC.U ι) (a a' : ι) :
    ∑ c, star ((M : Matrix ι ι ℂ) a c) * (M : Matrix ι ι ℂ) a' c = if a = a' then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp M.2) a') a
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.star_apply] at h
  calc ∑ c, star ((M : Matrix ι ι ℂ) a c) * (M : Matrix ι ι ℂ) a' c
      = ∑ c, (M : Matrix ι ι ℂ) a' c * star ((M : Matrix ι ι ℂ) a c) :=
        Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ = if a = a' then 1 else 0 := by
        rw [h]
        exact if_congr eq_comm rfl rfl

end Unitary

/-! ### Squared Hilbert–Schmidt norms -/

section HS

variable {n : Type*} [Fintype n]

theorem hsNormSq_nonneg (A : Matrix n n ℂ) : 0 ≤ hsNormSq A := by
  unfold hsNormSq
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _

/-- `‖A‖²_HS = ∑_{ab} conj(A_{ab}) A_{ab}` as a complex number (the contraction
`∑_{u,v} |Z_{uv}|²` of eq. `(cross)`). -/
theorem ofReal_hsNormSq (A : Matrix n n ℂ) :
    ((hsNormSq A : ℝ) : ℂ) = ∑ a, ∑ b, star (A a b) * A a b := by
  simp only [hsNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def]
  exact Complex.normSq_eq_conj_mul_self

end HS

/-! ### Auxiliary operator-norm bounds (the argument of `TCOpNorm.norm_submatrix_le`) -/

section NormAux

open scoped Matrix.Norms.L2Operator

namespace TCHaarBlocksAux

/-- `‖1‖ ≤ 1` for the L2 operator norm (equality holds for a nonempty index type). -/
theorem norm_one_le_aux {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ n))

/-- An isometry (`Vᴴ V = 1`) has L2 operator norm at most one. -/
theorem norm_le_one_of_isometry_aux {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self V, hV]
    exact norm_one_le_aux
  nlinarith [norm_nonneg V]

/-- A unitary has L2 operator norm at most one. -/
theorem norm_unitary_le_aux {m : Type} [Fintype m] [DecidableEq m] (M : LC.U m) :
    ‖(M : Matrix m m ℂ)‖ ≤ 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp M.2
  rw [Matrix.star_eq_conjTranspose] at h
  exact norm_le_one_of_isometry_aux h

/-- A submatrix along injective row and column maps has norm at most that of the whole matrix
(the argument of `TCOpNorm.norm_submatrix_le`, which is not imported here). -/
theorem norm_submatrix_le_aux {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (K : Matrix m n ℂ) {f : m' → m} {g : n' → n}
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
    exact norm_le_one_of_isometry_aux hP
  rw [hKPQ]
  calc ‖(1 : Matrix m m ℂ).submatrix f id * K * (1 : Matrix n n ℂ).submatrix id g‖
      ≤ ‖(1 : Matrix m m ℂ).submatrix f id * K‖ * ‖(1 : Matrix n n ℂ).submatrix id g‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(1 : Matrix m m ℂ).submatrix f id‖ * ‖K‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) (norm_le_one_of_isometry_aux hQ) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖K‖) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPn (norm_nonneg _)) zero_le_one
    _ = ‖K‖ := by ring

end TCHaarBlocksAux

end NormAux

/-! ### Visible blocks, hidden rows and defects -/

section Blocks

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The visible block `M = (M̂_{aj})_{a, j ≤ n}` of a hidden unitary `M̂` of size `n + r`
(the upper-left `n × n` block; Def B.1, `sec:both`). -/
def block (M : LC.U (ι ⊕ κ)) : Matrix ι ι ℂ :=
  (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).toBlocks₁₁

/-- The hidden rows `H_M = (M̂_{kj})_{k > n, j ≤ n}`: the remaining `r` rows of the first `n`
columns (`app:locations`).  Rows are indexed by `κ`, columns by `ι`. -/
def hiddenRows (M : LC.U (ι ⊕ κ)) : Matrix κ ι ℂ :=
  (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).toBlocks₂₁

/-- The defect `D_M = I − M†M` of the visible block (`app:locations`); by `defect_eq` it equals
`H_M† H_M`. -/
def defect (M : LC.U (ι ⊕ κ)) : Matrix ι ι ℂ :=
  1 - (block M)ᴴ * block M

@[simp]
theorem block_apply (M : LC.U (ι ⊕ κ)) (a j : ι) :
    block M a j = (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inl a) (Sum.inl j) :=
  rfl

@[simp]
theorem hiddenRows_apply (M : LC.U (ι ⊕ κ)) (k : κ) (j : ι) :
    hiddenRows M k j = (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inr k) (Sum.inl j) :=
  rfl

/-- The first `n` columns of `M̂` are orthonormal: `M†M + H_M†H_M = I`. -/
theorem gram_block_add_gram_hiddenRows (M : LC.U (ι ⊕ κ)) :
    (block M)ᴴ * block M + (hiddenRows M)ᴴ * hiddenRows M = 1 := by
  ext j l
  have h := sum_star_mul_col_unitary M (Sum.inl j) (Sum.inl l)
  rw [Fintype.sum_sum_type] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, block_apply,
    hiddenRows_apply, h, Matrix.one_apply, Sum.inl.injEq]

/-- `D_M = H_M† H_M` (`app:locations`; master plan: `defect = hiddenRowsᴴ·hiddenRows`). -/
theorem defect_eq (M : LC.U (ι ⊕ κ)) : defect M = (hiddenRows M)ᴴ * hiddenRows M := by
  rw [defect, ← gram_block_add_gram_hiddenRows M]
  abel

/-- The entries of the defect: `(D_M)_{jl} = ∑_k conj(M̂_{kj}) M̂_{kl}` over the hidden rows `k`
(the factors produced by eq. `(haaribp)`, summed over the hidden rows; [L3]). -/
theorem defect_apply (M : LC.U (ι ⊕ κ)) (j l : ι) :
    defect M j l = ∑ k, star ((M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inr k) (Sum.inl j)) *
      (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inr k) (Sum.inl l) := by
  rw [defect_eq, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hiddenRows_apply]

theorem defect_posSemidef (M : LC.U (ι ⊕ κ)) : (defect M).PosSemidef := by
  rw [defect_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem defect_isHermitian (M : LC.U (ι ⊕ κ)) : (defect M).IsHermitian :=
  (defect_posSemidef M).isHermitian

section Norms

open scoped Matrix.Norms.L2Operator

/-- The visible block is a contraction (`sec:both`: "each mean in the table is a contraction";
C27: `T = (Y ⊗ X†)·Swap` has `‖T‖ ≤ 1`; [L1]: `‖Γ‖ ≤ ‖X‖‖Z‖ ≤ 1`). -/
theorem norm_block_le (M : LC.U (ι ⊕ κ)) : ‖block M‖ ≤ 1 := by
  have e : block M = (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).submatrix Sum.inl Sum.inl := rfl
  rw [e]
  exact (TCHaarBlocksAux.norm_submatrix_le_aux _ Sum.inl_injective Sum.inl_injective).trans
    (TCHaarBlocksAux.norm_unitary_le_aux M)

/-- The hidden rows form a contraction (the hypothesis `‖H_M‖ ≤ 1` of the row-filter bound
`‖D̃_M‖ ≤ 2`, `LAppRowWeights.norm_rowFilter_le`, [L10](3)). -/
theorem norm_hiddenRows_le (M : LC.U (ι ⊕ κ)) : ‖hiddenRows M‖ ≤ 1 := by
  have e : hiddenRows M = (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).submatrix Sum.inr Sum.inl := rfl
  rw [e]
  exact (TCHaarBlocksAux.norm_submatrix_le_aux _ Sum.inr_injective Sum.inl_injective).trans
    (TCHaarBlocksAux.norm_unitary_le_aux M)

/-- The defect is a contraction: `‖D_M‖ = ‖H_M‖² ≤ 1`. -/
theorem norm_defect_le (M : LC.U (ι ⊕ κ)) : ‖defect M‖ ≤ 1 := by
  rw [defect_eq, Matrix.l2_opNorm_conjTranspose_mul_self]
  have h0 := norm_nonneg (hiddenRows M)
  have h1 := norm_hiddenRows_le M
  nlinarith

end Norms

/-! ### Continuity -/

theorem continuous_block : Continuous fun M : LC.U (ι ⊕ κ) => block M :=
  continuous_matrix fun a j => continuous_subtype_val.matrix_elem (Sum.inl a) (Sum.inl j)

theorem continuous_hiddenRows : Continuous fun M : LC.U (ι ⊕ κ) => hiddenRows M :=
  continuous_matrix fun k j => continuous_subtype_val.matrix_elem (Sum.inr k) (Sum.inl j)

theorem continuous_defect : Continuous fun M : LC.U (ι ⊕ κ) => defect M := by
  show Continuous fun M : LC.U (ι ⊕ κ) => 1 - (block M)ᴴ * block M
  exact continuous_const.sub (continuous_block.matrix_conjTranspose.matrix_mul continuous_block)

theorem continuous_hsNormSq_block : Continuous fun M : LC.U (ι ⊕ κ) => hsNormSq (block M) := by
  unfold hsNormSq
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_normSq.comp (continuous_block.matrix_elem a j)

/-- `‖M‖²_HS` as a sum of squared entries of `M̂` (the form of `LC.haar_entry_normSq`). -/
theorem hsNormSq_block_eq (M : LC.U (ι ⊕ κ)) :
    hsNormSq (block M) =
      ∑ a, ∑ j, ‖(M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inl a) (Sum.inl j)‖ ^ 2 := by
  simp only [hsNormSq, Complex.normSq_eq_norm_sq, block_apply]

/-! ### Hidden triples and the normalized block score -/

variable (ι κ) in
/-- Three hidden unitaries `(X̂, Ŷ, Ẑ)` of size `n + r` (Def B.1), right nested:
`θ.1 = X̂`, `θ.2.1 = Ŷ`, `θ.2.2 = Ẑ`.  Its Haar measure is `haarTriple ι κ`. -/
abbrev HiddenTriple : Type :=
  LC.U (ι ⊕ κ) × LC.U (ι ⊕ κ) × LC.U (ι ⊕ κ)

/-- The normalized ideal score of the hidden blocks, `‖X‖²_HS ‖Y‖²_HS ‖Z‖²_HS / n³`: the ideal
test value of eq. `(cross)` divided by `p η²` (by `√(π_β π_c) η_A η_B` for two lists). -/
def blockScore (θ : HiddenTriple ι κ) : ℝ :=
  hsNormSq (block θ.1) * hsNormSq (block θ.2.1) * hsNormSq (block θ.2.2) /
    (Fintype.card ι : ℝ) ^ 3

theorem blockScore_nonneg (θ : HiddenTriple ι κ) : 0 ≤ blockScore θ :=
  div_nonneg (mul_nonneg (mul_nonneg (hsNormSq_nonneg _) (hsNormSq_nonneg _))
    (hsNormSq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 3)

theorem continuous_blockScore : Continuous fun θ : HiddenTriple ι κ => blockScore θ := by
  unfold blockScore
  exact (((continuous_hsNormSq_block.comp continuous_fst).mul
    (continuous_hsNormSq_block.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_hsNormSq_block.comp (continuous_snd.comp continuous_snd))).div_const _

end Blocks

/-! ### Haar second moments of the blocks -/

section Integrals

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty (ι ⊕ κ)]

variable (ι κ) in
/-- The Haar measure of three independent hidden unitaries `(X̂, Ŷ, Ẑ)`: a probability
measure. -/
abbrev haarTriple : Measure (HiddenTriple ι κ) :=
  (LC.haar (ι ⊕ κ)).prod ((LC.haar (ι ⊕ κ)).prod (LC.haar (ι ⊕ κ)))

/-- E2 on a visible entry: `E |M̂_{aj}|² = 1/(n+r)`. -/
theorem integral_normSq_block_apply (a j : ι) :
    ∫ M, ‖block M a j‖ ^ 2 ∂LC.haar (ι ⊕ κ) = 1 / ((Fintype.card ι : ℝ) + Fintype.card κ) := by
  have h := LC.haar_entry_normSq (ι := ι ⊕ κ) (Sum.inl a) (Sum.inl j)
  rwa [Fintype.card_sum, Nat.cast_add] at h

theorem integrable_hsNormSq_block :
    Integrable (fun M : LC.U (ι ⊕ κ) => hsNormSq (block M)) (LC.haar (ι ⊕ κ)) :=
  LC.integrable_compact_of_continuous _ continuous_hsNormSq_block

/-- `E ‖M‖²_HS = n²/(n+r)` (`app:locations`, below eq. `(score)`; [L2](4); C26 with `r = n`:
`n/2`). -/
theorem integral_hsNormSq_block :
    ∫ M, hsNormSq (block M) ∂LC.haar (ι ⊕ κ) =
      (Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) + Fintype.card κ) := by
  have hint : ∀ a j : ι,
      Integrable (fun M : LC.U (ι ⊕ κ) => ‖block M a j‖ ^ 2) (LC.haar (ι ⊕ κ)) := fun a j =>
    LC.integrable_compact_of_continuous _ ((continuous_block.matrix_elem a j).norm.pow 2)
  have heq : (fun M : LC.U (ι ⊕ κ) => hsNormSq (block M)) =
      fun M => ∑ a, ∑ j, ‖block M a j‖ ^ 2 := by
    funext M
    simp only [hsNormSq, Complex.normSq_eq_norm_sq]
  have hrow : ∀ a : ι, ∫ M, ∑ j, ‖block M a j‖ ^ 2 ∂LC.haar (ι ⊕ κ) =
      (Fintype.card ι : ℝ) * (1 / ((Fintype.card ι : ℝ) + Fintype.card κ)) := by
    intro a
    rw [integral_finsetSum Finset.univ (fun j _ => hint a j)]
    simp only [integral_normSq_block_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [heq, integral_finsetSum Finset.univ
    (fun a _ => integrable_finsetSum Finset.univ fun j _ => hint a j)]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- [L2](4), the product integral: by independence,
`E ‖X‖²_HS ‖Y‖²_HS ‖Z‖²_HS = (n²/(n+r))³`. -/
theorem integral_score_product :
    ∫ θ, hsNormSq (block θ.1) * hsNormSq (block θ.2.1) * hsNormSq (block θ.2.2)
        ∂haarTriple ι κ =
      ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ 3 := by
  simp_rw [mul_assoc]
  rw [integral_prod_mul (fun M : LC.U (ι ⊕ κ) => hsNormSq (block M))
      (fun P : LC.U (ι ⊕ κ) × LC.U (ι ⊕ κ) => hsNormSq (block P.1) * hsNormSq (block P.2)),
    integral_prod_mul (fun M : LC.U (ι ⊕ κ) => hsNormSq (block M))
      (fun M : LC.U (ι ⊕ κ) => hsNormSq (block M)),
    integral_hsNormSq_block]
  ring

/-- The normalized ideal score has mean `(n/(n+r))³` (eq. `(score)`; [L2](4), [X1]). -/
theorem integral_blockScore :
    ∫ θ, blockScore θ ∂haarTriple ι κ =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ 3 := by
  simp only [blockScore]
  rw [integral_div, integral_score_product]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
    have hnr : (0 : ℝ) < Fintype.card ι + Fintype.card κ :=
      add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg _)
    have hn' : (Fintype.card ι : ℝ) ≠ 0 := hn.ne'
    have hnr' : (Fintype.card ι : ℝ) + Fintype.card κ ≠ 0 := hnr.ne'
    field_simp

/-- `integral_blockScore` on any parameter space `Θ` that maps measure-preservingly onto the
hidden triple, e.g. `Prod.fst : HiddenTriple ι κ × Ω → HiddenTriple ι κ` for
`(haarTriple ι κ).prod ν` with `ν` a probability measure (`measurePreserving_fst`). -/
theorem integral_blockScore_comp {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {π : Θ → HiddenTriple ι κ} (hπ : MeasurePreserving π μ (haarTriple ι κ)) :
    ∫ θ, blockScore (π θ) ∂μ =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ 3 := by
  rw [← integral_blockScore, ← hπ.map_eq, integral_map hπ.measurable.aemeasurable]
  rw [hπ.map_eq]
  exact continuous_blockScore.aestronglyMeasurable

theorem integrable_blockScore :
    Integrable (fun θ : HiddenTriple ι κ => blockScore θ) (haarTriple ι κ) :=
  LC.integrable_compact_of_continuous _ continuous_blockScore

theorem integrable_blockScore_comp {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {π : Θ → HiddenTriple ι κ} (hπ : MeasurePreserving π μ (haarTriple ι κ)) :
    Integrable (fun θ => blockScore (π θ)) μ :=
  hπ.integrable_comp_of_integrable integrable_blockScore

end Integrals

section EqualSize

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The cubed block ratio for `r = n`: `(n/(n+n))³ = 1/8` (C26; use it after
`integral_blockScore_comp`). -/
theorem blockRatio_cube_of_card_eq (hκ : Fintype.card κ = Fintype.card ι) :
    ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ 3 = 1 / 8 := by
  rw [hκ]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn2 : (0 : ℝ) < Fintype.card ι + Fintype.card ι := by linarith
  have h2 : (Fintype.card ι : ℝ) / (Fintype.card ι + Fintype.card ι) = 1 / 2 := by
    rw [div_eq_iff hn2.ne']
    ring
  rw [h2]
  norm_num

/-- C26 (`sec:both`, `r = n`): the normalized ideal score has mean `(n/2n)³ = 1/8`, so the ideal
mean is `p η²/8` (two lists: `√(π_β π_c) η_A η_B / 8`). -/
theorem integral_blockScore_of_card_eq (hκ : Fintype.card κ = Fintype.card ι) :
    ∫ θ, blockScore θ ∂haarTriple ι κ = 1 / 8 := by
  rw [integral_blockScore, blockRatio_cube_of_card_eq hκ]

end EqualSize

/-! ### The block ratio at fixed error -/

namespace TCHaarBlocksAux

/-- For `a, b ∈ [0, 1]` with `a − b ≤ c`, `c ≥ 0`: `a³ − 3c ≤ b³`
(`a³ − b³ = (a − b)(a² + ab + b²) ≤ 3 (a − b)` when `b ≤ a`). -/
theorem cube_sub_le_aux {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hab : a - b ≤ c) : a ^ 3 - 3 * c ≤ b ^ 3 := by
  rcases le_total a b with h | h
  · have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha0 h 3
    linarith
  · have hs : a ^ 2 + a * b + b ^ 2 ≤ 3 := by
      nlinarith [mul_le_mul ha1 hb1 hb0 zero_le_one, mul_le_mul ha1 ha1 ha0 zero_le_one,
        mul_le_mul hb1 hb1 hb0 zero_le_one]
    have hd : 0 ≤ a - b := sub_nonneg.mpr h
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    have h2 : (a - b) * (a ^ 2 + a * b + b ^ 2) ≤ (a - b) * 3 :=
      mul_le_mul_of_nonneg_left hs hd
    linarith

end TCHaarBlocksAux

/-- [X1] (`sec:completion`, `app:locations` second setting): with `r ≤ ρn + 1` hidden rows (for
`r = ⌈ρn⌉₊` use `Nat.ceil_lt_add_one`), the cubed block ratio is at least `1/(1+ρ)³ − 3/n`, so
`η² (n/(n+r))³ ≥ η²/(1+ρ)³ − 3η²/n`. -/
theorem blockRatio_cube_ge {n r : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : (r : ℝ) ≤ ρ * n + 1) :
    (1 / (1 + ρ)) ^ 3 - 3 / (n : ℝ) ≤ ((n : ℝ) / (n + r)) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1ρ : (0 : ℝ) < 1 + ρ := by linarith
  have hnr : (0 : ℝ) < n + r := by linarith
  have ha0 : 0 ≤ 1 / (1 + ρ) := div_nonneg zero_le_one h1ρ.le
  have ha1 : 1 / (1 + ρ) ≤ 1 := by
    rw [div_le_one₀ h1ρ]
    linarith
  have hb0 : 0 ≤ (n : ℝ) / (n + r) := div_nonneg hn0.le hnr.le
  have hb1 : (n : ℝ) / (n + r) ≤ 1 := by
    rw [div_le_one₀ hnr]
    linarith
  have hc0 : (0 : ℝ) ≤ 1 / n := div_nonneg zero_le_one hn0.le
  -- `a − b = (r − ρn)/((1+ρ)(n+r)) ≤ 1/n`, since `r − ρn ≤ 1` and `(1+ρ)(n+r) ≥ n`
  have hab : 1 / (1 + ρ) - (n : ℝ) / (n + r) ≤ 1 / n := by
    rw [div_sub_div _ _ h1ρ.ne' hnr.ne', div_le_div_iff₀ (mul_pos h1ρ hnr) hn0]
    nlinarith [mul_le_mul_of_nonneg_right hr hn0.le, mul_nonneg hρ hn0.le, mul_nonneg hρ hr0]
  have key := TCHaarBlocksAux.cube_sub_le_aux ha0 ha1 hb0 hb1 hc0 hab
  have h3 : 3 / (n : ℝ) = 3 * (1 / n) := by ring
  rw [h3]
  exact key

/-! ### Instance checks -/

section InstanceChecks

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]

example : IsProbabilityMeasure (haarTriple ι κ) := inferInstance
example : CompactSpace (HiddenTriple ι κ) := inferInstance
example : BorelSpace (HiddenTriple ι κ) := inferInstance
example {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst ((haarTriple ι κ).prod ν) (haarTriple ι κ) :=
  measurePreserving_fst
example (k : ℕ) (r : ℕ) : Nonempty (LC.Bits k ⊕ Fin r) := inferInstance

end InstanceChecks

end

end Indefinite.TC
