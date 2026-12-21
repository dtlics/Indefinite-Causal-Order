import Indefinite.LAppSymExtA
import Indefinite.TCOpNorm
import QIT.Util.Matrix.PosSqrt

/-!
# Symmetric purification (E11) and the transfer of positivity

Tier C module `LAppSymExt` (sub-project X9). The first part (`LAppSymExtA`: site operators,
invariance under the permutations of the sites, the lift `A ↦ A ⊗ 1` to the pairs and the
compression `symExtComp` to the symmetric extension) is imported and re-exported; consumers import
only this file.

**Paper.** Appendix D (`weights.tex`), subsection `app:gaussian-moments`: "To prove an operator
bound, evaluate it on an arbitrary state, including any other registers. Our tests are invariant
under permutations within each earlier list of `k` wires of dimension `h`, so we may average the
state over these permutations. A fixed channel extends it to the symmetric space of `k` pairs.
[...] The tests act on the first legs of this extension." Appendix E (`sampling.tex`): "Use one
measurement and symmetric extension on the full list". The paper copies the Schur label and
purifies the permutation factor; the plan replaces this by the explicit purification
`(√ρ̄ ⊗ I)|Φ⟩^{⊗k}` (E11), which is what is stated here.

**Plan.** lower-bound appendix outline: §5.1 (module `LAppSymExt`: `symmetric_purification`), Part 3
item E11, and its uses `[L14](6)` (flag FL8), `[L18](1)`, `[L18](2)`, `[L18](5)` (flag FL12),
`[H12](1)`, `[H13](1)`. Tier C outline: Part 5.6 (row `LAppSymExt`) and Part 6, row X9.

## Names (plan → Lean)

| plan | here |
|---|---|
| `ρ : density on (Fin k → Fin h)` | `ρ : Matrix (Z × TensorPower ι k) _ ℂ` with `ρ.PosSemidef` (center `Z`) |
| `symSubspace k (Fin h × Fin h)` | QIT `symmetricSubspace (a := ι × ι) k` |
| `PermInvariant O` | `SitePermInvariant O` |
| `O ⊗ 1` | `pairLift O` |
| `⟪Ψ, (O ⊗ 1) Ψ⟫` | `∑ z', star (Ψ z') ⬝ᵥ (pairLift O *ᵥ Ψ z')` |
| compression to `ℂ^Z ⊗ Sym^k(ℂ^h ⊗ ℂ^h)` | `symExtComp` (`LAppSymExtA`) |

With a center `Z` the purifying system is `ℂ^Z ⊗ (ℂ^ι)^{⊗k}`. Its `(ℂ^ι)^{⊗k}` part forms the second
legs of the pairs; its `ℂ^Z` part is kept as the index `z'` of a family of vectors `Ψ z'` (the
reduced state of the extension is a mixture). For `Z = Unit` this is the plan's single vector `Ψ`.

## Main statements

* `symmetric_purification` (E11): for `ρ ⪰ 0` there are vectors `Ψ z'`, symmetric in the pairs,
  with `∑_{z'} ⟨Ψ z', (O ⊗ 1) Ψ z'⟩ = Tr(O ρ)` for every invariant `O`.
* `symExt_ensemble`, `symExt_vector`, `symExt_density`: the same in the occupation basis:
  `Tr(O ρ) = ∑_{z'} ⟨ψ z', C(O) ψ z'⟩ = Tr(C(O) ω)` with `C = symExtComp`.
* Transfer: `symExtComp_eq_zero_iff`, `symExtComp_inj`, `isHermitian_symExtComp_iff`,
  `posSemidef_symExtComp_iff`, `symExtComp_nonneg_iff`, `symExtComp_le_symExtComp_iff` (on
  invariant operators `C` reflects equality, hermiticity and the Loewner order),
  `norm_symExtComp_le` (`C` is a contraction for the operator norm) and `norm_symExtComp_eq`
  (`C` is isometric on invariant operators).
* One-body operators on the first legs: `legLift_siteSum`, `pairLift_kronecker_siteSum`,
  `symLegComp_siteSum`, `symExtComp_kronecker_siteSum`
  (`C(M ⊗ ∑ₜ G_t) = M ⊗ E† (∑ₜ (G ⊗ 1)_t) E`, which is `M ⊗ symOneBody k (G ⊗ₖ 1)` of
  `LAppGaussMomentsA` by `rfl`).

## Use by the consumers

* `LAppTransfer`, FL8 (`[L14](6)`): take `Z = ι = c`, the Bell sum on single legs
  `S₁ = h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ siteSum k |i⟩⟨j|` and `X = 1 + partialTransposeA S₁`. `X` is invariant
  (`SitePermInvariant.one`, `.add`, `.smul`, `.sum`, `.partialTransposeA`,
  `sitePermInvariant_kronecker_siteSum`). By `symExtComp_add`, `symExtComp_one`,
  `symExtComp_partialTransposeA`, `symExtComp_smul`, `symExtComp_sum` and
  `symExtComp_kronecker_siteSum`, `symExtComp X = 1 + partialTransposeA (symBellSum k)` (`rfl` for
  `LAppGaussMoments`' `symBellSum`, since `siteSum = tpOneBody`), which is `⪰ 0`
  (`one_add_partialTransposeA_symBellSum_posSemidef`). Then `posSemidef_symExtComp_iff` gives
  `X ⪰ 0`.
* `LAppFirstTerm` (`[L18]`): `symExt_ensemble` or `symExt_density` to pass to the extension;
  `symExtComp_mul_of_left`, `symExtComp_inv`, `symExtComp_pow` for `K^{T_Y}`, `R_s` and `𝒯(H)⁻¹`;
  `symExtComp_center_mul` (`V` acts on the center); `norm_symExtComp_le`, `norm_symExtComp_eq`
  and `symExtComp_le_symExtComp_iff` for the norm and Loewner bounds.
* `LAppCounts` (`[H12](1)`, `[H13](1)`): `symExt_ensemble` or `symExt_vector`, then
  `symExtComp_kronecker_siteSum` and `gaussT_Yt_sub_one` (`S = 𝒯(Yᵀ - I)`), and the measures
  `ν_ψ` of `LAppGaussRes` (`gaussT_inner`) for each `ψ z'`.

## Proof routes

* `symmetric_purification`: average `ρ̄ = (k!)⁻¹ ∑_σ ρ.submatrix π_σ π_σ` (`π_σ = sitePermEquiv σ`):
  `ρ̄ ⪰ 0`, `ρ̄` is invariant, and `Tr(O ρ̄) = Tr(O ρ)` for invariant `O` (reindex the trace). Let
  `R = CFC.sqrt ρ̄` (`CFC.sqrt_mul_sqrt_self`); `R` is invariant by uniqueness of the square root
  (`CFC.sqrt_unique`: `R.submatrix π π ⪰ 0` squares to `ρ̄`). Put
  `Ψ z' (z, w) = R (z, w₁) (z', w₂)` with `(w₁, w₂) = tensorPowerProdEquiv ι ι k w`. Symmetry:
  `tensorPowerProdEquiv` turns `permEquiv σ` on the pairs into `permEquiv σ` on both legs
  (induction on `k`, QIT `tensorPowerEquiv_permEquiv`). The sum is
  `∑_{(z', x')} (Rᴴ O R) (z', x') (z', x') = Tr(O R Rᴴ) = Tr(O ρ̄)` after reindexing the sum over `w`
  by `tensorPowerProdEquiv`.
* `symExt_ensemble`: `ψ z' = F† Ψ z'` with `F = 1 ⊗ E`; `F F† Ψ z' = Ψ z'` since each `Ψ z' (z, ·)`
  is symmetric (`ICO.MHSymmetric.occupationEmbedding_projection`, QIT `symmetricProjectionMatrix`
  fixes `symmetricSubspace`), so `⟨Ψ, (O ⊗ 1) Ψ⟩ = ⟨ψ, C(O) ψ⟩`. `symExt_vector`: `ρ = |ξ⟩⟨ξ|`
  (`Matrix.vecMulVec`). `symExt_density`: `ω = ∑_{z'} |ψ z'⟩⟨ψ z'|`; `O = 1` gives the trace.
* `symExtComp_eq_zero_iff`: `symExt_vector` with `O = Aᴴ A` (invariant) and
  `symExtComp_mul_of_left`: `⟨ξ, Aᴴ A ξ⟩ = ∑ ‖C(A) ψ z'‖² = 0` for every `ξ`.
* `posSemidef_symExtComp_iff`: `←` is `symExtComp_posSemidef`; `→`: hermiticity from
  `isHermitian_symExtComp_iff`, then `⟨ξ, A ξ⟩ = ∑ ⟨ψ z', C(A) ψ z'⟩ ≥ 0` (`symExt_vector`,
  `Matrix.posSemidef_iff_dotProduct_mulVec`).
* `norm_symExtComp_le`: `Matrix.l2_opNorm_mul` twice; `‖F‖ ≤ 1` from `F†F = 1`
  (`Matrix.l2_opNorm_conjTranspose_mul_self`); `‖pairLift A‖ ≤ ‖A‖` (`pairLift A` is `A ⊗ 1`
  reindexed by the equivalence `pairSplit`, i.e. conjugated by a permutation matrix, and `A ⊗ 1` is
  block diagonal with blocks `A`: bound `‖(A ⊗ 1) v‖` blockwise with `Matrix.l2_opNorm_mulVec`).
  `norm_symExtComp_eq`: `≥` from `symExt_vector` with `O = Aᴴ A` and `O = 1`:
  `‖A ξ‖² = ∑ ‖C(A) ψ z'‖² ≤ ‖C(A)‖² ∑ ‖ψ z'‖² = ‖C(A)‖² ‖ξ‖²` (`symExtComp_mul_of_left`).
* `legLift_siteSum`: entrywise; `tensorPowerEquiv k w s = (tensorPowerEquiv k w₁ s,
  tensorPowerEquiv k w₂ s)` for `(w₁, w₂) = tensorPowerProdEquiv ι ι k w` (induction on `k`); "the
  pair words agree off `t` and their second legs agree at `t`" is "the first legs agree off `t` and
  the second legs agree".
-/

namespace Indefinite.LApp

open QIT
open scoped Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι] {k : ℕ}

/-! ### Auxiliary lemmas -/

namespace LAppSymExtAux

/-! #### Quadratic forms -/

/-- `Re ⟨w, w⟩ = ∑ |wᵢ|²`. -/
theorem re_star_dotProduct_self {n : Type*} [Fintype n] (w : n → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `⟨B u, w⟩ = ⟨u, B† w⟩`. -/
theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ)
    (u : n → ℂ) (w : m → ℂ) : star (B *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Bᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- Reindexing a quadratic form by an equivalence. -/
theorem quad_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n] (M : Matrix n n ℂ)
    (e : m ≃ n) (u : n → ℂ) :
    star (u ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (u ∘ e)) = star u ⬝ᵥ (M *ᵥ u) := by
  have hu : (u ∘ e) ∘ e.symm = u := by
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [Matrix.submatrix_mulVec_equiv, hu]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun j => star (u j) * (M *ᵥ u) j)

/-- The quadratic form of `M ⊗ 1` is the sum of the quadratic forms of `M` on the slices. -/
theorem quad_kronecker_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (u : m × n → ℂ) :
    star u ⬝ᵥ ((M ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ u) =
      ∑ y, star (fun x => u (x, y)) ⬝ᵥ (M *ᵥ fun x => u (x, y)) := by
  have h : ∀ x y, ((M ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ u) (x, y) = (M *ᵥ fun x' => u (x', y)) x := by
    intro x y
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
    · intro y' _ hy'
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hy'), mul_zero, zero_mul]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [dotProduct, Pi.star_apply, h]

/-- `∑ⱼ ⟨R eⱼ, O R eⱼ⟩ = Tr(R† O R)`. -/
theorem sum_quad_columns {m n : Type*} [Fintype m] [Fintype n] (O : Matrix m m ℂ)
    (R : Matrix m n ℂ) :
    ∑ j, star (fun i => R i j) ⬝ᵥ (O *ᵥ fun i => R i j) = (Rᴴ * O * R).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `Tr(O |ξ⟩⟨ξ|) = ⟨ξ, O ξ⟩`. -/
theorem trace_mul_vecMulVec_star {m : Type*} [Fintype m] (O : Matrix m m ℂ) (ξ : m → ℂ) :
    (O * Matrix.vecMulVec ξ (star ξ)).trace = star ξ ⬝ᵥ (O *ᵥ ξ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Compressing a quadratic form by `F† (·) F` on a vector fixed by `F F†`. -/
theorem quad_compress {X Y : Type*} [Fintype X] [Fintype Y] (F : Matrix X Y ℂ)
    (P : Matrix X X ℂ) (v : X → ℂ) (hv : (F * Fᴴ) *ᵥ v = v) :
    star (Fᴴ *ᵥ v) ⬝ᵥ ((Fᴴ * P * F) *ᵥ (Fᴴ *ᵥ v)) = star v ⬝ᵥ (P *ᵥ v) := by
  have hv' : F *ᵥ (Fᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hv]
  have h1 : ∀ u : Y → ℂ, (Fᴴ * P * F) *ᵥ u = Fᴴ *ᵥ (P *ᵥ (F *ᵥ u)) := fun u => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, ← star_mulVec_dotProduct F, hv']

/-- `((1 ⊗ P) v) (z, p) = (P v(z, ·)) p`. -/
theorem one_kronecker_mulVec {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X]
    (P : Matrix X X ℂ) (v : W × X → ℂ) (z : W) (p : X) :
    (((1 : Matrix W W ℂ) ⊗ₖ P) *ᵥ v) (z, p) = (P *ᵥ fun x => v (z, x)) p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    simp only [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hy), zero_mul,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-! #### The symmetric subspace and the range of `F = 1 ⊗ E` -/

/-- `1 ⊗ Π_sym` fixes the vectors whose slices are symmetric. -/
theorem oneKron_symProj_mulVec (v : Z × TensorPower (ι × ι) k → ℂ)
    (hv : ∀ z, (fun w => v (z, w)) ∈ symmetricSubspace (a := ι × ι) k) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := ι × ι) k) *ᵥ v = v := by
  ext ⟨z, p⟩
  rw [one_kronecker_mulVec,
    (mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self k _).1 (hv z)]

/-- `F F†` fixes the vectors whose slices are symmetric. -/
theorem range_mulVec_eq (v : Z × TensorPower (ι × ι) k → ℂ)
    (hv : ∀ z, (fun w => v (z, w)) ∈ symmetricSubspace (a := ι × ι) k) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ) *ᵥ v =
      v := by
  rw [LAppSymExtAAux.oneKronE_proj, oneKron_symProj_mulVec v hv]

/-! #### The average over the permutations and its square root -/

/-- The average `ρ̄ = (k!)⁻¹ ∑_σ π_σ ρ π_σ†` of `ρ` over the permutations of the sites. -/
def permAvg (ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ :=
  ((Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin k),
      ρ.submatrix (sitePermEquiv (Z := Z) (ι := ι) σ) (sitePermEquiv (Z := Z) (ι := ι) σ)

theorem permAvg_posSemidef {ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hρ : ρ.PosSemidef) : (permAvg ρ).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((Fintype.card (Equiv.Perm (Fin k)) : ℂ))⁻¹ := by
    have h : ((Fintype.card (Equiv.Perm (Fin k)) : ℂ))⁻¹ =
        (((Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [h]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  unfold permAvg
  exact Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun σ _ => hρ.submatrix _) hc

theorem permAvg_invariant (ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    SitePermInvariant (permAvg ρ) := by
  refine sitePermInvariant_iff.2 fun τ z x z' x' => ?_
  simp only [permAvg, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    sitePermEquiv_apply, ← LAppSymExtAAux.permEquiv_mul_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

/-- `Tr(O ρ̄) = Tr(O ρ)` for invariant `O`. -/
theorem trace_mul_permAvg {O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hO : SitePermInvariant O) (ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    (O * permAvg ρ).trace = (O * ρ).trace := by
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      (O * ρ.submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
        (sitePermEquiv (Z := Z) (ι := ι) σ)).trace = (O * ρ).trace := by
    intro σ
    calc (O * ρ.submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
          (sitePermEquiv (Z := Z) (ι := ι) σ)).trace
        = (O.submatrix (sitePermEquiv (Z := Z) (ι := ι) σ) (sitePermEquiv (Z := Z) (ι := ι) σ) *
            ρ.submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
              (sitePermEquiv (Z := Z) (ι := ι) σ)).trace := by
          rw [hO σ]
      _ = ((O * ρ).submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
            (sitePermEquiv (Z := Z) (ι := ι) σ)).trace := by
          rw [Matrix.submatrix_mul_equiv]
      _ = (O * ρ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp (sitePermEquiv (Z := Z) (ι := ι) σ) (fun i => (O * ρ) i i)
  have hcard : ((Fintype.card (Equiv.Perm (Fin k)) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [permAvg, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- An invariant state has an invariant positive square root. -/
theorem exists_sqrt_invariant {ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hρ : ρ.PosSemidef) (hinv : SitePermInvariant ρ) :
    ∃ R : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ,
      R.PosSemidef ∧ R * R = ρ ∧ SitePermInvariant R := by
  refine ⟨psdSqrt ρ, psdSqrt_pos ρ, psdSqrt_mul_self_of_posSemidef hρ, fun σ => ?_⟩
  have hSpos : ((psdSqrt ρ).submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
      (sitePermEquiv (Z := Z) (ι := ι) σ)).PosSemidef :=
    (psdSqrt_pos ρ).submatrix _
  have hSsq : (psdSqrt ρ).submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
        (sitePermEquiv (Z := Z) (ι := ι) σ) *
      (psdSqrt ρ).submatrix (sitePermEquiv (Z := Z) (ι := ι) σ)
        (sitePermEquiv (Z := Z) (ι := ι) σ) = ρ := by
    rw [Matrix.submatrix_mul_equiv, psdSqrt_mul_self_of_posSemidef hρ, hinv σ]
  exact (CFC.sqrt_unique hSsq hSpos.nonneg).symm

/-! #### The purification vectors -/

/-- The purification vectors `Ψ z' (z, w) = R (z, w₁) (z', w₂)`. -/
def purif (R : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) (z' : Z) :
    Z × TensorPower (ι × ι) k → ℂ :=
  (fun q : (Z × TensorPower ι k) × TensorPower ι k => R q.1 (z', q.2)) ∘ pairSplit Z ι k

theorem purif_mem {R : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hR : SitePermInvariant R) (z' z : Z) :
    (fun w => purif R z' (z, w)) ∈ symmetricSubspace (a := ι × ι) k := by
  rw [mem_symmetric]
  intro σ
  funext w
  simp only [purif, Function.comp_apply, pairSplit_apply,
    LAppSymExtAAux.tensorPowerProdEquiv_permEquiv]
  exact hR.apply σ z _ z' _

theorem purif_sum (R O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    ∑ z', star (purif R z') ⬝ᵥ (pairLift O *ᵥ purif R z') = (Rᴴ * O * R).trace := by
  rw [← sum_quad_columns, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [purif, pairLift, quad_submatrix_equiv]
  exact quad_kronecker_one O _

/-! #### One-body operators on the first legs -/

theorem siteOp_kronecker_one_apply (G : Matrix ι ι ℂ) (t : Fin k)
    (w w' : TensorPower (ι × ι) k) (a b a' b' : TensorPower ι k)
    (hw : ∀ s, tensorPowerEquiv k w s = (tensorPowerEquiv k a s, tensorPowerEquiv k b s))
    (hw' : ∀ s, tensorPowerEquiv k w' s = (tensorPowerEquiv k a' s, tensorPowerEquiv k b' s)) :
    siteOp k t (G ⊗ₖ (1 : Matrix ι ι ℂ)) w w' =
      siteOp k t G a a' * (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) b b' := by
  have hiff : ∀ s, (tensorPowerEquiv k w s = tensorPowerEquiv k w' s ↔
      tensorPowerEquiv k a s = tensorPowerEquiv k a' s ∧
        tensorPowerEquiv k b s = tensorPowerEquiv k b' s) := fun s => by
    rw [hw s, hw' s, Prod.mk.injEq]
  rw [siteOp_apply, siteOp_apply, hw t, hw' t, Matrix.kronecker_apply]
  by_cases hb : b = b'
  · subst hb
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
    by_cases ha : ∀ s, s ≠ t → tensorPowerEquiv k a s = tensorPowerEquiv k a' s
    · have hc : ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s :=
        fun s hs => (hiff s).2 ⟨ha s hs, rfl⟩
      rw [if_pos hc, if_pos ha]
    · have hc : ¬ ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s :=
        fun h => ha fun s hs => ((hiff s).1 (h s hs)).1
      rw [if_neg hc, if_neg ha]
  · rw [Matrix.one_apply_ne hb, mul_zero]
    by_cases hc : ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s
    · have hne : tensorPowerEquiv k b t ≠ tensorPowerEquiv k b' t := fun heq =>
        hb ((tensorPowerEquiv (a := ι) k).injective (funext fun s => by
          by_cases hs : s = t
          · rw [hs]; exact heq
          · exact ((hiff s).1 (hc s hs)).2))
      rw [if_pos hc, Matrix.one_apply_ne hne, mul_zero]
    · rw [if_neg hc]

end LAppSymExtAux

/-! ### E11: the symmetric purification -/

/-- **Symmetric purification** (plan E11, `symmetric_purification`; master plan X9). Let `ρ ⪰ 0` on
`ℂ^Z ⊗ (ℂ^ι)^{⊗k}`. There are vectors `Ψ z'` (`z' : Z`, the center of the purifying system) on
`ℂ^Z ⊗ (ℂ^ι ⊗ ℂ^ι)^{⊗k}`, symmetric under the permutations of the pairs, such that
`∑_{z'} ⟨Ψ z', (O ⊗ 1) Ψ z'⟩ = Tr(O ρ)` for every operator `O` invariant under the permutations of
the sites: the tests act on the first legs. The family is the purification `(√ρ̄ ⊗ I)|Φ⟩` of the
average `ρ̄` of `ρ` over the permutations, sliced along the center of the purifying system. -/
theorem symmetric_purification (ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ)
    (hρ : ρ.PosSemidef) :
    ∃ Ψ : Z → Z × TensorPower (ι × ι) k → ℂ,
      (∀ z' z, (fun w => Ψ z' (z, w)) ∈ symmetricSubspace (a := ι × ι) k) ∧
        ∀ O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ, SitePermInvariant O →
          ∑ z', star (Ψ z') ⬝ᵥ (pairLift O *ᵥ Ψ z') = (O * ρ).trace := by
  obtain ⟨R, hRpsd, hRR, hRinv⟩ :=
    LAppSymExtAux.exists_sqrt_invariant (LAppSymExtAux.permAvg_posSemidef hρ)
      (LAppSymExtAux.permAvg_invariant ρ)
  refine ⟨LAppSymExtAux.purif R, fun z' z => LAppSymExtAux.purif_mem hRinv z' z,
    fun O hO => ?_⟩
  rw [LAppSymExtAux.purif_sum, hRpsd.isHermitian.eq, Matrix.trace_mul_cycle, hRR,
    Matrix.trace_mul_comm, LAppSymExtAux.trace_mul_permAvg hO]

/-- **The symmetric extension in the occupation basis**: for `ρ ⪰ 0` there are vectors `ψ z'` on
`ℂ^Z ⊗ Sym^k(ℂ^ι ⊗ ℂ^ι)` with `Tr(O ρ) = ∑_{z'} ⟨ψ z', C(O) ψ z'⟩` for every invariant `O`
(`C = symExtComp`). This is the form used with the Gaussian resolution (`[L18](1)`, `[H12](1)`). -/
theorem symExt_ensemble (ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ)
    (hρ : ρ.PosSemidef) :
    ∃ ψ : Z → Z × TensorPowerProfile (ι × ι) k → ℂ,
      ∀ O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ, SitePermInvariant O →
        (O * ρ).trace = ∑ z', star (ψ z') ⬝ᵥ (symExtComp O *ᵥ ψ z') := by
  obtain ⟨Ψ, hsym, hΨ⟩ := symmetric_purification ρ hρ
  refine ⟨fun z' =>
      ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ *ᵥ Ψ z',
    fun O hO => ?_⟩
  rw [← hΨ O hO]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [symExtComp_eq]
  exact (LAppSymExtAux.quad_compress _ _ _
    (LAppSymExtAux.range_mulVec_eq (Ψ z') (hsym z'))).symm

/-- Vector form: `⟨ξ, O ξ⟩ = ∑_{z'} ⟨ψ z', C(O) ψ z'⟩` for every invariant `O`. -/
theorem symExt_vector (ξ : Z × TensorPower ι k → ℂ) :
    ∃ ψ : Z → Z × TensorPowerProfile (ι × ι) k → ℂ,
      ∀ O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ, SitePermInvariant O →
        star ξ ⬝ᵥ (O *ᵥ ξ) = ∑ z', star (ψ z') ⬝ᵥ (symExtComp O *ᵥ ψ z') := by
  obtain ⟨ψ, hψ⟩ := symExt_ensemble (Matrix.vecMulVec ξ (star ξ))
    (Matrix.posSemidef_vecMulVec_self_star ξ)
  exact ⟨ψ, fun O hO => by rw [← LAppSymExtAux.trace_mul_vecMulVec_star, hψ O hO]⟩

/-- Density form: a state `ω ⪰ 0` on the symmetric extension with `Tr ω = Tr ρ` and
`Tr(O ρ) = Tr(C(O) ω)` for every invariant `O`. -/
theorem symExt_density (ρ : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ)
    (hρ : ρ.PosSemidef) :
    ∃ ω : Matrix (Z × TensorPowerProfile (ι × ι) k) (Z × TensorPowerProfile (ι × ι) k) ℂ,
      ω.PosSemidef ∧ ω.trace = ρ.trace ∧
        ∀ O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ, SitePermInvariant O →
          (O * ρ).trace = (symExtComp O * ω).trace := by
  obtain ⟨ψ, hψ⟩ := symExt_ensemble ρ hρ
  have key : ∀ O : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ, SitePermInvariant O →
      (O * ρ).trace =
        (symExtComp O * ∑ z', Matrix.vecMulVec (ψ z') (star (ψ z'))).trace := by
    intro O hO
    rw [hψ O hO, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun z' _ =>
      (LAppSymExtAux.trace_mul_vecMulVec_star _ _).symm
  refine ⟨∑ z', Matrix.vecMulVec (ψ z') (star (ψ z')),
    Matrix.posSemidef_sum _ fun z' _ => Matrix.posSemidef_vecMulVec_self_star (ψ z'), ?_, key⟩
  have h1 := key 1 SitePermInvariant.one
  rw [Matrix.one_mul, symExtComp_one, Matrix.one_mul] at h1
  exact h1.symm

/-! ### Transfer from the symmetric extension -/

section Transfer

variable {A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}

/-- **Faithfulness**: an invariant operator with zero compression is zero. -/
theorem symExtComp_eq_zero_iff (hA : SitePermInvariant A) : symExtComp A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, symExtComp_zero]⟩
  obtain ⟨ψ, hψ⟩ := symExt_ensemble (1 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ)
    Matrix.PosSemidef.one
  have h1 := hψ (Aᴴ * A) (hA.conjTranspose.mul hA)
  rw [symExtComp_mul_of_left hA.conjTranspose, h, Matrix.mul_zero] at h1
  simp only [Matrix.zero_mulVec, dotProduct_zero, Finset.sum_const_zero, Matrix.mul_one] at h1
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1

theorem symExtComp_inj (hA : SitePermInvariant A) (hB : SitePermInvariant B) :
    symExtComp A = symExtComp B ↔ A = B := by
  rw [← sub_eq_zero, ← symExtComp_sub, symExtComp_eq_zero_iff (hA.sub hB), sub_eq_zero]

theorem isHermitian_symExtComp_iff (hA : SitePermInvariant A) :
    (symExtComp A).IsHermitian ↔ A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian, ← symExtComp_conjTranspose,
    symExtComp_inj hA.conjTranspose hA]

/-- **Transfer of positivity** (FL8, FL12): an invariant operator is positive semidefinite iff its
compression to the symmetric extension is. -/
theorem posSemidef_symExtComp_iff (hA : SitePermInvariant A) :
    (symExtComp A).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h => ?_, symExtComp_posSemidef⟩
  have hH : A.IsHermitian := (isHermitian_symExtComp_iff hA).1 h.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun ξ => ?_
  obtain ⟨ψ, hψ⟩ := symExt_vector ξ
  rw [hψ A hA]
  exact Finset.sum_nonneg fun z' _ => h.dotProduct_mulVec_nonneg (ψ z')

theorem symExtComp_nonneg_iff (hA : SitePermInvariant A) : 0 ≤ symExtComp A ↔ 0 ≤ A := by
  rw [Matrix.nonneg_iff_posSemidef, Matrix.nonneg_iff_posSemidef, posSemidef_symExtComp_iff hA]

/-- **Transfer of Loewner inequalities** between invariant operators. -/
theorem symExtComp_le_symExtComp_iff (hA : SitePermInvariant A) (hB : SitePermInvariant B) :
    symExtComp A ≤ symExtComp B ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, ← symExtComp_sub, posSemidef_symExtComp_iff (hB.sub hA)]

end Transfer

open scoped Matrix.Norms.L2Operator in
/-- **The compression is a contraction** for the operator norm (no invariance needed):
`‖C(A)‖ ≤ ‖A‖` (used for `‖R_s - 𝒯(H)⁻¹‖ ≤ λ`, `[L18](2)`). -/
theorem norm_symExtComp_le (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    ‖symExtComp A‖ ≤ ‖A‖ := by
  have hF : ‖((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)‖ ≤ 1 :=
    TC.norm_le_one_of_isometry LAppSymExtAAux.oneKronE_gram
  have hFH :
      ‖((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hF
  have hP : ‖pairLift A‖ ≤ ‖A‖ := by
    rw [pairLift]
    exact (TC.norm_submatrix_le _ (pairSplit Z ι k).injective (pairSplit Z ι k).injective).trans
      (TC.norm_kronecker_one_le A)
  rw [symExtComp_eq]
  calc _ ≤ ‖((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ‖ *
          ‖pairLift A‖ *
          ‖((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 :=
        mul_le_mul (mul_le_mul hFH hP (norm_nonneg _) zero_le_one) hF (norm_nonneg _)
          (by positivity)
    _ = ‖A‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **On invariant operators the compression is isometric**: `‖C(A)‖ = ‖A‖`. So operator-norm
bounds for invariant operators can be proved on the symmetric extension. -/
theorem norm_symExtComp_eq {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) : ‖symExtComp A‖ = ‖A‖ := by
  refine le_antisymm (norm_symExtComp_le A)
    (TC.norm_le_of_sum_norm_sq_le (norm_nonneg _) fun ξ => ?_)
  obtain ⟨ψ, hψ⟩ := symExt_vector ξ
  have e1 : ∑ i, ‖(A *ᵥ ξ) i‖ ^ 2 = ∑ z', ∑ p, ‖(symExtComp A *ᵥ ψ z') p‖ ^ 2 := by
    rw [TC.sum_norm_sq_mulVec_eq, hψ _ (hA.conjTranspose.mul hA), Complex.re_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [TC.sum_norm_sq_mulVec_eq, symExtComp_mul_of_left hA.conjTranspose,
      symExtComp_conjTranspose]
  have e2 : ∑ j, ‖ξ j‖ ^ 2 = ∑ z', ∑ p, ‖ψ z' p‖ ^ 2 := by
    have h1 := hψ 1 SitePermInvariant.one
    simp only [symExtComp_one, Matrix.one_mulVec] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.re_sum, LAppSymExtAux.re_star_dotProduct_self] at h2
    exact h2
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun z' _ => TC.sum_norm_sq_mulVec_le _ _

/-! ### One-body operators on the first legs -/

/-- `G` on the first leg of every pair: `(∑ₜ G_t) ⊗ 1 = ∑ₜ (G ⊗ 1)_t` on `(ℂ^ι ⊗ ℂ^ι)^{⊗k}`. -/
theorem legLift_siteSum (G : Matrix ι ι ℂ) :
    legLift (siteSum k G) = siteSum k (G ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  ext w w'
  simp only [legLift_apply, siteSum, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (LAppSymExtAux.siteOp_kronecker_one_apply G t w w' _ _ _ _
    (LAppSymExtAAux.tensorPowerEquiv_prodEquiv k w)
    (LAppSymExtAAux.tensorPowerEquiv_prodEquiv k w')).symm

omit [Fintype Z] [DecidableEq Z] in
theorem pairLift_kronecker_siteSum (M : Matrix Z Z ℂ) (G : Matrix ι ι ℂ) :
    pairLift (M ⊗ₖ siteSum k G) = M ⊗ₖ siteSum k (G ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  rw [pairLift_kronecker, legLift_siteSum]

theorem symLegComp_siteSum (G : Matrix ι ι ℂ) :
    symLegComp (siteSum k G) =
      (ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ *
          siteSum k (G ⊗ₖ (1 : Matrix ι ι ℂ)) *
        ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k := by
  rw [symLegComp, legLift_siteSum]

/-- **Compression of one-body operators** (`[L16](4)`, `[H13](1)`):
`C(M ⊗ ∑ₜ G_t) = M ⊗ dΓ(G ⊗ 1)` with `dΓ(G ⊗ 1) = E† (∑ₜ (G ⊗ 1)_t) E`. The right factor is
`symOneBody k (G ⊗ₖ 1)` of `LAppGaussMomentsA` (by `rfl`); for the Bell sums
`h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ ∑ₜ (|i⟩⟨j|)_t` this gives `symBellSum k` of `LAppGaussMoments`. -/
theorem symExtComp_kronecker_siteSum (M : Matrix Z Z ℂ) (G : Matrix ι ι ℂ) :
    symExtComp (M ⊗ₖ siteSum k G) =
      M ⊗ₖ ((ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ *
          siteSum k (G ⊗ₖ (1 : Matrix ι ι ℂ)) *
        ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) := by
  rw [symExtComp_kronecker, symLegComp_siteSum]

end

end Indefinite.LApp
