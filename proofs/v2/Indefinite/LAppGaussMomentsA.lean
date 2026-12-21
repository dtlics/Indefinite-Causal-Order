import Indefinite.LAppGaussRes
import ICO.C6BosonicCCR

/-!
# Bosonic moments of the Gaussian compression, part A: second quantization and Wick calculus

First part of the Tier C module `LAppGaussMoments` (sub-project X7). Consumers import
`Indefinite.LAppGaussMoments`, which imports this file and states the moment table `eq:moments`
(the matrices `D = gg†`, `Y = gg†/h` and the Bell sums `S`, `S^{T_center}`).

**Paper.** Appendix D (`weights.tex`), subsection `app:gaussian-moments`: "in the bosonic
occupation basis, Gaussian integration sends monomials to annihilations followed by creations.
For example `𝒯(Y)_{ij} = h⁻¹ ∑_α a_{iα} a†_{jα}`. Commuting the middle two factors in the second
moment gives the last column." Here this is made precise for the scalar compression `gaussTs`
of `LAppGaussResA`:
* the lowering identity `a_x q_{k+1}(g) = g_x q_k(g)` (`gaussQ_lower`), hence
  `𝒯_k(g_x ḡ_y F) = a_x 𝒯_{k+1}(F) a_y†` (`gaussTs_lower`) and the plan's `T_linear`
  `𝒯(g_x ḡ_y) = a_x a_y†` (`gaussTs_linear`);
* the canonical commutation relation `a_x a_y† = δ_{xy} + a_y† a_x` (ICO
  `C6BosonicCCR.canonical_commutator`), with `a_y† a_x` identified with the compression of the
  one-body operator `∑ₜ (|y⟩⟨x|)_t` (`creator_conjTranspose_mul_creator`);
* the resulting first and second moments of quadratic forms `⟨g, A g⟩`
  (`gaussTs_gaussQuad`, `gaussTs_gaussQuad_mul`).

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppGaussMoments` (`T_linear`; the right-hand sides "`∑ t, unit i j at v t`",
  "`∑ i, Hᵀ at i`" are the one-body operators `symOneBody` below);
* steps (3), (4) and (6) of the proof of `[L16]` (Part 2.B), `[H21](7)`, `[H24](4)`;
* Part 3, external result E3 (ICO `C6BosonicCCR.canonical_commutator`, `same_mode_CCR`).

Tier C outline: Part 5.6 (row `LAppGaussMoments`) and Part 6, row X7 ("CCR identities
from ICO").

## Conventions

* `ι` indexes the Gaussian coordinates, `g : ι → ℂ` has law `cgaussPi ι`; `Sym^k(ℂ^ι)` is used in
  the normalized occupation basis `TensorPowerProfile ι k` (as in `LAppGaussResA`).
* `E = ICO.MHSymmetric.occupationEmbedding k` (columns: the normalized symmetric vectors of QIT,
  `E†E = 1`, `EE† = Π_sym`).
* Bosonic operators are ICO's: `a_y† = ICO.C6BosonicCCR.creator k y : Sym^k → Sym^{k+1}` (entry
  `√(n_y + 1)` from `n` to `n + e_y`), and `a_x = (creator k x)ᴴ : Sym^{k+1} → Sym^k`. So on
  `Sym^k` the products are `a_x a_y† = (creator k x)ᴴ * creator k y` and, for `k = k' + 1`,
  `a_y† a_x = creator k' y * (creator k' x)ᴴ`.
* `tpSite k t A` is `A` on the factor `t` of `(ℂ^ι)^{⊗k}` in QIT's coordinates
  (`QIT.tensorPowerEquiv k : TensorPower ι k ≃ (Fin k → ι)`); `tpOneBody k A = ∑ₜ A_t`;
  `symOneBody k A = E† (∑ₜ A_t) E` is its compression to `Sym^k`, the second quantization
  `dΓ(A) = ∑_{x,y} A_{xy} a_x† a_y`.
* `gaussQuad A g = ⟨g, A g⟩ = star g ⬝ᵥ (A *ᵥ g)`.
* `conj` is `starRingEnd ℂ`.

## Main statements

* `creator_conjTranspose_mul_creator` : `a_x a_y† = δ_{xy} + dΓ(|y⟩⟨x|)` on `Sym^k`, every `k`
  (the bridge between ICO's creators and the tensor-power one-body operators);
  `creator_mul_creator_conjTranspose` : `a_y† a_x = dΓ(|y⟩⟨x|)` on `Sym^{k+1}`;
  `symOneBody_single_self` : the mode number operator `dΓ(|x⟩⟨x|) = diag(n_x)`.
* `tpOneBody_mul_occupationEmbedding` : `(∑ₜ A_t) E = E dΓ(A)` (the symmetric subspace is
  invariant); `symOneBody_conj_unitary` : `W_sym dΓ(A) W_sym† = dΓ(W A W†)`.
* `gaussQ_lower`, `gaussTs_lower`, `gaussTs_linear` (plan: `T_linear`), `gaussTs_mul_conj`.
* `gaussTs_gaussQuad` : `𝒯(⟨g, A g⟩) = Tr(A) I + dΓ(A)`;
  `gaussTs_gaussQuad_mul` (Wick) : `𝒯(⟨g,Ag⟩⟨g,Bg⟩) = 𝒯(⟨g,Ag⟩) 𝒯(⟨g,Bg⟩) + 𝒯(⟨g,BAg⟩)`.

## Suggested proof routes

* `creator_conjTranspose_mul_creator`: `creator k v = E† creationWord k v E` with
  `creationWord k v = √(k+1) Π_{k+1} prepend(v) Π_k` (ICO `creationOccupation`,
  `MHSymmetric.creationWord`), so `a_x a_y† = (k+1) E† prepend(e_x)† Π_{k+1} prepend(e_y) E`; for a
  symmetric `ψ`, `(k+1) (⟨x| ⊗ 1) Π_{k+1} (|y⟩ ⊗ ψ) = δ_{xy} ψ + ∑ₜ (|y⟩⟨x|)_t ψ` (average over the
  insertion position). Alternatively compare entries: both sides vanish unless
  `m = n - e_x + e_y`, and the class cardinalities give `√(n_x (n_y + 1))`
  (`ICO.MHOccupationCounts.increment_class_card_ratio`).
* `gaussQ_lower`: entrywise from `creationOccupation_basis_entry` and
  `(n + e_x)! = (n_x + 1) n!` (`ICO.MHOccupationCounts.increment_factorial_product`).
* `gaussTs_lower`: the matrix products collapse to single terms (each column of a creator has one
  nonzero entry), then `integral_const_mul` and `gaussQ_lower`; no integrability is needed.
* `gaussTs_gaussQuad_mul`: expand, `gaussTs_lower` with `F = g_w ḡ_z`, `gaussTs_linear` at level
  `k + 1`, `canonical_commutator` at level `k`, regroup.
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One-body operators on the tensor power and their second quantization -/

/-- `A` acting on the factor `t` of `(ℂ^ι)^{⊗k}` and as the identity on the other factors, in
QIT's coordinates `TensorPower ι k ≃ (Fin k → ι)` (`QIT.tensorPowerEquiv`): the entry at
`(w, w')` is `A (w t) (w' t)` if `w` and `w'` agree off `t`, and `0` otherwise. -/
def tpSite (k : ℕ) (t : Fin k) (A : Matrix ι ι ℂ) :
    Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ :=
  Matrix.of fun w w' =>
    if ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s then
      A (tensorPowerEquiv k w t) (tensorPowerEquiv k w' t)
    else 0

omit [Fintype ι] in
theorem tpSite_apply (k : ℕ) (t : Fin k) (A : Matrix ι ι ℂ) (w w' : QIT.TensorPower ι k) :
    tpSite k t A w w' =
      if ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s then
        A (tensorPowerEquiv k w t) (tensorPowerEquiv k w' t)
      else 0 :=
  rfl

/-- The one-body operator `∑ₜ A_t` on `(ℂ^ι)^{⊗k}` ("`A` at every site"; zero for `k = 0`). -/
def tpOneBody (k : ℕ) (A : Matrix ι ι ℂ) : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ :=
  ∑ t : Fin k, tpSite k t A

/-- **Second quantization** `dΓ(A) = ∑_{x,y} A_{xy} a_x† a_y` on `Sym^k(ℂ^ι)` in the normalized
occupation basis, defined as the compression `E† (∑ₜ A_t) E` of the one-body operator
(`E = ICO.MHSymmetric.occupationEmbedding k`). For pairs `ι = c × c` and `A = |i⟩⟨j| ⊗ 1` this is
the plan's `∑ t, unit i j at v t` (`[H21](7)`), for `A = Hᵀ ⊗ 1` its `∑ i, Hᵀ at i`
(`[H24](4)`). -/
def symOneBody (k : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ :=
  (ICO.MHSymmetric.occupationEmbedding (a := ι) k)ᴴ * tpOneBody k A *
    ICO.MHSymmetric.occupationEmbedding (a := ι) k

/-! ### Elementary properties -/

theorem tpSite_one (k : ℕ) (t : Fin k) : tpSite k t (1 : Matrix ι ι ℂ) = 1 := by
  ext w w'
  rw [tpSite_apply]
  by_cases h : w = w'
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    split_ifs with hs
    · apply Matrix.one_apply_ne
      intro ht
      apply h
      apply (tensorPowerEquiv (a := ι) k).injective
      funext s
      by_cases hst : s = t
      · subst hst
        exact ht
      · exact hs s hst
    · rfl

theorem tpSite_zero (k : ℕ) (t : Fin k) : tpSite k t (0 : Matrix ι ι ℂ) = 0 := by
  ext w w'
  rw [tpSite_apply]
  simp

theorem tpSite_add (k : ℕ) (t : Fin k) (A B : Matrix ι ι ℂ) :
    tpSite k t (A + B) = tpSite k t A + tpSite k t B := by
  ext w w'
  rw [Matrix.add_apply, tpSite_apply, tpSite_apply, tpSite_apply]
  split_ifs <;> simp

theorem tpSite_smul (k : ℕ) (t : Fin k) (a : ℂ) (A : Matrix ι ι ℂ) :
    tpSite k t (a • A) = a • tpSite k t A := by
  ext w w'
  rw [Matrix.smul_apply, tpSite_apply, tpSite_apply]
  split_ifs <;> simp

theorem tpSite_conjTranspose (k : ℕ) (t : Fin k) (A : Matrix ι ι ℂ) :
    (tpSite k t A)ᴴ = tpSite k t Aᴴ := by
  ext w w'
  rw [Matrix.conjTranspose_apply, tpSite_apply, tpSite_apply, Matrix.conjTranspose_apply]
  have hiff : (∀ s, s ≠ t → tensorPowerEquiv k w' s = tensorPowerEquiv k w s) ↔
      (∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s) :=
    ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
  by_cases h : ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

/-- `∑ₜ 1 = k I`. -/
theorem tpOneBody_one (k : ℕ) : tpOneBody k (1 : Matrix ι ι ℂ) = (k : ℂ) • 1 := by
  rw [tpOneBody]
  simp only [tpSite_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

theorem tpOneBody_add (k : ℕ) (A B : Matrix ι ι ℂ) :
    tpOneBody k (A + B) = tpOneBody k A + tpOneBody k B := by
  simp only [tpOneBody, tpSite_add, Finset.sum_add_distrib]

theorem tpOneBody_smul (k : ℕ) (a : ℂ) (A : Matrix ι ι ℂ) :
    tpOneBody k (a • A) = a • tpOneBody k A := by
  simp only [tpOneBody, tpSite_smul, Finset.smul_sum]

theorem tpOneBody_conjTranspose (k : ℕ) (A : Matrix ι ι ℂ) :
    (tpOneBody k A)ᴴ = tpOneBody k Aᴴ := by
  simp only [tpOneBody, Matrix.conjTranspose_sum, tpSite_conjTranspose]

/-- The number operator: `dΓ(I) = k I` on `Sym^k`. -/
theorem symOneBody_one (k : ℕ) : symOneBody k (1 : Matrix ι ι ℂ) = (k : ℂ) • 1 := by
  rw [symOneBody, tpOneBody_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ICO.MHSymmetric.occupationEmbedding_gram]

theorem symOneBody_zero (k : ℕ) : symOneBody k (0 : Matrix ι ι ℂ) = 0 := by
  simp only [symOneBody, tpOneBody, tpSite_zero, Finset.sum_const_zero, Matrix.mul_zero,
    Matrix.zero_mul]

theorem symOneBody_add (k : ℕ) (A B : Matrix ι ι ℂ) :
    symOneBody k (A + B) = symOneBody k A + symOneBody k B := by
  rw [symOneBody, symOneBody, symOneBody, tpOneBody_add, Matrix.mul_add, Matrix.add_mul]

theorem symOneBody_smul (k : ℕ) (a : ℂ) (A : Matrix ι ι ℂ) :
    symOneBody k (a • A) = a • symOneBody k A := by
  rw [symOneBody, symOneBody, tpOneBody_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem symOneBody_sub (k : ℕ) (A B : Matrix ι ι ℂ) :
    symOneBody k (A - B) = symOneBody k A - symOneBody k B := by
  rw [eq_sub_iff_add_eq, ← symOneBody_add, sub_add_cancel]

theorem symOneBody_sum {α : Type*} (k : ℕ) (s : Finset α) (A : α → Matrix ι ι ℂ) :
    symOneBody k (∑ a ∈ s, A a) = ∑ a ∈ s, symOneBody k (A a) :=
  map_sum (AddMonoidHom.mk' (symOneBody (ι := ι) k) (symOneBody_add k)) A s

theorem symOneBody_conjTranspose (k : ℕ) (A : Matrix ι ι ℂ) :
    (symOneBody k A)ᴴ = symOneBody k Aᴴ := by
  rw [symOneBody, symOneBody, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, tpOneBody_conjTranspose, Matrix.mul_assoc]

theorem symOneBody_isHermitian {k : ℕ} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (symOneBody k A).IsHermitian := by
  rw [Matrix.IsHermitian, symOneBody_conjTranspose, hA.eq]

namespace LAppGaussMomentsAux

/-! #### Relabelling the tensor factors -/

omit [Fintype ι] in
/-- Relabelling the factors by `σ` moves the site `t` to `σ⁻¹ t`. -/
theorem tpSite_permEquiv (k : ℕ) (t : Fin k) (A : Matrix ι ι ℂ) (σ : Equiv.Perm (Fin k))
    (x y : QIT.TensorPower ι k) :
    tpSite k t A (permEquiv k σ x) (permEquiv k σ y) = tpSite k (σ⁻¹ t) A x y := by
  have hx : ∀ s, tensorPowerEquiv k (permEquiv k σ x) s = tensorPowerEquiv k x (σ⁻¹ s) :=
    fun s => by rw [tensorPowerEquiv_permEquiv]
  have hy : ∀ s, tensorPowerEquiv k (permEquiv k σ y) s = tensorPowerEquiv k y (σ⁻¹ s) :=
    fun s => by rw [tensorPowerEquiv_permEquiv]
  have hiff : (∀ s, s ≠ t → tensorPowerEquiv k (permEquiv k σ x) s =
        tensorPowerEquiv k (permEquiv k σ y) s) ↔
      (∀ s, s ≠ σ⁻¹ t → tensorPowerEquiv k x s = tensorPowerEquiv k y s) := by
    constructor
    · intro h s hs
      have e : σ⁻¹ (σ s) = s := by simp
      have h1 := h (σ s) (fun hc => hs (by rw [← hc, e]))
      rwa [hx, hy, e] at h1
    · intro h s hs
      rw [hx, hy]
      exact h (σ⁻¹ s) (fun hc => hs ((σ⁻¹ : Equiv.Perm (Fin k)).injective hc))
  rw [tpSite_apply, tpSite_apply, hx, hy]
  by_cases h : ∀ s, s ≠ σ⁻¹ t → tensorPowerEquiv k x s = tensorPowerEquiv k y s
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

/-- The one-body operator is invariant under relabelling the factors. -/
theorem tpOneBody_permEquiv (k : ℕ) (A : Matrix ι ι ℂ) (σ : Equiv.Perm (Fin k))
    (x y : QIT.TensorPower ι k) :
    tpOneBody k A (permEquiv k σ x) (permEquiv k σ y) = tpOneBody k A x y := by
  simp only [tpOneBody, Matrix.sum_apply, tpSite_permEquiv]
  exact Equiv.sum_comp σ⁻¹ (fun t => tpSite k t A x y)

/-- The columns of `E` are symmetric. -/
theorem occupationEmbedding_congr {k : ℕ} {w w' : QIT.TensorPower ι k}
    (h : tensorPowerTypeProfile k w = tensorPowerTypeProfile k w') (p : TensorPowerProfile ι k) :
    ICO.MHSymmetric.occupationEmbedding (a := ι) k w p =
      ICO.MHSymmetric.occupationEmbedding (a := ι) k w' p := by
  show tensorPowerProfileUnitVector p w = tensorPowerProfileUnitVector p w'
  rw [tensorPowerProfileUnitVector_apply, tensorPowerProfileUnitVector_apply]
  have hiff : w ∈ tensorPowerProfileClass p ↔ w' ∈ tensorPowerProfileClass p := by
    rw [mem_tensorPowerProfileClass, mem_tensorPowerProfileClass, h]
  by_cases hw : w ∈ tensorPowerProfileClass p
  · rw [if_pos hw, if_pos (hiff.mp hw)]
  · rw [if_neg hw, if_neg (mt hiff.mpr hw)]

theorem occupationEmbedding_permEquiv (k : ℕ) (σ : Equiv.Perm (Fin k))
    (w : QIT.TensorPower ι k) (p : TensorPowerProfile ι k) :
    ICO.MHSymmetric.occupationEmbedding (a := ι) k (permEquiv k σ w) p =
      ICO.MHSymmetric.occupationEmbedding (a := ι) k w p :=
  occupationEmbedding_congr (tensorPowerTypeProfile_eq_of_permEquiv k σ w) p

/-- Compressions by `E` do not see a relabelling of the factors. -/
theorem compress_relabel (k : ℕ) (σ : Equiv.Perm (Fin k))
    (M M' : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ)
    (h : ∀ x y, M (permEquiv k σ x) (permEquiv k σ y) = M' x y) :
    (ICO.MHSymmetric.occupationEmbedding (a := ι) k)ᴴ * M *
        ICO.MHSymmetric.occupationEmbedding (a := ι) k =
      (ICO.MHSymmetric.occupationEmbedding (a := ι) k)ᴴ * M' *
        ICO.MHSymmetric.occupationEmbedding (a := ι) k := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  conv_lhs => rw [← Equiv.sum_comp (permEquiv (a := ι) k σ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (permEquiv (a := ι) k σ)]
  simp only [occupationEmbedding_permEquiv, h]

/-- A matrix whose columns are symmetric is fixed by `Π_sym`. -/
theorem symmetricProjectionMatrix_mul_of_mem {n : ℕ} {β : Type*}
    (N : Matrix (QIT.TensorPower ι n) β ℂ)
    (hN : ∀ b, (fun w => N w b) ∈ symmetricSubspace (a := ι) n) :
    symmetricProjectionMatrix (a := ι) n * N = N := by
  ext w b
  have h := congrFun
    ((mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self n _).mp (hN b)) w
  rw [Matrix.mul_apply]
  simpa only [Matrix.mulVec, dotProduct] using h

/-! #### The first site of `(ℂ^ι)^{⊗(k+1)} = ℂ^ι ⊗ (ℂ^ι)^{⊗k}` -/

omit [DecidableEq ι] in
theorem sum_tensorPower_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : QIT.TensorPower ι (k + 1) → M) :
    ∑ o, f o = ∑ y : ι, ∑ v : QIT.TensorPower ι k, f (y, v) :=
  Fintype.sum_prod_type f

omit [Fintype ι] in
theorem tpSite_succ_zero_apply (k : ℕ) (A : Matrix ι ι ℂ) (y y' : ι)
    (v v' : QIT.TensorPower ι k) :
    tpSite (k + 1) 0 A ((y, v) : QIT.TensorPower ι (k + 1))
        ((y', v') : QIT.TensorPower ι (k + 1)) =
      if v = v' then A y y' else 0 := by
  rw [tpSite_apply, tensorPowerEquiv_succ_zero, tensorPowerEquiv_succ_zero]
  have hiff : (∀ s : Fin (k + 1), s ≠ 0 →
      tensorPowerEquiv (k + 1) ((y, v) : QIT.TensorPower ι (k + 1)) s =
        tensorPowerEquiv (k + 1) ((y', v') : QIT.TensorPower ι (k + 1)) s) ↔ v = v' := by
    constructor
    · intro h
      apply (tensorPowerEquiv (a := ι) k).injective
      funext i
      have h1 := h i.succ (Fin.succ_ne_zero i)
      rwa [tensorPowerEquiv_succ_succ, tensorPowerEquiv_succ_succ] at h1
    · rintro rfl s hs
      obtain ⟨i, rfl⟩ : ∃ i : Fin k, s = i.succ := by
        rcases Fin.eq_zero_or_eq_succ s with h0 | h1
        · exact absurd h0 hs
        · exact h1
      rw [tensorPowerEquiv_succ_succ, tensorPowerEquiv_succ_succ]
  by_cases h : v = v'
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

theorem tpSite_succ_zero_eq_kronecker (k : ℕ) (A : Matrix ι ι ℂ) :
    tpSite (k + 1) 0 A =
      (A ⊗ₖ (1 : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ) :
        Matrix (QIT.TensorPower ι (k + 1)) (QIT.TensorPower ι (k + 1)) ℂ) := by
  ext o o'
  obtain ⟨y, v⟩ := o
  obtain ⟨y', v'⟩ := o'
  rw [tpSite_succ_zero_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases h : v = v' <;> simp [h]

/-- `dΓ` on `Sym^0` vanishes. -/
theorem symOneBody_zero_level (A : Matrix ι ι ℂ) : symOneBody 0 A = 0 := by
  simp [symOneBody, tpOneBody]

/-- On `Sym^{k+1}`, `dΓ(A) = (k + 1) E† (A ⊗ 1) E`: every site gives the same compression. -/
theorem symOneBody_succ (k : ℕ) (A : Matrix ι ι ℂ) :
    symOneBody (k + 1) A =
      ((k + 1 : ℕ) : ℂ) • ((ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ *
        tpSite (k + 1) 0 A * ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1)) := by
  have h : ∀ t : Fin (k + 1),
      (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ * tpSite (k + 1) t A *
          ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) =
        (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ * tpSite (k + 1) 0 A *
          ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) := by
    intro t
    apply compress_relabel (k + 1) (Equiv.swap 0 t)
    intro x y
    rw [tpSite_permEquiv, Equiv.swap_inv, Equiv.swap_apply_right]
  have hsum : ∑ t : Fin (k + 1),
      (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ * tpSite (k + 1) t A *
          ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) =
      ∑ _t : Fin (k + 1),
        (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ * tpSite (k + 1) 0 A *
          ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) :=
    Finset.sum_congr rfl fun t _ => h t
  rw [symOneBody, tpOneBody, Matrix.mul_sum, Matrix.sum_mul, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

/-- `W^{⊗(k+1)} (A ⊗ 1) W^{⊗(k+1)†} = (W A W†) ⊗ 1`. -/
theorem unitaryTensorPower_conj_tpSite_zero (k : ℕ) (W : Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) :
    (unitaryTensorPowerMatrix W (k + 1) :
          Matrix (QIT.TensorPower ι (k + 1)) (QIT.TensorPower ι (k + 1)) ℂ) *
        tpSite (k + 1) 0 A *
        (unitaryTensorPowerMatrix W (k + 1) :
          Matrix (QIT.TensorPower ι (k + 1)) (QIT.TensorPower ι (k + 1)) ℂ)ᴴ =
      tpSite (k + 1) 0 ((W : Matrix ι ι ℂ) * A * (W : Matrix ι ι ℂ)ᴴ) := by
  rw [tpSite_succ_zero_eq_kronecker, tpSite_succ_zero_eq_kronecker]
  have hUk : (unitaryTensorPowerMatrix W k : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ) *
      (unitaryTensorPowerMatrix W k : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ)ᴴ =
        1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (unitaryTensorPowerMatrix W k).2.2
  have key : ((W : Matrix ι ι ℂ) ⊗ₖ
        (unitaryTensorPowerMatrix W k : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ)) *
      (A ⊗ₖ (1 : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ)) *
      ((W : Matrix ι ι ℂ) ⊗ₖ
        (unitaryTensorPowerMatrix W k : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ))ᴴ =
      ((W : Matrix ι ι ℂ) * A * (W : Matrix ι ι ℂ)ᴴ) ⊗ₖ
        (1 : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hUk]
  exact key

/-! #### `a_y† a_x = dΓ(|y⟩⟨x|)` on `Sym^{k+1}` -/

/-- The column `p` of `prepend(e_x)† E` is the slice `w ↦ E (x, w) p`. -/
theorem prepend_conjTranspose_mul_apply (k : ℕ) (x : ι) (w : QIT.TensorPower ι k)
    (p : TensorPowerProfile ι (k + 1)) :
    ((ICO.MHSymmetric.prepend k (ICO.MHCreationCovariance.basisVector x))ᴴ *
        ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1)) w p =
      ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1)
        ((x, w) : QIT.TensorPower ι (k + 1)) p := by
  rw [Matrix.mul_apply, sum_tensorPower_succ]
  simp only [Matrix.conjTranspose_apply, ICO.MHSymmetric.prepend,
    ICO.MHCreationCovariance.basisVector]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single w]
    · simp
    · intro v hv
      simp [hv]
  · intro y hy
    simp [hy]

/-- Contracting the first factor of a symmetric vector gives a symmetric vector:
`Π_k prepend(e_x)† E_{k+1} = prepend(e_x)† E_{k+1}`. -/
theorem symmetricProjection_mul_prepend (k : ℕ) (x : ι) :
    symmetricProjectionMatrix (a := ι) k *
        ((ICO.MHSymmetric.prepend k (ICO.MHCreationCovariance.basisVector x))ᴴ *
          ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1)) =
      (ICO.MHSymmetric.prepend k (ICO.MHCreationCovariance.basisVector x))ᴴ *
        ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) := by
  apply symmetricProjectionMatrix_mul_of_mem
  intro p
  rw [mem_symmetric]
  intro σ
  funext w
  simp only [Function.comp_apply, prepend_conjTranspose_mul_apply]
  apply occupationEmbedding_congr
  funext z
  rw [tensorPowerTypeProfile_succ, tensorPowerTypeProfile_succ, tensorPowerTypeProfile_permEquiv]

/-- `prepend(e_y) prepend(e_x)† = |y⟩⟨x| ⊗ 1`, the operator `|y⟩⟨x|` on the first site. -/
theorem prepend_mul_prepend_conjTranspose (k : ℕ) (x y : ι) :
    ICO.MHSymmetric.prepend k (ICO.MHCreationCovariance.basisVector y) *
        (ICO.MHSymmetric.prepend k (ICO.MHCreationCovariance.basisVector x))ᴴ =
      tpSite (k + 1) 0 (Matrix.single y x (1 : ℂ)) := by
  ext o o'
  obtain ⟨y1, v⟩ := o
  obtain ⟨y1', v'⟩ := o'
  rw [tpSite_succ_zero_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, ICO.MHSymmetric.prepend,
    ICO.MHCreationCovariance.basisVector, Matrix.single_apply]
  rw [Fintype.sum_eq_single v]
  swap
  · intro j hj
    simp [Ne.symm hj]
  by_cases hv : v = v'
  · subst hv
    by_cases h1 : y1 = y
    · subst h1
      by_cases h2 : y1' = x
      · subst h2
        simp
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  · simp [hv, Ne.symm hv]

/-- **Creation after annihilation** (proved directly): `a_y† a_x = dΓ(|y⟩⟨x|)` on `Sym^{k+1}`. -/
theorem creator_mul_creator_conjTranspose' (k : ℕ) (x y : ι) :
    ICO.C6BosonicCCR.creator (a := ι) k y * (ICO.C6BosonicCCR.creator k x)ᴴ =
      symOneBody (k + 1) (Matrix.single y x (1 : ℂ)) := by
  rw [symOneBody_succ, ← prepend_mul_prepend_conjTranspose]
  simp only [ICO.C6BosonicCCR.creator]
  rw [ICO.MHCreationCoefficients.creationOccupation_eq_compression,
    ICO.MHCreationCoefficients.creationOccupation_eq_compression,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  · have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hs : star ((Real.sqrt ((k : ℝ) + 1) : ℂ)) = (Real.sqrt ((k : ℝ) + 1) : ℂ) :=
      Complex.conj_ofReal _
    rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    push_cast
    ring
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ICO.MHSymmetric.occupationEmbedding (a := ι) k),
      ICO.MHSymmetric.occupationEmbedding_projection, symmetricProjection_mul_prepend]

end LAppGaussMomentsAux

/-! ### Invariance of the symmetric subspace and covariance -/

/-- **Intertwining**: the one-body operator preserves the symmetric subspace,
`(∑ₜ A_t) E = E dΓ(A)` (it commutes with every permutation of the factors, hence with
`Π_sym = E E†`). -/
theorem tpOneBody_mul_occupationEmbedding (k : ℕ) (A : Matrix ι ι ℂ) :
    tpOneBody k A * ICO.MHSymmetric.occupationEmbedding (a := ι) k =
      ICO.MHSymmetric.occupationEmbedding (a := ι) k * symOneBody k A := by
  rw [symOneBody, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ICO.MHSymmetric.occupationEmbedding_projection, Matrix.mul_assoc]
  symm
  apply LAppGaussMomentsAux.symmetricProjectionMatrix_mul_of_mem
  intro p
  rw [mem_symmetric]
  intro σ
  funext w
  simp only [Function.comp_apply, Matrix.mul_apply]
  conv_lhs => rw [← Equiv.sum_comp (permEquiv (a := ι) k σ)]
  simp only [LAppGaussMomentsAux.tpOneBody_permEquiv,
    LAppGaussMomentsAux.occupationEmbedding_permEquiv]

/-- **Covariance** of the second quantization: `W_sym dΓ(A) W_sym† = dΓ(W A W†)` with
`W_sym = ICO.MHSymmetric.occupationRotation W k` (from `W^{⊗k} A_t (W^{⊗k})† = (W A W†)_t` and
`occupationRotation_intertwine`, `occupationRotation_left_intertwine`). Used to rotate a
direction `z` of the count operators `dΓ(|z⟩⟨z| ⊗ 1)` to a basis vector (`[H12](2)`). -/
theorem symOneBody_conj_unitary (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ICO.MHSymmetric.occupationRotation W k * symOneBody k A *
        (ICO.MHSymmetric.occupationRotation W k)ᴴ =
      symOneBody k ((W : Matrix ι ι ℂ) * A * (W : Matrix ι ι ℂ)ᴴ) := by
  cases k with
  | zero =>
    rw [LAppGaussMomentsAux.symOneBody_zero_level, LAppGaussMomentsAux.symOneBody_zero_level,
      Matrix.mul_zero, Matrix.zero_mul]
  | succ k =>
    rw [LAppGaussMomentsAux.symOneBody_succ, LAppGaussMomentsAux.symOneBody_succ,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hL := ICO.MHCreationCovariance.occupationRotation_left_intertwine W (k + 1)
    have hR : ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) *
        (ICO.MHSymmetric.occupationRotation W (k + 1))ᴴ =
          (unitaryTensorPowerMatrix W (k + 1) :
            Matrix (QIT.TensorPower ι (k + 1)) (QIT.TensorPower ι (k + 1)) ℂ)ᴴ *
            ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) := by
      have h := congrArg Matrix.conjTranspose hL
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
    calc ICO.MHSymmetric.occupationRotation W (k + 1) *
            ((ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ * tpSite (k + 1) 0 A *
              ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1)) *
            (ICO.MHSymmetric.occupationRotation W (k + 1))ᴴ
        = (ICO.MHSymmetric.occupationRotation W (k + 1) *
              (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ) * tpSite (k + 1) 0 A *
            (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) *
              (ICO.MHSymmetric.occupationRotation W (k + 1))ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1))ᴴ *
            ((unitaryTensorPowerMatrix W (k + 1) :
                Matrix (QIT.TensorPower ι (k + 1)) (QIT.TensorPower ι (k + 1)) ℂ) *
              tpSite (k + 1) 0 A *
              (unitaryTensorPowerMatrix W (k + 1) :
                Matrix (QIT.TensorPower ι (k + 1)) (QIT.TensorPower ι (k + 1)) ℂ)ᴴ) *
            ICO.MHSymmetric.occupationEmbedding (a := ι) (k + 1) := by
          rw [hL, hR]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [LAppGaussMomentsAux.unitaryTensorPower_conj_tpSite_zero]

/-! ### ICO's creators and the one-body operators -/

/-- **Annihilation after creation** on `Sym^k` (every `k`, including `k = 0`):
`a_x a_y† = δ_{xy} I + dΓ(|y⟩⟨x|)`, where `dΓ(|y⟩⟨x|) = E† (∑ₜ (|y⟩⟨x|)_t) E` moves one particle
from the mode `x` to the mode `y`. This is the bridge between ICO's bosonic algebra and the
tensor-power operators used by the consumers. -/
theorem creator_conjTranspose_mul_creator (k : ℕ) (x y : ι) :
    (ICO.C6BosonicCCR.creator (a := ι) k x)ᴴ * ICO.C6BosonicCCR.creator k y =
      (if x = y then 1 else 0) + symOneBody k (Matrix.single y x (1 : ℂ)) := by
  cases k with
  | zero =>
    rw [LAppGaussMomentsAux.symOneBody_zero_level, add_zero]
    ext p q
    rw [ICO.C6BosonicCCR.creator_gram_entry]
    have hp : ∀ z, p.val z = 0 := fun z => Nat.le_zero.mp (p.coord_le_length z)
    have hq : ∀ z, q.val z = 0 := fun z => Nat.le_zero.mp (q.coord_le_length z)
    have hpq : p = q := Subtype.ext (funext fun z => (hp z).trans (hq z).symm)
    subst hpq
    by_cases hxy : x = y
    · subst hxy
      simp [hp]
    · have hne : ICO.MHOccupationCounts.incrementProfile x p ≠
          ICO.MHOccupationCounts.incrementProfile y p := by
        intro h
        have h1 := congrFun (congrArg Subtype.val h) x
        rw [ICO.MHOccupationCounts.incrementProfile_apply,
          ICO.MHOccupationCounts.incrementProfile_apply, if_pos rfl,
          if_neg (Ne.symm hxy)] at h1
        omega
      rw [if_neg hne, if_neg hxy, Matrix.zero_apply]
  | succ k =>
    rw [ICO.C6BosonicCCR.canonical_commutator,
      LAppGaussMomentsAux.creator_mul_creator_conjTranspose']

/-- **Creation after annihilation**: `a_y† a_x = dΓ(|y⟩⟨x|)` on `Sym^{k+1}` (from
`creator_conjTranspose_mul_creator` at level `k + 1` and the CCR of ICO). -/
theorem creator_mul_creator_conjTranspose (k : ℕ) (x y : ι) :
    ICO.C6BosonicCCR.creator (a := ι) k y * (ICO.C6BosonicCCR.creator k x)ᴴ =
      symOneBody (k + 1) (Matrix.single y x (1 : ℂ)) := by
  have h := ICO.C6BosonicCCR.canonical_commutator (a := ι) k x y
  rw [creator_conjTranspose_mul_creator] at h
  exact (add_left_cancel h).symm

/-- The mode number operator: `dΓ(|x⟩⟨x|) = diag(n_x)` in the occupation basis (from
`creator_conjTranspose_mul_creator` and ICO's `creator_self_gram`). -/
theorem symOneBody_single_self (k : ℕ) (x : ι) :
    symOneBody k (Matrix.single x x (1 : ℂ)) =
      Matrix.diagonal fun p : TensorPowerProfile ι k => ((p.1 x : ℕ) : ℂ) := by
  have h := creator_conjTranspose_mul_creator (ι := ι) k x x
  rw [if_pos rfl, ICO.C6BosonicCCR.creator_self_gram] at h
  have h2 : symOneBody k (Matrix.single x x (1 : ℂ)) =
      Matrix.diagonal (fun p : TensorPowerProfile ι k => ((p.val x : ℕ) : ℂ) + 1) - 1 := by
    rw [h]
    abel
  rw [h2]
  ext p q
  rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq]

/-! ### Gaussian integration sends monomials to annihilations followed by creations -/

namespace LAppGaussMomentsAux

/-- Entrywise lowering: `√(n_x + 1) ⟨n + e_x|q_{k+1}(g)⟩ = g_x ⟨n|q_k(g)⟩`. -/
theorem gaussQ_increment (k : ℕ) (x : ι) (g : ι → ℂ) (p : TensorPowerProfile ι k) :
    (Real.sqrt ((p.val x : ℝ) + 1) : ℂ) *
        gaussQ (k + 1) g (ICO.MHOccupationCounts.incrementProfile x p) =
      g x * gaussQ k g p := by
  have hprod : ∏ z, g z ^ (ICO.MHOccupationCounts.incrementProfile x p).val z =
      g x * ∏ z, g z ^ p.val z := by
    simp only [ICO.MHOccupationCounts.incrementProfile_apply, pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single x]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  have hfac : (∏ z, (((ICO.MHOccupationCounts.incrementProfile x p).val z)! : ℝ)) =
      ((p.val x : ℝ) + 1) * ∏ z, ((p.val z)! : ℝ) := by
    exact_mod_cast ICO.MHOccupationCounts.increment_factorial_product x p
  have hx0 : (0 : ℝ) ≤ (p.val x : ℝ) + 1 := by positivity
  have hs : (Real.sqrt ((p.val x : ℝ) + 1) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold gaussQ
  rw [hprod, hfac, Real.sqrt_mul hx0, Complex.ofReal_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ hs, mul_div_assoc]

end LAppGaussMomentsAux

/-- **Lowering identity**: `a_x q_{k+1}(g) = g_x q_k(g)` (entrywise:
`√(n_x + 1) ⟨n + e_x|q_{k+1}(g)⟩ = g_x ⟨n|q_k(g)⟩`). -/
theorem gaussQ_lower (k : ℕ) (x : ι) (g : ι → ℂ) :
    (ICO.C6BosonicCCR.creator (a := ι) k x)ᴴ *ᵥ gaussQ (k + 1) g = g x • gaussQ k g := by
  funext p
  rw [Pi.smul_apply, smul_eq_mul, ← LAppGaussMomentsAux.gaussQ_increment k x g p]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ICO.C6BosonicCCR.creator,
    ICO.MHCreationCoefficients.creationOccupation_basis_entry]
  rw [Fintype.sum_eq_single (ICO.MHOccupationCounts.incrementProfile x p)]
  · rw [if_pos rfl]
    congr 1
    exact Complex.conj_ofReal _
  · intro q hq
    simp [hq]

/-- **Lowering a monomial out of the compression**: `𝒯_k(g_x ḡ_y F) = a_x 𝒯_{k+1}(F) a_y†`. No
integrability is needed: the matrix products have a single nonzero term per entry, and
`∫ c F = c ∫ F` holds for every `F`. -/
theorem gaussTs_lower (k : ℕ) (x y : ι) (F : (ι → ℂ) → ℂ) :
    gaussTs k (fun g => g x * conj (g y) * F g) =
      (ICO.C6BosonicCCR.creator (a := ι) k x)ᴴ * gaussTs (k + 1) F *
        ICO.C6BosonicCCR.creator k y := by
  ext p p'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ICO.C6BosonicCCR.creator,
    ICO.MHCreationCoefficients.creationOccupation_basis_entry]
  rw [Fintype.sum_eq_single (ICO.MHOccupationCounts.incrementProfile y p')]
  swap
  · intro q' hq'
    simp [hq']
  rw [Fintype.sum_eq_single (ICO.MHOccupationCounts.incrementProfile x p)]
  swap
  · intro q hq
    simp [hq]
  rw [if_pos rfl, if_pos rfl, gaussTs_apply, gaussTs_apply, ← integral_const_mul,
    ← integral_mul_const]
  congr 1
  funext g
  have h1 := LAppGaussMomentsAux.gaussQ_increment k x g p
  have h2 := LAppGaussMomentsAux.gaussQ_increment k y g p'
  have hs : star (Real.sqrt ((p.val x : ℝ) + 1) : ℂ) = (Real.sqrt ((p.val x : ℝ) + 1) : ℂ) :=
    Complex.conj_ofReal _
  have hs' : conj (Real.sqrt ((p'.val y : ℝ) + 1) : ℂ) = (Real.sqrt ((p'.val y : ℝ) + 1) : ℂ) :=
    Complex.conj_ofReal _
  calc g x * conj (g y) * F g * (gaussQ k g p * conj (gaussQ k g p'))
      = F g * ((g x * gaussQ k g p) * conj (g y * gaussQ k g p')) := by
        rw [map_mul]
        ring
    _ = F g * (((Real.sqrt ((p.val x : ℝ) + 1) : ℂ) *
            gaussQ (k + 1) g (ICO.MHOccupationCounts.incrementProfile x p)) *
          conj ((Real.sqrt ((p'.val y : ℝ) + 1) : ℂ) *
            gaussQ (k + 1) g (ICO.MHOccupationCounts.incrementProfile y p'))) := by
        rw [h1, h2]
    _ = _ := by
        rw [map_mul, hs', hs]
        ring

/-- Plan: `T_linear`. `𝒯(g_x ḡ_y) = a_x a_y†` (`[L16](3)`). -/
theorem gaussTs_linear (k : ℕ) (x y : ι) :
    gaussTs k (fun g => g x * conj (g y)) =
      (ICO.C6BosonicCCR.creator (a := ι) k x)ᴴ * ICO.C6BosonicCCR.creator k y := by
  have h := gaussTs_lower k x y fun _ => 1
  simp only [mul_one] at h
  rw [h, gaussTs_one, Matrix.mul_one]

/-- `𝒯(g_x ḡ_y) = δ_{xy} I + dΓ(|y⟩⟨x|)`: `gaussTs_linear` with the CCR. -/
theorem gaussTs_mul_conj (k : ℕ) (x y : ι) :
    gaussTs k (fun g => g x * conj (g y)) =
      (if x = y then 1 else 0) + symOneBody k (Matrix.single y x (1 : ℂ)) := by
  rw [gaussTs_linear, creator_conjTranspose_mul_creator]

/-! ### Quadratic forms -/

/-- The quadratic form `⟨g, A g⟩ = ∑_{x,y} ḡ_x A_{xy} g_y`. -/
def gaussQuad (A : Matrix ι ι ℂ) (g : ι → ℂ) : ℂ :=
  star g ⬝ᵥ (A *ᵥ g)

theorem gaussQuad_apply (A : Matrix ι ι ℂ) (g : ι → ℂ) :
    gaussQuad A g = ∑ x, ∑ y, A x y * (g y * conj (g x)) := by
  simp only [gaussQuad, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [starRingEnd_apply]
  ring

namespace LAppGaussMomentsAux

omit [DecidableEq ι] in
theorem norm_le_one_add_sum (g : ι → ℂ) (x : ι) : ‖g x‖ ≤ 1 + ∑ z, ‖g z‖ ^ 2 := by
  have h1 : ‖g x‖ ^ 2 ≤ ∑ z, ‖g z‖ ^ 2 :=
    Finset.single_le_sum (f := fun z => ‖g z‖ ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)
  nlinarith [sq_nonneg (‖g x‖ - 1), norm_nonneg (g x)]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_mul_conj (x y : ι) : Continuous fun g : ι → ℂ => g x * conj (g y) :=
  (continuous_apply x).mul (Complex.continuous_conj.comp (continuous_apply y))

theorem continuous_gaussQuad (A : Matrix ι ι ℂ) : Continuous (gaussQuad A) := by
  rw [show gaussQuad A = fun g => ∑ x, ∑ y, A x y * (g y * conj (g x)) from
    funext (gaussQuad_apply A)]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_mul_conj y x)

theorem norm_gaussQuad_le (A : Matrix ι ι ℂ) (g : ι → ℂ) :
    ‖gaussQuad A g‖ ≤ (∑ x, ∑ y, ‖A x y‖) * (1 + ∑ z, ‖g z‖ ^ 2) ^ 2 := by
  rw [gaussQuad_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_one_add_sum g y)
    (norm_le_one_add_sum g x) (norm_nonneg _) (by positivity)) (norm_nonneg _)

theorem gaussTsIntegrable_quartic (k : ℕ) (a b c d : ι) :
    GaussTsIntegrable k fun g : ι → ℂ => g a * conj (g b) * (g c * conj (g d)) := by
  refine gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 4) ?_ fun g => ?_
  · exact ((continuous_mul_conj a b).mul (continuous_mul_conj c d)).aestronglyMeasurable
  · simp only [norm_mul, Complex.norm_conj, one_mul]
    have ha := norm_le_one_add_sum g a
    have hb := norm_le_one_add_sum g b
    have hc := norm_le_one_add_sum g c
    have hd := norm_le_one_add_sum g d
    calc ‖g a‖ * ‖g b‖ * (‖g c‖ * ‖g d‖)
        ≤ (1 + ∑ z, ‖g z‖ ^ 2) * (1 + ∑ z, ‖g z‖ ^ 2) *
            ((1 + ∑ z, ‖g z‖ ^ 2) * (1 + ∑ z, ‖g z‖ ^ 2)) :=
          mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by positivity))
            (mul_le_mul hc hd (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = (1 + ∑ z, ‖g z‖ ^ 2) ^ 4 := by ring

end LAppGaussMomentsAux

theorem gaussTsIntegrable_mul_conj (k : ℕ) (x y : ι) :
    GaussTsIntegrable k fun g : ι → ℂ => g x * conj (g y) := by
  refine gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 2)
    (LAppGaussMomentsAux.continuous_mul_conj x y).aestronglyMeasurable fun g => ?_
  rw [norm_mul, Complex.norm_conj, one_mul, sq]
  exact mul_le_mul (LAppGaussMomentsAux.norm_le_one_add_sum g x)
    (LAppGaussMomentsAux.norm_le_one_add_sum g y) (norm_nonneg _) (by positivity)

theorem gaussTsIntegrable_gaussQuad (k : ℕ) (A : Matrix ι ι ℂ) :
    GaussTsIntegrable k (gaussQuad A) := by
  rw [show gaussQuad A = fun g => ∑ x, ∑ y, A x y * (g y * conj (g x)) from
    funext (gaussQuad_apply A)]
  exact gaussTsIntegrable_sum _ fun x _ => gaussTsIntegrable_sum _ fun y _ =>
    (gaussTsIntegrable_mul_conj k y x).const_mul (A x y)

theorem gaussTsIntegrable_gaussQuad_mul (k : ℕ) (A B : Matrix ι ι ℂ) :
    GaussTsIntegrable k fun g => gaussQuad A g * gaussQuad B g := by
  refine gaussTsIntegrable_of_norm_le_poly
    (C := (∑ x, ∑ y, ‖A x y‖) * (∑ x, ∑ y, ‖B x y‖)) (m := 4)
    ((LAppGaussMomentsAux.continuous_gaussQuad A).mul
      (LAppGaussMomentsAux.continuous_gaussQuad B)).aestronglyMeasurable fun g => ?_
  rw [norm_mul]
  calc ‖gaussQuad A g‖ * ‖gaussQuad B g‖
      ≤ ((∑ x, ∑ y, ‖A x y‖) * (1 + ∑ z, ‖g z‖ ^ 2) ^ 2) *
          ((∑ x, ∑ y, ‖B x y‖) * (1 + ∑ z, ‖g z‖ ^ 2) ^ 2) :=
        mul_le_mul (LAppGaussMomentsAux.norm_gaussQuad_le A g)
          (LAppGaussMomentsAux.norm_gaussQuad_le B g) (norm_nonneg _) (by positivity)
    _ = (∑ x, ∑ y, ‖A x y‖) * (∑ x, ∑ y, ‖B x y‖) * (1 + ∑ z, ‖g z‖ ^ 2) ^ 4 := by ring

namespace LAppGaussMomentsAux

/-- Linearity of `𝒯` over a double sum with constant coefficients. -/
theorem gaussTs_sum2 (k : ℕ) (c : ι → ι → ℂ) (m : ι → ι → (ι → ℂ) → ℂ)
    (hm : ∀ x y, GaussTsIntegrable k (m x y)) :
    gaussTs k (fun g => ∑ x, ∑ y, c x y * m x y g) = ∑ x, ∑ y, c x y • gaussTs k (m x y) := by
  have h1 : ∀ x, GaussTsIntegrable k (fun g => ∑ y, c x y * m x y g) :=
    fun x => gaussTsIntegrable_sum _ fun y _ => (hm x y).const_mul (c x y)
  rw [gaussTs_sum _ fun x _ => h1 x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gaussTs_sum _ fun y _ => (hm x y).const_mul (c x y)]
  exact Finset.sum_congr rfl fun y _ => gaussTs_const_mul k _ _

/-- Linearity of `𝒯` over a fourfold sum with constant coefficients. -/
theorem gaussTs_sum4 (k : ℕ) (c : ι → ι → ι → ι → ℂ) (m : ι → ι → ι → ι → (ι → ℂ) → ℂ)
    (hm : ∀ x y z w, GaussTsIntegrable k (m x y z w)) :
    gaussTs k (fun g => ∑ x, ∑ y, ∑ z, ∑ w, c x y z w * m x y z w g) =
      ∑ x, ∑ y, ∑ z, ∑ w, c x y z w • gaussTs k (m x y z w) := by
  have h3 : ∀ x y z, GaussTsIntegrable k (fun g => ∑ w, c x y z w * m x y z w g) :=
    fun x y z => gaussTsIntegrable_sum _ fun w _ => (hm x y z w).const_mul (c x y z w)
  have h2 : ∀ x y, GaussTsIntegrable k (fun g => ∑ z, ∑ w, c x y z w * m x y z w g) :=
    fun x y => gaussTsIntegrable_sum _ fun z _ => h3 x y z
  have h1 : ∀ x, GaussTsIntegrable k (fun g => ∑ y, ∑ z, ∑ w, c x y z w * m x y z w g) :=
    fun x => gaussTsIntegrable_sum _ fun y _ => h2 x y
  rw [gaussTs_sum _ fun x _ => h1 x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gaussTs_sum _ fun y _ => h2 x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [gaussTs_sum _ fun z _ => h3 x y z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [gaussTs_sum _ fun w _ => (hm x y z w).const_mul (c x y z w)]
  exact Finset.sum_congr rfl fun w _ => gaussTs_const_mul k _ _

/-- `𝒯(⟨g, A g⟩) = ∑_{x,y} A_{xy} 𝒯(g_y ḡ_x)`. -/
theorem gaussTs_gaussQuad_eq_sum (k : ℕ) (A : Matrix ι ι ℂ) :
    gaussTs k (gaussQuad A) = ∑ x, ∑ y, A x y • gaussTs k (fun g => g y * conj (g x)) := by
  rw [show gaussQuad A = fun g => ∑ x, ∑ y, A x y * (g y * conj (g x)) from
    funext (gaussQuad_apply A)]
  exact gaussTs_sum2 k (fun x y => A x y) (fun x y g => g y * conj (g x))
    (fun x y => gaussTsIntegrable_mul_conj k y x)

/-- **Termwise Wick rule**: `𝒯(g_y ḡ_z g_w ḡ_x) = 𝒯(g_y ḡ_x) 𝒯(g_w ḡ_z) + δ_{wx} 𝒯(g_y ḡ_z)`. -/
theorem gaussTs_wick (k : ℕ) (x y z w : ι) :
    gaussTs k (fun g => g y * conj (g z) * (g w * conj (g x))) =
      gaussTs k (fun g => g y * conj (g x)) * gaussTs k (fun g => g w * conj (g z)) +
        (if w = x then gaussTs k (fun g => g y * conj (g z)) else 0) := by
  have h : gaussTs k (fun g => g y * conj (g z) * (g w * conj (g x))) =
      (ICO.C6BosonicCCR.creator (a := ι) k y)ᴴ * gaussTs (k + 1) (fun g => g w * conj (g x)) *
        ICO.C6BosonicCCR.creator k z :=
    gaussTs_lower k y z (fun g => g w * conj (g x))
  rw [h, gaussTs_linear (k + 1) w x, ICO.C6BosonicCCR.canonical_commutator, gaussTs_linear,
    gaussTs_linear, gaussTs_linear, Matrix.mul_add, Matrix.add_mul, add_comm]
  congr 1
  · simp only [Matrix.mul_assoc]
  · split_ifs <;> simp

omit [DecidableEq ι] in
theorem sum3_reverse {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → M) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z := by
  calc ∑ x, ∑ y, ∑ z, f x y z = ∑ y, ∑ x, ∑ z, f x y z := Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, f x y z := Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ x, f x y z := Finset.sum_comm

end LAppGaussMomentsAux

/-- **First moment of a quadratic form**: `𝒯(⟨g, A g⟩) = Tr(A) I + dΓ(A)` (`[L16](4)`,
`[H21](7)`, `[H24](4)`; from `gaussTs_mul_conj` and linearity). -/
theorem gaussTs_gaussQuad (k : ℕ) (A : Matrix ι ι ℂ) :
    gaussTs k (gaussQuad A) =
      A.trace • (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ) +
        symOneBody k A := by
  rw [LAppGaussMomentsAux.gaussTs_gaussQuad_eq_sum]
  simp only [gaussTs_mul_conj, smul_add, Finset.sum_add_distrib, ← symOneBody_smul,
    ← symOneBody_sum, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [← Matrix.matrix_eq_sum_single]
  congr 1
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.trace, Matrix.diag, Finset.sum_smul]

/-- **Wick rule for two quadratic forms** (`[L16](6)`, "commuting the middle two factors"):
`𝒯(⟨g,Ag⟩⟨g,Bg⟩) = 𝒯(⟨g,Ag⟩) 𝒯(⟨g,Bg⟩) + 𝒯(⟨g,BAg⟩)`. Termwise
`𝒯(ḡ_x g_y ḡ_z g_w) = a_y a_w a_x† a_z† = 𝒯(g_y ḡ_x) 𝒯(g_w ḡ_z) + δ_{wx} 𝒯(g_y ḡ_z)`. -/
theorem gaussTs_gaussQuad_mul (k : ℕ) (A B : Matrix ι ι ℂ) :
    gaussTs k (fun g => gaussQuad A g * gaussQuad B g) =
      gaussTs k (gaussQuad A) * gaussTs k (gaussQuad B) + gaussTs k (gaussQuad (B * A)) := by
  have hexp : (fun g => gaussQuad A g * gaussQuad B g) = fun g => ∑ x, ∑ y, ∑ z, ∑ w,
      A x y * B z w * (g y * conj (g z) * (g w * conj (g x))) := by
    funext g
    rw [gaussQuad_apply, gaussQuad_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have h4 : gaussTs k (fun g => ∑ x, ∑ y, ∑ z, ∑ w,
        A x y * B z w * (g y * conj (g z) * (g w * conj (g x)))) =
      ∑ x, ∑ y, ∑ z, ∑ w, (A x y * B z w) •
        gaussTs k (fun g => g y * conj (g z) * (g w * conj (g x))) :=
    LAppGaussMomentsAux.gaussTs_sum4 k (fun x y z w => A x y * B z w)
      (fun x y z w g => g y * conj (g z) * (g w * conj (g x)))
      (fun x y z w => LAppGaussMomentsAux.gaussTsIntegrable_quartic k y z w x)
  rw [hexp, h4, LAppGaussMomentsAux.gaussTs_gaussQuad_eq_sum k A,
    LAppGaussMomentsAux.gaussTs_gaussQuad_eq_sum k B,
    LAppGaussMomentsAux.gaussTs_gaussQuad_eq_sum k (B * A)]
  simp only [LAppGaussMomentsAux.gaussTs_wick, smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, smul_smul]
  · simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Matrix.mul_apply, Finset.sum_smul]
    rw [LAppGaussMomentsAux.sum3_reverse]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm (A x y)]

end

end Indefinite.LApp
