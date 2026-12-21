import Indefinite.LAppGaussRes

/-!
# Symmetric purification, part A: the symmetric-extension compression

First part of the Tier C module `LAppSymExt` (sub-project X9, external result E11). Consumers
import `Indefinite.LAppSymExt`, which imports this file and states the purification E11 and the
transfer of positivity from the symmetric extension to all states.

**Paper.** Appendix D (`weights.tex`), subsection `app:gaussian-moments`: "Our tests are invariant
under permutations within each earlier list of `k` wires of dimension `h`, so we may average the
state over these permutations. A fixed channel extends it to the symmetric space of `k` pairs.
[...] The tests act on the first legs of this extension." Appendix E (`sampling.tex`) uses the
same extension ("Use one measurement and symmetric extension on the full list").

**Plan.** lower-bound appendix outline: §5.1 (module `LAppSymExt`), Part 3 item E11 (route
`(√ρ̄ ⊗ I)|Φ⟩^{⊗k}`), and the uses `[L14](6)` (flag FL8), `[L18](1)`, `[L18](5)`, `[H12](1)`,
`[H13](1)` (flag FL12). Tier C outline: Part 5.6 (row `LAppSymExt`) and Part 6, row X9.

## Setting

* `Z` is the center (all registers other than the `k` sites), `ι` the site type (`h = card ι`).
  Operators on the sites live on `Z × TensorPower ι k` (QIT's recursive tensor power, center
  first), the coordinates of `LAppGaussMoments` (`tpSite`, `tpOneBody`, `bellSum`).
* The extension lives on `Z × TensorPower (ι × ι) k`: the site `t` becomes the pair
  (first leg, second leg); QIT's `tensorPowerProdEquiv` splits a word of pairs into its first legs
  and its second legs. Its symmetric part `ℂ^Z ⊗ Sym^k(ℂ^ι ⊗ ℂ^ι)` is used in the occupation basis
  `TensorPowerProfile (ι × ι) k`, the index set of `gaussT k` with Gaussian coordinates `ι × ι`.
* `E = ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k` (`E†E = 1`, `EE† = Π_sym`) and
  `F = 1_Z ⊗ E`, as in `symBellSum_eq_compression` of `LAppGaussMoments`.

## Main declarations

* `siteOp k t A`, `siteSum k A`: `A` on the site `t`, and the one-body operator `∑ₜ A_t`. They
  have the bodies of `tpSite` and `tpOneBody` of `LAppGaussMomentsA`, so `siteSum k A` and
  `tpOneBody k A` agree by `rfl`.
* `sitePermEquiv σ`, `SitePermInvariant A`: the permutation `σ` of the sites (QIT `permEquiv`),
  acting trivially on the center, and invariance under all of them (the paper's tests);
  `sitePermInvariant_iff` (entrywise) and `sitePermInvariant_iff_centerBlock` (blockwise in the
  center, `centerBlock A z z'`). Closure under `0`, `1`, `+`, `-`, `•`, `∑`, `*`, powers, inverses,
  `ᴴ`, `partialTransposeA`, and `sitePermInvariant_kronecker` (center operator `⊗` invariant site
  operator).
* `pairLift A`: `A ⊗ 1` (`A` on the center and the first legs, the identity on the second legs);
  `legLift B` (no center); `pairLift_kronecker : pairLift (M ⊗ B) = M ⊗ legLift B`.
* `symExtComp A = F† (A ⊗ 1) F`, the compression to the symmetric extension, and
  `symLegComp B = E† (B ⊗ 1) E`: linearity, `symExtComp_one`, `symExtComp_conjTranspose`,
  `symExtComp_posSemidef`, `symExtComp_mono`, `symExtComp_kronecker`
  (`symExtComp (M ⊗ B) = M ⊗ symLegComp B`), `symExtComp_apply` (blockwise in the center),
  `symExtComp_partialTransposeA`, `symExtComp_center_mul` (center maps commute with the
  compression: "`V` acts on disjoint registers", `[L18](5)`).
* `symExtComp_mul_of_left`, `symExtComp_mul_of_right`: the compression is multiplicative as soon as
  one factor is invariant; hence `symExtComp_pow` and `symExtComp_inv`.

## Proof routes

* `siteSum_submatrix_permEquiv`: `(siteOp k t A).submatrix π π = siteOp k (σ⁻¹ t) A` for
  `π = permEquiv k σ` (QIT `tensorPowerEquiv_permEquiv`); reindex the sum over `t`
  (`Equiv.sum_comp`).
* `symExtComp_mul_of_left`: `F F† = 1 ⊗ Π_sym` (`ICO.MHSymmetric.occupationEmbedding_projection`)
  and `Π_sym = (k!)⁻¹ ∑_σ P_σ` (QIT `symmetricProjectionMatrix_eq_perm_average`). Under
  `tensorPowerProdEquiv` the permutation of the pairs is `P_σ ⊗ P_σ` (first legs, second legs;
  compare QIT's private `tensorPowerProdEquiv_permEquiv_fst` in `RennerProjectors`), so
  `pairLift A` commutes with `1 ⊗ P_σ` for invariant `A`, hence with `F F†`, and
  `F† (A ⊗ 1) F F† (B ⊗ 1) F = F† F F† (A ⊗ 1) (B ⊗ 1) F = F† (AB ⊗ 1) F` (`pairLift_mul`,
  `F†F = 1`). (`symExtComp_mul_of_right` is proved from it by taking adjoints.)
* `symExtComp_apply`: expand the two products; `F ((y, w), (z, p)) = δ_{yz} E w p`.
* `symExtComp_center_mul`: `pairLift ((V ⊗ 1) A (W ⊗ 1)) = (V ⊗ 1) pairLift A (W ⊗ 1)` entrywise,
  and `(1 ⊗ E)† (V ⊗ 1) = (V ⊗ 1) (1 ⊗ E)†` (`Matrix.mul_kronecker_mul`).
* `symExtComp_posSemidef`: `pairLift A` is a reindexing of `A ⊗ 1` (`Matrix.PosSemidef.kronecker`,
  `Matrix.PosSemidef.submatrix`), then `Matrix.PosSemidef.conjTranspose_mul_mul_same`.
-/

namespace Indefinite.LApp

open QIT
open scoped Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

/-! ### Operators on one site -/

section Sites

variable {κ : Type*} [DecidableEq κ]

/-- `A` acting on the site `t` of `(ℂ^κ)^{⊗k}` and as the identity on the other sites, in QIT's
coordinates `TensorPower κ k ≃ (Fin k → κ)` (`QIT.tensorPowerEquiv`): the entry at `(w, w')` is
`A (w t) (w' t)` if `w` and `w'` agree off `t`, and `0` otherwise. Same body as `tpSite` of
`LAppGaussMomentsA`. -/
def siteOp (k : ℕ) (t : Fin k) (A : Matrix κ κ ℂ) :
    Matrix (TensorPower κ k) (TensorPower κ k) ℂ :=
  Matrix.of fun w w' =>
    if ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s then
      A (tensorPowerEquiv k w t) (tensorPowerEquiv k w' t)
    else 0

theorem siteOp_apply (k : ℕ) (t : Fin k) (A : Matrix κ κ ℂ) (w w' : TensorPower κ k) :
    siteOp k t A w w' =
      if ∀ s, s ≠ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s then
        A (tensorPowerEquiv k w t) (tensorPowerEquiv k w' t)
      else 0 :=
  rfl

/-- The one-body operator `∑ₜ A_t` on `(ℂ^κ)^{⊗k}` ("`A` at every site"; `0` for `k = 0`). Same
body as `tpOneBody` of `LAppGaussMomentsA`. -/
def siteSum (k : ℕ) (A : Matrix κ κ ℂ) : Matrix (TensorPower κ k) (TensorPower κ k) ℂ :=
  ∑ t : Fin k, siteOp k t A

/-- One-body operators commute with the permutations of the sites. -/
theorem siteSum_submatrix_permEquiv (k : ℕ) (σ : Equiv.Perm (Fin k)) (A : Matrix κ κ ℂ) :
    (siteSum k A).submatrix (permEquiv (a := κ) k σ) (permEquiv (a := κ) k σ) = siteSum k A := by
  have key : ∀ (t : Fin k) (w w' : TensorPower κ k),
      siteOp k t A (permEquiv (a := κ) k σ w) (permEquiv (a := κ) k σ w') =
        siteOp k (σ⁻¹ t) A w w' := by
    intro t w w'
    simp only [siteOp_apply, tensorPowerEquiv_permEquiv]
    by_cases h : ∀ s, s ≠ σ⁻¹ t → tensorPowerEquiv k w s = tensorPowerEquiv k w' s
    · rw [if_pos h, if_pos]
      intro s hs
      exact h (σ⁻¹ s) fun hst => hs (σ⁻¹.injective hst)
    · rw [if_neg h, if_neg]
      intro h'
      refine h fun s hs => ?_
      have hinv : ∀ u : Fin k, σ⁻¹ (σ u) = u := fun u => Equiv.Perm.inv_eq_iff_eq.mpr rfl
      have hs' : σ s ≠ t := fun hst => hs (by rw [← hst, hinv])
      simpa only [hinv] using h' (σ s) hs'
  ext w w'
  simp only [siteSum, Matrix.submatrix_apply, Matrix.sum_apply, key]
  exact Equiv.sum_comp σ⁻¹ (fun t => siteOp k t A w w')

end Sites

/-! ### Auxiliary lemmas: coordinates of the pairs, permutation matrices, Kronecker factors -/

namespace LAppSymExtAAux

section Coord

variable {ι : Type*}

/-- The first legs of a word of pairs, coordinatewise. -/
theorem tensorPowerEquiv_prodEquiv_fst (n : ℕ) (z : TensorPower (ι × ι) n) (i : Fin n) :
    tensorPowerEquiv n ((tensorPowerProdEquiv ι ι n z).1) i = (tensorPowerEquiv n z i).1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases z with
      | mk _ tail =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
            simp [tensorPowerProdEquiv, tensorPowerEquiv]
            exact ih tail i

/-- The second legs of a word of pairs, coordinatewise. -/
theorem tensorPowerEquiv_prodEquiv_snd (n : ℕ) (z : TensorPower (ι × ι) n) (i : Fin n) :
    tensorPowerEquiv n ((tensorPowerProdEquiv ι ι n z).2) i = (tensorPowerEquiv n z i).2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases z with
      | mk _ tail =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
            simp [tensorPowerProdEquiv, tensorPowerEquiv]
            exact ih tail i

/-- A word of pairs, coordinatewise: the pair of its first and its second legs. -/
theorem tensorPowerEquiv_prodEquiv (n : ℕ) (z : TensorPower (ι × ι) n) (i : Fin n) :
    tensorPowerEquiv n z i =
      (tensorPowerEquiv n (tensorPowerProdEquiv ι ι n z).1 i,
        tensorPowerEquiv n (tensorPowerProdEquiv ι ι n z).2 i) :=
  Prod.ext (tensorPowerEquiv_prodEquiv_fst n z i).symm (tensorPowerEquiv_prodEquiv_snd n z i).symm

/-- A permutation of the pairs permutes the first legs and the second legs alike. -/
theorem tensorPowerProdEquiv_permEquiv (n : ℕ) (σ : Equiv.Perm (Fin n))
    (z : TensorPower (ι × ι) n) :
    tensorPowerProdEquiv ι ι n (permEquiv (a := ι × ι) n σ z) =
      (permEquiv (a := ι) n σ (tensorPowerProdEquiv ι ι n z).1,
        permEquiv (a := ι) n σ (tensorPowerProdEquiv ι ι n z).2) := by
  refine Prod.ext ?_ ?_
  · apply (tensorPowerEquiv (a := ι) n).injective
    funext i
    simp only [tensorPowerEquiv_prodEquiv_fst, tensorPowerEquiv_permEquiv]
  · apply (tensorPowerEquiv (a := ι) n).injective
    funext i
    simp only [tensorPowerEquiv_prodEquiv_snd, tensorPowerEquiv_permEquiv]

end Coord

/-- The permutations of the sites act on the left: `π_{στ} = π_σ ∘ π_τ`. -/
theorem permEquiv_mul_apply {α : Type*} (n : ℕ) (σ τ : Equiv.Perm (Fin n))
    (x : TensorPower α n) :
    permEquiv (a := α) n (σ * τ) x = permEquiv (a := α) n σ (permEquiv (a := α) n τ x) := by
  apply (tensorPowerEquiv (a := α) n).injective
  funext i
  simp only [tensorPowerEquiv_permEquiv, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Entries of QIT's permutation matrices. -/
theorem permutationMatrix_apply' {α : Type*} [DecidableEq α] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x y : TensorPower α n) :
    permutationMatrix (a := α) n σ x y = if permEquiv (a := α) n σ x = y then 1 else 0 := by
  by_cases h : permEquiv (a := α) n σ x = y
  · subst h
    simp [permutationMatrix, Equiv.Perm.permMatrix]
  · rw [if_neg h]
    simpa [permutationMatrix, Equiv.Perm.permMatrix] using h

/-- `((1 ⊗ P) M)_{(z,p), j} = ∑ₓ P_{p x} M_{(z,x), j}`. -/
theorem one_kronecker_mul_apply {Z X W C : Type*} [Fintype Z] [DecidableEq Z] [Fintype X]
    (P : Matrix W X ℂ) (M : Matrix (Z × X) C ℂ) (z : Z) (p : W) (j : C) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ P) * M) (z, p) j = ∑ x, P p x * M (z, x) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    simp only [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hy), zero_mul,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- `(M (1 ⊗ Q))_{i, (z',p')} = ∑ᵧ M_{i, (z',y)} Q_{y p'}`. -/
theorem mul_one_kronecker_apply {Z Y W R : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y]
    (M : Matrix R (Z × Y) ℂ) (Q : Matrix Y W ℂ) (i : R) (z' : Z) (p' : W) :
    (M * ((1 : Matrix Z Z ℂ) ⊗ₖ Q)) i (z', p') = ∑ y, M i (z', y) * Q y p' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z']
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    simp only [Matrix.kronecker_apply, Matrix.one_apply_ne hy, zero_mul, mul_zero,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ z') h

/-- `((V ⊗ 1) M)_{(z,x), j} = ∑ᵧ V_{z y} M_{(y,x), j}`. -/
theorem kronecker_one_mul_apply {Z Z' X C : Type*} [Fintype Z] [Fintype X] [DecidableEq X]
    (V : Matrix Z' Z ℂ) (M : Matrix (Z × X) C ℂ) (z : Z') (x : X) (j : C) :
    ((V ⊗ₖ (1 : Matrix X X ℂ)) * M) (z, x) j = ∑ y, V z y * M (y, x) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro x' _ hx'
    simp only [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hx'), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- `(M (N ⊗ 1))_{i, (z',x)} = ∑ᵧ M_{i, (y,x)} N_{y z'}`. -/
theorem mul_kronecker_one_apply {Z Z' X R : Type*} [Fintype Z] [Fintype X] [DecidableEq X]
    (M : Matrix R (Z × X) ℂ) (N : Matrix Z Z' ℂ) (i : R) (z' : Z') (x : X) :
    (M * (N ⊗ₖ (1 : Matrix X X ℂ))) i (z', x) = ∑ y, M i (y, x) * N y z' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro x' _ hx'
    simp only [Matrix.kronecker_apply, Matrix.one_apply_ne hx', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- A compression `F† (·) F` by an isometry is multiplicative as soon as the left factor
commutes with the range projection `F F†`. -/
theorem comp_mul_of_commute {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F : Matrix X Y ℂ)
    (P Q : Matrix X X ℂ) (hF : Fᴴ * F = 1) (hc : P * (F * Fᴴ) = (F * Fᴴ) * P) :
    Fᴴ * (P * Q) * F = (Fᴴ * P * F) * (Fᴴ * Q * F) := by
  calc Fᴴ * (P * Q) * F = (Fᴴ * F) * Fᴴ * (P * Q) * F := by rw [hF, Matrix.one_mul]
    _ = Fᴴ * ((F * Fᴴ) * P) * Q * F := by simp only [Matrix.mul_assoc]
    _ = Fᴴ * (P * (F * Fᴴ)) * Q * F := by rw [hc]
    _ = (Fᴴ * P * F) * (Fᴴ * Q * F) := by simp only [Matrix.mul_assoc]

/-- `(1 ⊗ E)† (V ⊗ 1) = (V ⊗ 1) (1 ⊗ E)†`. -/
theorem conjTranspose_one_kronecker_mul_kronecker_one {Z Z' X Y : Type*} [Fintype Z]
    [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (E : Matrix X Y ℂ) (V : Matrix Z' Z ℂ) :
    ((1 : Matrix Z' Z' ℂ) ⊗ₖ E)ᴴ * (V ⊗ₖ (1 : Matrix X X ℂ)) =
      (V ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ E)ᴴ := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- `(W ⊗ 1) (1 ⊗ E) = (1 ⊗ E) (W ⊗ 1)`. -/
theorem kronecker_one_mul_one_kronecker {Z Z' X Y : Type*} [Fintype Z]
    [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (E : Matrix X Y ℂ) (W : Matrix Z Z' ℂ) :
    (W ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix Z' Z' ℂ) ⊗ₖ E) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ E) * (W ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Center maps pass through the compression `F† (·) F`, `F = 1 ⊗ E`. -/
theorem sandwich {Z Z' X Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (E : Matrix X Y ℂ)
    (V : Matrix Z' Z ℂ) (W : Matrix Z Z' ℂ) (P : Matrix (Z × X) (Z × X) ℂ) :
    ((1 : Matrix Z' Z' ℂ) ⊗ₖ E)ᴴ *
        ((V ⊗ₖ (1 : Matrix X X ℂ)) * P * (W ⊗ₖ (1 : Matrix X X ℂ))) *
        ((1 : Matrix Z' Z' ℂ) ⊗ₖ E) =
      (V ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ E)ᴴ * P * ((1 : Matrix Z Z ℂ) ⊗ₖ E)) *
        (W ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  calc ((1 : Matrix Z' Z' ℂ) ⊗ₖ E)ᴴ *
          ((V ⊗ₖ (1 : Matrix X X ℂ)) * P * (W ⊗ₖ (1 : Matrix X X ℂ))) *
          ((1 : Matrix Z' Z' ℂ) ⊗ₖ E)
        = (((1 : Matrix Z' Z' ℂ) ⊗ₖ E)ᴴ * (V ⊗ₖ (1 : Matrix X X ℂ))) * P *
            ((W ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix Z' Z' ℂ) ⊗ₖ E)) := by
          simp only [Matrix.mul_assoc]
    _ = ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ E)ᴴ) * P *
            (((1 : Matrix Z Z ℂ) ⊗ₖ E) * (W ⊗ₖ (1 : Matrix Y Y ℂ))) := by
          rw [conjTranspose_one_kronecker_mul_kronecker_one, kronecker_one_mul_one_kronecker]
    _ = (V ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ E)ᴴ * P * ((1 : Matrix Z Z ℂ) ⊗ₖ E)) *
        (W ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          simp only [Matrix.mul_assoc]

end LAppSymExtAAux

/-! ### Permutations of the sites -/

section Perm

variable {Z ι : Type*} {k : ℕ}

/-- The permutation `σ` of the `k` sites (QIT's `permEquiv`), acting trivially on the center. -/
def sitePermEquiv (σ : Equiv.Perm (Fin k)) : Z × TensorPower ι k ≃ Z × TensorPower ι k :=
  Equiv.prodCongr (Equiv.refl Z) (permEquiv k σ)

theorem sitePermEquiv_apply (σ : Equiv.Perm (Fin k)) (z : Z) (x : TensorPower ι k) :
    sitePermEquiv (Z := Z) (ι := ι) σ (z, x) = (z, permEquiv (a := ι) k σ x) :=
  rfl

/-- **Invariance under the permutations of the sites.** The paper's tests "are invariant under
permutations within each earlier list of `k` wires": `A (z, σ·x) (z', σ·x') = A (z, x) (z', x')`
for every permutation `σ` of the sites (`sitePermInvariant_iff`). -/
def SitePermInvariant (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin k),
    A.submatrix (sitePermEquiv (Z := Z) (ι := ι) σ) (sitePermEquiv (Z := Z) (ι := ι) σ) = A

variable {A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}

theorem SitePermInvariant.apply (hA : SitePermInvariant A) (σ : Equiv.Perm (Fin k)) (z : Z)
    (x : TensorPower ι k) (z' : Z) (x' : TensorPower ι k) :
    A (z, permEquiv (a := ι) k σ x) (z', permEquiv (a := ι) k σ x') = A (z, x) (z', x') :=
  congrFun (congrFun (hA σ) (z, x)) (z', x')

theorem sitePermInvariant_iff :
    SitePermInvariant A ↔
      ∀ (σ : Equiv.Perm (Fin k)) (z : Z) (x : TensorPower ι k) (z' : Z) (x' : TensorPower ι k),
        A (z, permEquiv (a := ι) k σ x) (z', permEquiv (a := ι) k σ x') = A (z, x) (z', x') :=
  ⟨fun hA => hA.apply, fun h σ => Matrix.ext fun i j => h σ i.1 i.2 j.1 j.2⟩

/-- The block of `A` at the center entries `(z, z')`. -/
def centerBlock (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) (z z' : Z) :
    Matrix (TensorPower ι k) (TensorPower ι k) ℂ :=
  Matrix.of fun x x' => A (z, x) (z', x')

/-- Invariance is blockwise in the center: every block `A_{z z'}` commutes with the permutations
of the sites. Hence any blockwise operation on the center (a partial trace or partial transpose on
a factor of `Z`, a center product) keeps invariance. -/
theorem sitePermInvariant_iff_centerBlock :
    SitePermInvariant A ↔
      ∀ (z z' : Z) (σ : Equiv.Perm (Fin k)),
        (centerBlock A z z').submatrix (permEquiv (a := ι) k σ) (permEquiv (a := ι) k σ) =
          centerBlock A z z' := by
  rw [sitePermInvariant_iff]
  exact ⟨fun h z z' σ => Matrix.ext fun x x' => h σ z x z' x',
    fun h σ z x z' x' => congrFun (congrFun (h z z' σ) x) x'⟩

theorem SitePermInvariant.zero :
    SitePermInvariant (0 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :=
  sitePermInvariant_iff.2 fun _ _ _ _ _ => rfl

theorem SitePermInvariant.add (hA : SitePermInvariant A) (hB : SitePermInvariant B) :
    SitePermInvariant (A + B) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.add_apply, Matrix.add_apply, hA.apply, hB.apply]

theorem SitePermInvariant.neg (hA : SitePermInvariant A) : SitePermInvariant (-A) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.neg_apply, Matrix.neg_apply, hA.apply]

theorem SitePermInvariant.sub (hA : SitePermInvariant A) (hB : SitePermInvariant B) :
    SitePermInvariant (A - B) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.sub_apply, Matrix.sub_apply, hA.apply, hB.apply]

theorem SitePermInvariant.smul (c : ℂ) (hA : SitePermInvariant A) : SitePermInvariant (c • A) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.smul_apply, Matrix.smul_apply, hA.apply]

theorem SitePermInvariant.sum {β : Type*} {s : Finset β}
    {F : β → Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (h : ∀ b ∈ s, SitePermInvariant (F b)) : SitePermInvariant (∑ b ∈ s, F b) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun b hb => (h b hb).apply σ z x z' x'

theorem SitePermInvariant.conjTranspose (hA : SitePermInvariant A) : SitePermInvariant Aᴴ :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hA.apply]

/-- The partial transpose on the center (QIT `partialTransposeA`) keeps invariance. -/
theorem SitePermInvariant.partialTransposeA (hA : SitePermInvariant A) :
    SitePermInvariant (QIT.partialTransposeA A) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => hA.apply σ z' x z x'

/-- A center operator tensored with a site operator that commutes with the permutations of the
sites is invariant. -/
theorem sitePermInvariant_kronecker (M : Matrix Z Z ℂ)
    {C : Matrix (TensorPower ι k) (TensorPower ι k) ℂ}
    (hC : ∀ σ : Equiv.Perm (Fin k),
      C.submatrix (permEquiv (a := ι) k σ) (permEquiv (a := ι) k σ) = C) :
    SitePermInvariant (M ⊗ₖ C) :=
  sitePermInvariant_iff.2 fun σ z x z' x' => by
    rw [Matrix.kronecker_apply, Matrix.kronecker_apply]
    exact congrArg (M z z' * ·) (congrFun (congrFun (hC σ) x) x')

variable [Fintype Z] [Fintype ι] in
theorem SitePermInvariant.mul (hA : SitePermInvariant A) (hB : SitePermInvariant B) :
    SitePermInvariant (A * B) := fun σ => by
  rw [← Matrix.submatrix_mul_equiv A B _ (sitePermEquiv (Z := Z) (ι := ι) σ) _, hA σ, hB σ]

variable [DecidableEq ι]

theorem sitePermInvariant_kronecker_one (M : Matrix Z Z ℂ) :
    SitePermInvariant (M ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)) :=
  sitePermInvariant_kronecker M fun _ => Matrix.submatrix_one_equiv _

/-- `M ⊗ ∑ₜ G_t` is invariant: for instance the Bell sums `∑ₜ Φ_{center, t}` of `[L14]`. -/
theorem sitePermInvariant_kronecker_siteSum (M : Matrix Z Z ℂ) (G : Matrix ι ι ℂ) :
    SitePermInvariant (M ⊗ₖ siteSum k G) :=
  sitePermInvariant_kronecker M fun σ => siteSum_submatrix_permEquiv k σ G

variable [DecidableEq Z] in
theorem SitePermInvariant.one :
    SitePermInvariant (1 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :=
  fun _ => Matrix.submatrix_one_equiv _

variable [Fintype Z] [DecidableEq Z] [Fintype ι]

theorem SitePermInvariant.pow (hA : SitePermInvariant A) (n : ℕ) : SitePermInvariant (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact SitePermInvariant.one
  | succ n ih => rw [pow_succ]; exact ih.mul hA

theorem SitePermInvariant.inv (hA : SitePermInvariant A) : SitePermInvariant A⁻¹ := fun σ => by
  rw [← Matrix.inv_submatrix_equiv, hA σ]

end Perm

/-! ### The first legs of the pairs -/

section Pair

variable {Z ι : Type*} {k : ℕ}

variable (Z ι k) in
/-- Splitting a word of pairs into its first legs and its second legs, keeping the center:
`Z × (ι × ι)^{⊗k} ≃ (Z × ι^{⊗k}) × ι^{⊗k}` (QIT's `tensorPowerProdEquiv`). -/
def pairSplit : Z × TensorPower (ι × ι) k ≃ (Z × TensorPower ι k) × TensorPower ι k :=
  (Equiv.prodCongr (Equiv.refl Z) (tensorPowerProdEquiv ι ι k)).trans
    (Equiv.prodAssoc Z (TensorPower ι k) (TensorPower ι k)).symm

theorem pairSplit_apply (z : Z) (w : TensorPower (ι × ι) k) :
    pairSplit Z ι k (z, w) =
      ((z, (tensorPowerProdEquiv ι ι k w).1), (tensorPowerProdEquiv ι ι k w).2) :=
  rfl

variable [DecidableEq ι]

/-- `A ⊗ 1` on the extension: `A` acts on the center and the first legs, the identity on the
second legs (the paper's "the tests act on the first legs of this extension"). -/
def pairLift (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    Matrix (Z × TensorPower (ι × ι) k) (Z × TensorPower (ι × ι) k) ℂ :=
  (A ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)).submatrix (pairSplit Z ι k)
    (pairSplit Z ι k)

/-- `B ⊗ 1` on `(ι × ι)^{⊗k}` (no center): `B` on the first legs. -/
def legLift (B : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) :
    Matrix (TensorPower (ι × ι) k) (TensorPower (ι × ι) k) ℂ :=
  (B ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)).submatrix
    (tensorPowerProdEquiv ι ι k) (tensorPowerProdEquiv ι ι k)

theorem pairLift_apply (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) (z : Z)
    (w : TensorPower (ι × ι) k) (z' : Z) (w' : TensorPower (ι × ι) k) :
    pairLift A (z, w) (z', w') =
      A (z, (tensorPowerProdEquiv ι ι k w).1) (z', (tensorPowerProdEquiv ι ι k w').1) *
        (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)
          (tensorPowerProdEquiv ι ι k w).2 (tensorPowerProdEquiv ι ι k w').2 :=
  rfl

theorem legLift_apply (B : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)
    (w w' : TensorPower (ι × ι) k) :
    legLift B w w' =
      B (tensorPowerProdEquiv ι ι k w).1 (tensorPowerProdEquiv ι ι k w').1 *
        (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)
          (tensorPowerProdEquiv ι ι k w).2 (tensorPowerProdEquiv ι ι k w').2 :=
  rfl

theorem pairLift_kronecker (M : Matrix Z Z ℂ) (B : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) :
    pairLift (M ⊗ₖ B) = M ⊗ₖ legLift B := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  rw [pairLift_apply, Matrix.kronecker_apply, Matrix.kronecker_apply, legLift_apply, mul_assoc]

variable [DecidableEq Z] in
theorem pairLift_one :
    pairLift (1 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) = 1 := by
  rw [pairLift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem legLift_one : legLift (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) = 1 := by
  rw [legLift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem pairLift_zero :
    pairLift (0 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) = 0 := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  simp only [pairLift_apply, Matrix.zero_apply, zero_mul]

theorem pairLift_add (A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    pairLift (A + B) = pairLift A + pairLift B := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  simp only [pairLift_apply, Matrix.add_apply, add_mul]

theorem pairLift_neg (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    pairLift (-A) = -pairLift A := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  simp only [pairLift_apply, Matrix.neg_apply, neg_mul]

theorem pairLift_sub (A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    pairLift (A - B) = pairLift A - pairLift B := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  simp only [pairLift_apply, Matrix.sub_apply, sub_mul]

theorem pairLift_smul (c : ℂ) (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    pairLift (c • A) = c • pairLift A := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  simp only [pairLift_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

variable [Fintype Z] [Fintype ι] in
theorem pairLift_mul (A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    pairLift (A * B) = pairLift A * pairLift B := by
  simp only [pairLift]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem pairLift_conjTranspose (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    pairLift Aᴴ = (pairLift A)ᴴ := by
  simp only [pairLift]
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

end Pair

/-! ### The compression to the symmetric extension -/

section Comp

variable {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace LAppSymExtAAux

/-- Invariant operators, lifted to the pairs, are invariant under the permutations of the pairs. -/
theorem pairLift_apply_permEquiv {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) (σ : Equiv.Perm (Fin k)) (z : Z) (w : TensorPower (ι × ι) k)
    (z' : Z) (w' : TensorPower (ι × ι) k) :
    pairLift A (z, permEquiv (a := ι × ι) k σ w) (z', permEquiv (a := ι × ι) k σ w') =
      pairLift A (z, w) (z', w') := by
  have h1 : ∀ b b' : TensorPower ι k,
      (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) (permEquiv (a := ι) k σ b)
          (permEquiv (a := ι) k σ b') =
        (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) b b' := by
    intro b b'
    by_cases h : b = b'
    · subst h
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have h' : permEquiv (a := ι) k σ b ≠ permEquiv (a := ι) k σ b' :=
        fun h'' => h ((permEquiv (a := ι) k σ).injective h'')
      rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h']
  have h2 : ∀ u : TensorPower (ι × ι) k,
      (tensorPowerProdEquiv ι ι k (permEquiv (a := ι × ι) k σ u)).1 =
        permEquiv (a := ι) k σ (tensorPowerProdEquiv ι ι k u).1 := fun u => by
    rw [tensorPowerProdEquiv_permEquiv]
  have h3 : ∀ u : TensorPower (ι × ι) k,
      (tensorPowerProdEquiv ι ι k (permEquiv (a := ι × ι) k σ u)).2 =
        permEquiv (a := ι) k σ (tensorPowerProdEquiv ι ι k u).2 := fun u => by
    rw [tensorPowerProdEquiv_permEquiv]
  rw [pairLift_apply, pairLift_apply, h2, h2, h3, h3, hA.apply, h1]

/-- For invariant `A`, `pairLift A` commutes with `1 ⊗ P_σ`. -/
theorem pairLift_commute_perm {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) (σ : Equiv.Perm (Fin k)) :
    pairLift A * ((1 : Matrix Z Z ℂ) ⊗ₖ permutationMatrix (a := ι × ι) k σ) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ permutationMatrix (a := ι × ι) k σ) * pairLift A := by
  ext ⟨z, w⟩ ⟨z', w'⟩
  have h1 : ∑ y, pairLift A (z, w) (z', y) * permutationMatrix (a := ι × ι) k σ y w' =
      pairLift A (z, w) (z', (permEquiv (a := ι × ι) k σ).symm w') := by
    rw [Fintype.sum_eq_single ((permEquiv (a := ι × ι) k σ).symm w')]
    · have he : permEquiv (a := ι × ι) k σ ((permEquiv (a := ι × ι) k σ).symm w') = w' :=
        Equiv.apply_symm_apply _ _
      rw [permutationMatrix_apply', if_pos he, mul_one]
    · intro y hy
      have hne : permEquiv (a := ι × ι) k σ y ≠ w' := fun h =>
        hy (by rw [← h, Equiv.symm_apply_apply])
      rw [permutationMatrix_apply', if_neg hne, mul_zero]
  have h2 : ∑ x, permutationMatrix (a := ι × ι) k σ w x * pairLift A (z, x) (z', w') =
      pairLift A (z, permEquiv (a := ι × ι) k σ w) (z', w') := by
    rw [Fintype.sum_eq_single (permEquiv (a := ι × ι) k σ w)]
    · have he : permEquiv (a := ι × ι) k σ w = permEquiv (a := ι × ι) k σ w := rfl
      rw [permutationMatrix_apply', if_pos he, one_mul]
    · intro x hx
      have hne : permEquiv (a := ι × ι) k σ w ≠ x := fun h => hx h.symm
      rw [permutationMatrix_apply', if_neg hne, zero_mul]
  rw [mul_one_kronecker_apply, one_kronecker_mul_apply, h1, h2,
    ← pairLift_apply_permEquiv hA σ z w z' ((permEquiv (a := ι × ι) k σ).symm w'),
    Equiv.apply_symm_apply]

/-- `1 ⊗ Π_sym = (k!)⁻¹ ∑_σ 1 ⊗ P_σ`. -/
theorem one_kronecker_symProj_eq :
    ((1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := ι × ι) k) =
      ((Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin k), ((1 : Matrix Z Z ℂ) ⊗ₖ permutationMatrix (a := ι × ι) k σ) := by
  rw [symmetricProjectionMatrix_eq_perm_average]
  ext ⟨z, x⟩ ⟨z', x'⟩
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- For invariant `A`, `pairLift A` commutes with `1 ⊗ Π_sym`. -/
theorem pairLift_commute_symProj {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) :
    pairLift A * ((1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := ι × ι) k) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := ι × ι) k) * pairLift A := by
  rw [one_kronecker_symProj_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => pairLift_commute_perm hA σ

/-- `F† F = 1` for `F = 1 ⊗ E`. -/
theorem oneKronE_gram :
    ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_kronecker_one]

/-- `F F† = 1 ⊗ Π_sym` for `F = 1 ⊗ E`. -/
theorem oneKronE_proj :
    ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ =
      (1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := ι × ι) k := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  exact congrArg (fun M => (1 : Matrix Z Z ℂ) ⊗ₖ M)
    (ICO.MHSymmetric.occupationEmbedding_projection (a := ι × ι) k)

/-- For invariant `A`, `pairLift A` commutes with the range projection `F F†`. -/
theorem pairLift_mul_range {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) :
    pairLift A *
        (((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ) =
      (((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ) *
        pairLift A := by
  rw [oneKronE_proj]
  exact pairLift_commute_symProj hA

end LAppSymExtAAux

/-- The compression without center: `E† (B ⊗ 1) E` on `Sym^k(ℂ^ι ⊗ ℂ^ι)`, in the occupation basis,
with `E = ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k`. -/
def symLegComp (B : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) :
    Matrix (TensorPowerProfile (ι × ι) k) (TensorPowerProfile (ι × ι) k) ℂ :=
  (ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ * legLift B *
    ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k

/-- **The compression to the symmetric extension**: `C(A) = F† (A ⊗ 1) F` on
`ℂ^Z ⊗ Sym^k(ℂ^ι ⊗ ℂ^ι)`, with `F = 1_Z ⊗ E` and `E = ICO.MHSymmetric.occupationEmbedding k`. For
invariant operators it is a faithful unital `*`-homomorphism (`symExtComp_mul_of_left`,
`symExtComp_eq_zero_iff`), and `Tr(O ρ)` is a mixture of expectations of `C(O)`
(`symExt_ensemble` in `LAppSymExt`). Same compression as `symBellSum_eq_compression` of
`LAppGaussMoments`. -/
def symExtComp (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    Matrix (Z × TensorPowerProfile (ι × ι) k) (Z × TensorPowerProfile (ι × ι) k) ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ * pairLift A *
    ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)

theorem symExtComp_eq (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp A =
      ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k)ᴴ * pairLift A *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι × ι) k) :=
  rfl

/-- The compression acts blockwise in the center: `C(A)_{z z'} = E† (A_{z z'} ⊗ 1) E`. -/
theorem symExtComp_apply (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) (z : Z)
    (p : TensorPowerProfile (ι × ι) k) (z' : Z) (p' : TensorPowerProfile (ι × ι) k) :
    symExtComp A (z, p) (z', p') = symLegComp (centerBlock A z z') p p' := by
  rw [symExtComp, symLegComp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    LAppSymExtAAux.mul_one_kronecker_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [LAppSymExtAAux.one_kronecker_mul_apply, Matrix.mul_apply]
  rfl

/-- A center operator passes through the compression: `C(M ⊗ B) = M ⊗ E† (B ⊗ 1) E`. -/
theorem symExtComp_kronecker (M : Matrix Z Z ℂ) (B : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) :
    symExtComp (M ⊗ₖ B) = M ⊗ₖ symLegComp B := by
  rw [symExtComp, pairLift_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    symLegComp]

theorem symLegComp_one : symLegComp (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ) = 1 := by
  rw [symLegComp, legLift_one, Matrix.mul_one, ICO.MHSymmetric.occupationEmbedding_gram]

/-- The compression is unital. -/
theorem symExtComp_one :
    symExtComp (1 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) = 1 := by
  rw [symExtComp, pairLift_one, Matrix.mul_one, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_kronecker_one]

/-- Center operators are unchanged: `C(M ⊗ 1) = M ⊗ 1`. -/
theorem symExtComp_kronecker_one (M : Matrix Z Z ℂ) :
    symExtComp (M ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)) = M ⊗ₖ 1 := by
  rw [symExtComp_kronecker, symLegComp_one]

theorem symExtComp_zero :
    symExtComp (0 : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) = 0 := by
  simp only [symExtComp, pairLift_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem symExtComp_add (A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (A + B) = symExtComp A + symExtComp B := by
  simp only [symExtComp, pairLift_add, Matrix.mul_add, Matrix.add_mul]

theorem symExtComp_neg (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (-A) = -symExtComp A := by
  simp only [symExtComp, pairLift_neg, Matrix.mul_neg, Matrix.neg_mul]

theorem symExtComp_sub (A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (A - B) = symExtComp A - symExtComp B := by
  simp only [symExtComp, pairLift_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem symExtComp_smul (c : ℂ) (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (c • A) = c • symExtComp A := by
  simp only [symExtComp, pairLift_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem symExtComp_sum {β : Type*} (s : Finset β)
    (F : β → Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (∑ b ∈ s, F b) = ∑ b ∈ s, symExtComp (F b) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, symExtComp_zero]
  | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, symExtComp_add, ih]

theorem symExtComp_conjTranspose (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp Aᴴ = (symExtComp A)ᴴ := by
  simp only [symExtComp, pairLift_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem symExtComp_isHermitian {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : A.IsHermitian) : (symExtComp A).IsHermitian := by
  rw [Matrix.IsHermitian, ← symExtComp_conjTranspose, hA.eq]

/-- The compression is positive (no invariance needed). -/
theorem symExtComp_posSemidef {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : A.PosSemidef) : (symExtComp A).PosSemidef := by
  have h1 : (A ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)).PosSemidef :=
    hA.kronecker Matrix.PosSemidef.one
  have h2 : (pairLift A).PosSemidef := h1.submatrix (pairSplit Z ι k)
  rw [symExtComp_eq]
  exact h2.conjTranspose_mul_mul_same _

/-- The compression is monotone for the Loewner order (no invariance needed). -/
theorem symExtComp_mono {A B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (h : A ≤ B) : symExtComp A ≤ symExtComp B := by
  rw [Matrix.le_iff] at h ⊢
  rw [← symExtComp_sub]
  exact symExtComp_posSemidef h

/-- The partial transpose on the center commutes with the compression. -/
theorem symExtComp_partialTransposeA
    (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (QIT.partialTransposeA A) = QIT.partialTransposeA (symExtComp A) := by
  ext ⟨z, p⟩ ⟨z', p'⟩
  rw [symExtComp_apply, QIT.partialTransposeA_apply, symExtComp_apply]
  rfl

/-- **Center maps commute with the compression** ("`V` acts on disjoint registers, so it commutes
with the compression", `[L18](5)`). No invariance is needed, and the center may change
(`V : Z' ← Z`, `W : Z ← Z'`). -/
theorem symExtComp_center_mul {Z' : Type*} [Fintype Z'] [DecidableEq Z'] (V : Matrix Z' Z ℂ)
    (W : Matrix Z Z' ℂ) (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp ((V ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)) * A *
        (W ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ))) =
      (V ⊗ₖ (1 : Matrix (TensorPowerProfile (ι × ι) k) (TensorPowerProfile (ι × ι) k) ℂ)) *
          symExtComp A *
        (W ⊗ₖ (1 : Matrix (TensorPowerProfile (ι × ι) k) (TensorPowerProfile (ι × ι) k) ℂ)) := by
  have hL : pairLift ((V ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ)) * A *
      (W ⊗ₖ (1 : Matrix (TensorPower ι k) (TensorPower ι k) ℂ))) =
      (V ⊗ₖ (1 : Matrix (TensorPower (ι × ι) k) (TensorPower (ι × ι) k) ℂ)) * pairLift A *
        (W ⊗ₖ (1 : Matrix (TensorPower (ι × ι) k) (TensorPower (ι × ι) k) ℂ)) := by
    ext ⟨z, w⟩ ⟨z', w'⟩
    simp only [pairLift_apply, LAppSymExtAAux.mul_kronecker_one_apply,
      LAppSymExtAAux.kronecker_one_mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [symExtComp_eq, symExtComp_eq, hL]
  exact LAppSymExtAAux.sandwich _ _ _ _

/-- **Multiplicativity, invariant left factor**: `C(A B) = C(A) C(B)` when `A` is invariant (`B`
arbitrary). `A ⊗ 1` commutes with the projection `F F† = 1 ⊗ Π_sym`. -/
theorem symExtComp_mul_of_left {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) (B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ) :
    symExtComp (A * B) = symExtComp A * symExtComp B := by
  rw [symExtComp_eq, symExtComp_eq, symExtComp_eq, pairLift_mul]
  exact LAppSymExtAAux.comp_mul_of_commute _ _ _ LAppSymExtAAux.oneKronE_gram
    (LAppSymExtAAux.pairLift_mul_range hA)

/-- **Multiplicativity, invariant right factor**: `C(A B) = C(A) C(B)` when `B` is invariant (the
adjoint of `symExtComp_mul_of_left`). -/
theorem symExtComp_mul_of_right (A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ)
    {B : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ} (hB : SitePermInvariant B) :
    symExtComp (A * B) = symExtComp A * symExtComp B := by
  rw [← Matrix.conjTranspose_conjTranspose (A * B), Matrix.conjTranspose_mul,
    symExtComp_conjTranspose, symExtComp_mul_of_left hB.conjTranspose, Matrix.conjTranspose_mul,
    ← symExtComp_conjTranspose, ← symExtComp_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

theorem symExtComp_pow {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) (n : ℕ) : symExtComp (A ^ n) = symExtComp A ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, symExtComp_one]
  | succ n ih => rw [pow_succ, pow_succ, symExtComp_mul_of_left (hA.pow n), ih]

/-- **Inverses pass through the compression** (paper: `eq:invcompression` is used on the
compressed side): `C(A⁻¹) = C(A)⁻¹` for invariant invertible `A`. -/
theorem symExtComp_inv {A : Matrix (Z × TensorPower ι k) (Z × TensorPower ι k) ℂ}
    (hA : SitePermInvariant A) (hdet : IsUnit A.det) :
    symExtComp A⁻¹ = (symExtComp A)⁻¹ := by
  have h : symExtComp A * symExtComp A⁻¹ = 1 := by
    rw [← symExtComp_mul_of_left hA, Matrix.mul_nonsing_inv A hdet, symExtComp_one]
  exact (Matrix.inv_eq_right_inv h).symm

end Comp

end

end Indefinite.LApp
