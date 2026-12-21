import Indefinite.PBTGroupAlgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RepresentationTheory.Basic
import QIT.Symmetry.SymmetricSubspace

/-!
# PBT track 2: permutation representations and Jucys–Murphy weight spaces

* **Plan.** Tier C outline, Part 5.11, row `PBTPermRep`: "site-permutation
  representation on `(ℂ^h)^{⊗k}` and on finite unitary representations; JM operators are
  Hermitian and commute; joint eigenspaces (Mathlib `JointEigenspace`)". It serves the external
  results X1 (one-sided PBT spectrum, `PortBound`) and X2 (two-sided, `PortBoundTwoSided`) of
  Part 6 along the Okounkov–Vershik route, and replaces the representation-theoretic part of
  `LAppJMElements` and `LAppGTAlgebra` in the `LAppYoung*` track (lower-bound appendix outline,
  Part 3 item E1, requirements (R1)–(R2), and §5.1).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): `h(V†V − I)` on the one-hole space "sums the transpositions that move the
  missing position", the difference of the transposition sums on all `k` sites and on the
  remaining sites, and "on each Young diagram the sum acts by the total content" (used again in
  Appendix D, `weights.tex`, "the content rule"). The transpositions act on the sites of
  `(ℂ^h)^{⊗k}` (`siteRep`); in every finite-dimensional unitary representation the
  Jucys–Murphy elements act by commuting Hermitian operators (`jmOp`), whose joint eigenspaces
  (`weightSpace`) decompose the space orthogonally. The later modules identify the joint
  eigenvalues (the weights) with content vectors of standard tableaux.

## Main declarations

* Representations of `S_k` are Mathlib's `Representation ℂ (Equiv.Perm (Fin k)) E`.
  `algRep ρ : ℂ[S_k] →ₐ[ℂ] End E` is the algebra map (`Representation.asAlgebraHom`), with
  `algRep_ofPerm`, `algRep_transp`.
* `jmOp ρ i = algRep ρ (jm i) = Σ_{j < i} ρ (j i)` (`jmOp_eq_sum`) and
  `transpSumOp ρ = algRep ρ C_k = Σ_i jmOp ρ i` (`transpSumOp_eq_sum`). The `jmOp ρ i` commute
  pairwise (`jmOp_commute`); `ρ σ` commutes with `jmOp ρ i` when `σ` fixes `i` and preserves
  `{j | j < i}` (`commute_jmOp`, `commute_swap_jmOp`); `transpSumOp ρ` commutes with every `ρ σ`
  (`transpSumOp_commute`).
* `weightSpace ρ α = ⨅ i, eigenspace (jmOp ρ i) (α i)`, the joint eigenspace of a weight
  `α : Fin k → ℂ`, and `IsWeight ρ α` (it is nonzero): `mem_weightSpace_iff`,
  `mem_weightSpace_of_commute` (operators commuting with every `X_i` preserve weight spaces),
  `transpSumOp_apply_of_mem` (`C_k` acts on `weightSpace ρ α` by `Σ_i α i`).
* `restrictRep ρ`, the restriction from `S_{k+1}` to `S_k` along `castPerm`:
  `jmOp_restrictRep` (`jmOp (restrictRep ρ) i = jmOp ρ i.castSucc`), `weightSpace_le_restrictRep`,
  `IsWeight.restrict`, `transpSumOp_succ` (`C_{k+1} = C_k + X_{k+1}`),
  `commute_restrictRep_jmOp_last`.
* `IsUnitaryRep ρ` (every `ρ σ` preserves the inner product) on a complex inner-product space:
  `inner_map_left`, `norm_map`, `adjoint_eq`, `isSymmetric_swap`, **`isSymmetric_jmOp`** (the
  Jucys–Murphy operators are Hermitian), `isSymmetric_transpSumOp`, `restrict`, and the
  hypotheses of `PBTCoxeter`'s `IsH2.ofIsometry`/`IsH2.ofAlgHom` in their exact shapes
  (`inner_algRep_ofPerm`, `isSymmetric_algRep_transp`); the joint-eigenspace decomposition
  **`iSup_weightSpace_eq_top`**, **`orthogonalFamily_weightSpace`**, **`isInternal_weightSpace`**,
  `inner_eq_zero_of_ne`; real weights **`conj_weight`**; finitely many weights
  **`finite_setOf_isWeight`**, and at least one on a nonzero space (`exists_isWeight`).
* The site-permutation representation `siteRep a k` on `(ℂ^a)^{⊗k} = EuclideanSpace ℂ (Fin k → a)`
  (`a = Fin h` gives the paper's `(ℂ^h)^{⊗k}`), `(σ • ψ)(x) = ψ (x ∘ σ)`:
  **`siteRep_isUnitary`**, `siteRep_single`; its matrix `siteMatrix a k σ` (the permutation matrix
  of `wordPerm a k σ : x ↦ x ∘ σ`) with `siteMatrix_apply`, `siteMatrix_one`, `siteMatrix_mul`,
  `siteMatrix_conjTranspose`, `toEuclideanLin_siteMatrix`, and the bridge to QIT's tensor-power
  permutation matrices **`permutationMatrix_eq_submatrix`** (so averages of QIT
  `permutationMatrix`, e.g. `symmetricProjectionMatrix`, are images of elements of `ℂ[S_k]`).

## Conventions

* Indices are 0-based, as in `PBTGroupAlgebra`: a weight `α : Fin k → ℂ` lists the eigenvalues of
  `jm 0, …, jm (k − 1)` (the paper's `X_1, …, X_k`), so `α 0 = 0` for a weight of `S_{k+1}`
  (`jmOp_zero`).
* Weights are complex-valued, as in `PBTTableaux` (`obstruction_of_not_addable`) and `PBTCoxeter`;
  for a unitary representation they are real (`conj_weight`), and the later modules show that
  they are content vectors (integers).
* The site action moves the letter at site `i` to site `σ i`: `σ • |x⟩ = |x ∘ σ⁻¹⟩`
  (`siteRep_single`). Transpositions are involutions, so for the Jucys–Murphy operators the
  direction is immaterial. QIT's `permutationMatrix k σ` acts on coordinates by `x ↦ x ∘ σ⁻¹`, so
  it corresponds to `siteMatrix a k σ⁻¹`.
* Unitarity is a hypothesis `hρ : IsUnitaryRep ρ`; finite dimension is `[FiniteDimensional ℂ E]`,
  assumed only where needed.

## Consumers

`PBTWeightsLocal` (the local weight rules; it applies `IsH2.ofIsometry (algRep ρ)
hρ.inner_algRep_ofPerm`, reads `jmOp ρ j = algRep ρ (jm j)` (`algRep_jm`), and uses
`mem_weightSpace_iff`, `commute_swap_jmOp`, `jmOp_zero`, `conj_weight`, `inner_eq_zero_of_ne`),
then `PBTContentVectors` (induction on `k` through `restrictRep`), `PBTShapeProjections`
(orthogonal projections onto sums of weight spaces, `isInternal_weightSpace`), `PBTInduced`,
`PBTFirstRow` and `PBTOneHole` (`siteRep`, `siteMatrix`, `jmOp_last`, the QIT bridge).
-/

namespace Indefinite
namespace PBT

open Finset Module.End
open scoped InnerProductSpace Matrix

noncomputable section

/-! ### The algebra map of a representation and the Jucys–Murphy operators -/

section Algebraic

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Equiv.Perm (Fin k)) E)

/-- The algebra map `ℂ[S_k] → End E` extending a representation `ρ` of `S_k` (Mathlib's
`Representation.asAlgebraHom`, i.e. `MonoidAlgebra.lift`, see `lift_ofPerm`). -/
def algRep : PermAlg k →ₐ[ℂ] Module.End ℂ E := ρ.asAlgebraHom

@[simp] theorem algRep_ofPerm (σ : Equiv.Perm (Fin k)) : algRep ρ (ofPerm σ) = ρ σ :=
  Representation.asAlgebraHom_of ρ σ

@[simp] theorem algRep_transp (i j : Fin k) : algRep ρ (transp i j) = ρ (Equiv.swap i j) :=
  algRep_ofPerm ρ (Equiv.swap i j)

/-- A transposition acts by an involution. -/
theorem rep_swap_swap_apply (i j : Fin k) (v : E) :
    ρ (Equiv.swap i j) (ρ (Equiv.swap i j) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul ρ, Equiv.swap_mul_self, map_one, Module.End.one_apply]

/-- The Jucys–Murphy operator `X_i = Σ_{j < i} ρ (j i)` of `ρ` (0-based, as `jm`). -/
def jmOp (i : Fin k) : Module.End ℂ E := algRep ρ (jm i)

@[simp] theorem algRep_jm (i : Fin k) : algRep ρ (jm i) = jmOp ρ i := rfl

theorem jmOp_eq_sum (i : Fin k) : jmOp ρ i = ∑ j ∈ Iio i, ρ (Equiv.swap j i) := by
  simp only [jmOp, jm, map_sum, algRep_transp]

/-- The transposition sum `C_k = Σ_i X_i = Σ_{j < i} (j i)` acting on `E`. -/
def transpSumOp : Module.End ℂ E := algRep ρ (transpSum k)

@[simp] theorem algRep_transpSum : algRep ρ (transpSum k) = transpSumOp ρ := rfl

theorem transpSumOp_eq_sum : transpSumOp ρ = ∑ i, jmOp ρ i := by
  simp only [transpSumOp, transpSum, map_sum, jmOp]

/-- The Jucys–Murphy operators commute pairwise. -/
theorem jmOp_commute (i j : Fin k) : Commute (jmOp ρ i) (jmOp ρ j) :=
  (jm_commute i j).map (algRep ρ)

/-- A permutation fixing `i` and preserving `{j | j < i}` commutes with `X_i`. -/
theorem commute_jmOp {σ : Equiv.Perm (Fin k)} {i : Fin k} (hi : σ i = i)
    (hlt : ∀ j, j < i → σ j < i) : Commute (ρ σ) (jmOp ρ i) := by
  simpa only [jmOp, algRep_ofPerm] using (commute_ofPerm_jm hi hlt).map (algRep ρ)

/-- A transposition of two sites on the same side of `i` (and different from `i`) commutes with
`X_i`; for `s_m = (m, m+1)` this is `[s_m, X_i] = 0` for `i ∉ {m, m + 1}`. -/
theorem commute_swap_jmOp {a b i : Fin k} (ha : a ≠ i) (hb : b ≠ i) (hab : a < i ↔ b < i) :
    Commute (ρ (Equiv.swap a b)) (jmOp ρ i) := by
  simpa only [jmOp, algRep_transp] using (commute_transp_jm ha hb hab).map (algRep ρ)

/-- The transposition sum commutes with the whole representation. -/
theorem transpSumOp_commute (σ : Equiv.Perm (Fin k)) : Commute (transpSumOp ρ) (ρ σ) := by
  simpa only [transpSumOp, algRep_ofPerm] using (transpSum_commute k (ofPerm σ)).map (algRep ρ)

/-- The joint eigenspace (*weight space*) of the Jucys–Murphy operators for the weight
`α : Fin k → ℂ`: the vectors `v` with `X_i v = α i • v` for every `i`. This is the
joint-eigenspace form `⨅ i, eigenspace (T i) (α i)` of
`Mathlib.Analysis.InnerProductSpace.JointEigenspace`. -/
def weightSpace (α : Fin k → ℂ) : Submodule ℂ E := ⨅ i, eigenspace (jmOp ρ i) (α i)

/-- `α` is a (joint Jucys–Murphy) *weight* of `ρ`: its weight space is nonzero. -/
def IsWeight (α : Fin k → ℂ) : Prop := weightSpace ρ α ≠ ⊥

variable {ρ}

theorem mem_weightSpace_iff {α : Fin k → ℂ} {v : E} :
    v ∈ weightSpace ρ α ↔ ∀ i, jmOp ρ i v = α i • v := by
  simp only [weightSpace, Submodule.mem_iInf, mem_eigenspace_iff]

theorem jmOp_apply_of_mem {α : Fin k → ℂ} {v : E} (hv : v ∈ weightSpace ρ α) (i : Fin k) :
    jmOp ρ i v = α i • v :=
  mem_weightSpace_iff.mp hv i

theorem isWeight_iff {α : Fin k → ℂ} : IsWeight ρ α ↔ ∃ v ∈ weightSpace ρ α, v ≠ 0 :=
  Submodule.ne_bot_iff _

/-- An operator commuting with every Jucys–Murphy operator preserves each weight space (e.g. the
image of a central element of `ℂ[S_k]`, or `ρ σ` for `σ` commuting with the `X_i`). -/
theorem mem_weightSpace_of_commute {T : Module.End ℂ E} (hT : ∀ i, Commute T (jmOp ρ i))
    {α : Fin k → ℂ} {v : E} (hv : v ∈ weightSpace ρ α) : T v ∈ weightSpace ρ α := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro i
  have h := LinearMap.congr_fun (hT i).eq v
  simp only [Module.End.mul_apply] at h
  rw [← h, hv i, map_smul]

/-- The transposition sum `C_k` acts on the weight space of `α` by the scalar `Σ_i α i`. -/
theorem transpSumOp_apply_of_mem {α : Fin k → ℂ} {v : E} (hv : v ∈ weightSpace ρ α) :
    transpSumOp ρ v = (∑ i, α i) • v := by
  rw [transpSumOp_eq_sum, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => mem_weightSpace_iff.mp hv i

end Algebraic

/-! ### Restriction from `S_{k+1}` to `S_k` -/

section Restrict

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E)

/-- `X_1 = 0` (0-based: `jmOp ρ 0 = 0`), so `α 0 = 0` for every weight of `S_{k+1}`. -/
@[simp] theorem jmOp_zero : jmOp ρ 0 = 0 := by
  rw [jmOp, jm_zero, map_zero]

/-- The last Jucys–Murphy operator `X_{k+1}` is the sum of the transpositions moving the last
site (the paper's "transpositions that move the missing position"). -/
theorem jmOp_last :
    jmOp ρ (Fin.last k) = ∑ j : Fin k, ρ (Equiv.swap j.castSucc (Fin.last k)) := by
  simp only [jmOp, jm_last, map_sum, algRep_transp]

/-- The restriction of a representation of `S_{k+1}` to `S_k`, embedded by `castPerm` as the
stabiliser of `Fin.last k`. -/
def restrictRep : Representation ℂ (Equiv.Perm (Fin k)) E := ρ.comp castPerm

@[simp] theorem restrictRep_apply (σ : Equiv.Perm (Fin k)) :
    restrictRep ρ σ = ρ (castPerm σ) := rfl

theorem algRep_restrictRep : algRep (restrictRep ρ) = (algRep ρ).comp castAlg :=
  algHom_ext_ofPerm fun σ => by
    simp only [algRep_ofPerm, restrictRep_apply, AlgHom.comp_apply, castAlg_ofPerm]

/-- The Jucys–Murphy operators of the restriction are the first `k` ones of `ρ`. -/
theorem jmOp_restrictRep (i : Fin k) : jmOp (restrictRep ρ) i = jmOp ρ i.castSucc := by
  simp only [jmOp, algRep_restrictRep, AlgHom.comp_apply, castAlg_jm]

/-- `C_{k+1} = C_k + X_{k+1}` on `E`. -/
theorem transpSumOp_succ :
    transpSumOp ρ = transpSumOp (restrictRep ρ) + jmOp ρ (Fin.last k) := by
  simp only [transpSumOp, jmOp, transpSum_succ, map_add, algRep_restrictRep, AlgHom.comp_apply]

/-- `X_{k+1}` commutes with the restricted representation. -/
theorem commute_restrictRep_jmOp_last (σ : Equiv.Perm (Fin k)) :
    Commute (restrictRep ρ σ) (jmOp ρ (Fin.last k)) := by
  simpa only [jmOp, algRep_ofPerm, restrictRep_apply] using
    (commute_castPerm_jm_last σ).map (algRep ρ)

/-- A weight vector of `S_{k+1}` is a weight vector of the restriction, with the first `k`
entries of the weight. -/
theorem weightSpace_le_restrictRep (α : Fin (k + 1) → ℂ) :
    weightSpace ρ α ≤ weightSpace (restrictRep ρ) (fun i => α i.castSucc) := by
  intro v hv
  rw [mem_weightSpace_iff] at hv ⊢
  intro i
  rw [jmOp_restrictRep]
  exact hv i.castSucc

variable {ρ} in
/-- The first `k` entries of a weight of `S_{k+1}` form a weight of the restriction. -/
theorem IsWeight.restrict {α : Fin (k + 1) → ℂ} (hα : IsWeight ρ α) :
    IsWeight (restrictRep ρ) (fun i => α i.castSucc) :=
  ne_bot_of_le_ne_bot hα (weightSpace_le_restrictRep ρ α)

end Restrict

/-! ### Unitary representations: Hermitian Jucys–Murphy operators and joint eigenspaces -/

section Unitary

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A representation of `S_k` on a complex inner-product space is *unitary* if every `ρ σ`
preserves the inner product. -/
def IsUnitaryRep (ρ : Representation ℂ (Equiv.Perm (Fin k)) E) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (x y : E), ⟪ρ σ x, ρ σ y⟫_ℂ = ⟪x, y⟫_ℂ

namespace IsUnitaryRep

variable {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}

theorem inner_map_left (hρ : IsUnitaryRep ρ) (σ : Equiv.Perm (Fin k)) (x y : E) :
    ⟪ρ σ x, y⟫_ℂ = ⟪x, ρ σ⁻¹ y⟫_ℂ := by
  calc ⟪ρ σ x, y⟫_ℂ = ⟪ρ σ x, ρ σ (ρ σ⁻¹ y)⟫_ℂ := by rw [Representation.self_inv_apply]
    _ = ⟪x, ρ σ⁻¹ y⟫_ℂ := hρ σ x _

theorem norm_map (hρ : IsUnitaryRep ρ) (σ : Equiv.Perm (Fin k)) (x : E) : ‖ρ σ x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (ρ σ x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hρ σ x x]

/-- The adjoint of `ρ σ` is `ρ σ⁻¹`. -/
theorem adjoint_eq [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) (σ : Equiv.Perm (Fin k)) :
    LinearMap.adjoint (ρ σ) = ρ σ⁻¹ :=
  ((LinearMap.eq_adjoint_iff (ρ σ⁻¹) (ρ σ)).mpr fun x y => by
    rw [hρ.inner_map_left, inv_inv]).symm

/-- Transpositions act by symmetric (Hermitian) operators. -/
theorem isSymmetric_swap (hρ : IsUnitaryRep ρ) (i j : Fin k) :
    (ρ (Equiv.swap i j)).IsSymmetric := fun x y => by
  rw [hρ.inner_map_left, Equiv.swap_inv]

/-- **The Jucys–Murphy operators are Hermitian.** -/
theorem isSymmetric_jmOp (hρ : IsUnitaryRep ρ) (i : Fin k) : (jmOp ρ i).IsSymmetric := by
  rw [jmOp_eq_sum]
  exact LinearMap.isSymmetric_sum _ fun j _ => hρ.isSymmetric_swap j i

theorem isSymmetric_transpSumOp (hρ : IsUnitaryRep ρ) : (transpSumOp ρ).IsSymmetric := by
  rw [transpSumOp_eq_sum]
  exact LinearMap.isSymmetric_sum _ fun i _ => hρ.isSymmetric_jmOp i

/-- Unitarity through the algebra map, in the shape of the hypothesis of `PBTCoxeter`'s
`IsH2.ofIsometry`. -/
theorem inner_algRep_ofPerm (hρ : IsUnitaryRep ρ) (σ : Equiv.Perm (Fin k)) (x y : E) :
    inner ℂ (algRep ρ (ofPerm σ) x) (algRep ρ (ofPerm σ) y) = inner ℂ x y := by
  rw [algRep_ofPerm]
  exact hρ σ x y

/-- Transpositions act symmetrically through the algebra map, in the shape of the hypothesis of
`PBTCoxeter`'s `IsH2.ofAlgHom`. -/
theorem isSymmetric_algRep_transp (hρ : IsUnitaryRep ρ) (i j : Fin k) :
    LinearMap.IsSymmetric (algRep ρ (transp i j)) := by
  rw [algRep_transp]
  exact hρ.isSymmetric_swap i j

/-- The restriction of a unitary representation is unitary. -/
theorem restrict {ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E} (hρ : IsUnitaryRep ρ) :
    IsUnitaryRep (restrictRep ρ) :=
  fun σ => hρ (castPerm σ)

/-- **The joint eigenspaces exhaust the space** (Mathlib
`LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`). -/
theorem iSup_weightSpace_eq_top [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    ⨆ α, weightSpace ρ α = ⊤ :=
  LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hρ.isSymmetric_jmOp
    fun i j _ => jmOp_commute ρ i j

/-- **The weight spaces are mutually orthogonal** (Mathlib
`LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces`). -/
theorem orthogonalFamily_weightSpace (hρ : IsUnitaryRep ρ) :
    OrthogonalFamily ℂ (fun α : Fin k → ℂ => weightSpace ρ α)
      fun α => (weightSpace ρ α).subtypeₗᵢ :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hρ.isSymmetric_jmOp

/-- **`E` is the internal direct sum of the weight spaces** (Mathlib
`LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute`). -/
theorem isInternal_weightSpace [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    DirectSum.IsInternal (weightSpace ρ) :=
  LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hρ.isSymmetric_jmOp
    fun i j _ => jmOp_commute ρ i j

/-- Vectors of different weights are orthogonal. -/
theorem inner_eq_zero_of_ne (hρ : IsUnitaryRep ρ) {α β : Fin k → ℂ} {v w : E}
    (hv : v ∈ weightSpace ρ α) (hw : w ∈ weightSpace ρ β) (hαβ : α ≠ β) : ⟪v, w⟫_ℂ = 0 :=
  hρ.orthogonalFamily_weightSpace hαβ ⟨v, hv⟩ ⟨w, hw⟩

/-- **The weights of a unitary representation are real.** -/
theorem conj_weight (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} (hα : IsWeight ρ α) (i : Fin k) :
    starRingEnd ℂ (α i) = α i := by
  obtain ⟨v, hv, hv0⟩ := isWeight_iff.mp hα
  have h := hρ.isSymmetric_jmOp i v v
  rw [mem_weightSpace_iff.mp hv i, inner_smul_left, inner_smul_right] at h
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv0) h

/-- **A unitary representation has finitely many weights** (the weight spaces are independent). -/
theorem finite_setOf_isWeight [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    {α : Fin k → ℂ | IsWeight ρ α}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep hρ.orthogonalFamily_weightSpace.independent

/-- A unitary representation on a nonzero space has a weight. -/
theorem exists_isWeight [FiniteDimensional ℂ E] [Nontrivial E] (hρ : IsUnitaryRep ρ) :
    ∃ α, IsWeight ρ α := by
  by_contra h
  have hbot : ∀ α, weightSpace ρ α = ⊥ := fun α => by
    by_contra hα
    exact h ⟨α, hα⟩
  have htop := hρ.iSup_weightSpace_eq_top
  simp only [hbot, iSup_bot] at htop
  exact bot_ne_top htop

end IsUnitaryRep

end Unitary

/-! ### The site-permutation representation on `(ℂ^a)^{⊗k}` -/

section Site

variable (a : Type*) (k : ℕ)

/-- Relabelling the sites of a word `x : Fin k → a` by `σ`: `x ↦ x ∘ σ`. It reverses products
(`wordPerm_mul`). -/
def wordPerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → a) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

@[simp] theorem wordPerm_apply (σ : Equiv.Perm (Fin k)) (x : Fin k → a) :
    wordPerm a k σ x = x ∘ σ := rfl

theorem wordPerm_one : wordPerm a k 1 = 1 := Equiv.ext fun _ => rfl

theorem wordPerm_mul (σ τ : Equiv.Perm (Fin k)) :
    wordPerm a k (σ * τ) = wordPerm a k τ * wordPerm a k σ := Equiv.ext fun _ => rfl

theorem wordPerm_inv (σ : Equiv.Perm (Fin k)) : (wordPerm a k σ)⁻¹ = wordPerm a k σ⁻¹ :=
  Equiv.ext fun _ => rfl

/-- The site-permutation representation of `S_k` on `(ℂ^a)^{⊗k} = ℓ²(Fin k → a)` (for
`a = Fin h`, the paper's `(ℂ^h)^{⊗k}`): `(σ • ψ)(x) = ψ (x ∘ σ)`. On the standard basis,
`σ • |x⟩ = |x ∘ σ⁻¹⟩`: the letter at site `i` moves to site `σ i` (`siteRep_single`). -/
def siteRep : Representation ℂ (Equiv.Perm (Fin k)) (EuclideanSpace ℂ (Fin k → a)) where
  toFun σ :=
    { toFun := fun ψ => WithLp.toLp 2 fun x => ψ (x ∘ σ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' := fun _ _ => LinearMap.ext fun _ => rfl

@[simp] theorem siteRep_apply (σ : Equiv.Perm (Fin k)) (ψ : EuclideanSpace ℂ (Fin k → a))
    (x : Fin k → a) : siteRep a k σ ψ x = ψ (x ∘ σ) := rfl

section SiteMatrix

variable [DecidableEq a]

/-- On basis vectors: `σ • |y⟩ = |y ∘ σ⁻¹⟩`. -/
theorem siteRep_single (σ : Equiv.Perm (Fin k)) (y : Fin k → a) (c : ℂ) :
    siteRep a k σ (EuclideanSpace.single y c) = EuclideanSpace.single (y ∘ σ.symm) c := by
  ext x
  simp only [siteRep_apply, PiLp.single_apply, Equiv.eq_comp_symm]

/-- The matrix of `siteRep a k σ` in the standard basis (`toEuclideanLin_siteMatrix`): the
permutation matrix of `wordPerm a k σ`, whose `(x, y)` entry is `1` iff `x ∘ σ = y`
(`siteMatrix_apply`). -/
def siteMatrix (σ : Equiv.Perm (Fin k)) : Matrix (Fin k → a) (Fin k → a) ℂ :=
  (wordPerm a k σ).permMatrix ℂ

theorem siteMatrix_apply (σ : Equiv.Perm (Fin k)) (x y : Fin k → a) :
    siteMatrix a k σ x y = if x ∘ σ = y then 1 else 0 := by
  simp [siteMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem siteMatrix_one : siteMatrix a k 1 = 1 := by
  rw [siteMatrix, wordPerm_one, Matrix.permMatrix_one]

theorem siteMatrix_conjTranspose (σ : Equiv.Perm (Fin k)) :
    (siteMatrix a k σ)ᴴ = siteMatrix a k σ⁻¹ := by
  rw [siteMatrix, Matrix.conjTranspose_permMatrix, wordPerm_inv]
  rfl

/-- **Bridge to QIT.** On the recursive tensor power `QIT.TensorPower a k ≃ (Fin k → a)`
(`QIT.tensorPowerEquiv`), QIT's tensor-factor permutation matrix of `σ` is `siteMatrix a k σ⁻¹`
(QIT's convention acts on coordinates by `x ↦ x ∘ σ⁻¹`, see `QIT.tensorPowerEquiv_permEquiv`). -/
theorem permutationMatrix_eq_submatrix (σ : Equiv.Perm (Fin k)) :
    QIT.permutationMatrix (a := a) k σ =
      (siteMatrix a k σ⁻¹).submatrix (QIT.tensorPowerEquiv k) (QIT.tensorPowerEquiv k) := by
  ext x y
  have h : QIT.permEquiv (a := a) k σ x = y ↔
      QIT.tensorPowerEquiv k x ∘ ⇑σ⁻¹ = QIT.tensorPowerEquiv k y := by
    rw [← (QIT.tensorPowerEquiv k).apply_eq_iff_eq, QIT.tensorPowerEquiv_permEquiv]
    rfl
  simp only [Matrix.submatrix_apply, siteMatrix_apply, QIT.permutationMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, h]

end SiteMatrix

variable [Fintype a]

/-- **The site-permutation representation is unitary.** -/
theorem siteRep_isUnitary : IsUnitaryRep (siteRep a k) := by
  intro σ ψ φ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  exact Equiv.sum_comp (wordPerm a k σ) (fun y => φ y * star (ψ y))

variable [DecidableEq a]

/-- The site matrices multiply like the representation: `σ ↦ siteMatrix a k σ` is a
homomorphism. -/
theorem siteMatrix_mul (σ τ : Equiv.Perm (Fin k)) :
    siteMatrix a k (σ * τ) = siteMatrix a k σ * siteMatrix a k τ := by
  rw [siteMatrix, wordPerm_mul, Matrix.permMatrix_mul]
  rfl

/-- `siteMatrix a k σ` is the matrix of `siteRep a k σ`. -/
theorem toEuclideanLin_siteMatrix (σ : Equiv.Perm (Fin k)) :
    Matrix.toEuclideanLin (siteMatrix a k σ) = siteRep a k σ := by
  refine LinearMap.ext fun ψ => ?_
  change WithLp.toLp 2 (siteMatrix a k σ *ᵥ WithLp.ofLp ψ) = _
  rw [siteMatrix, Matrix.permMatrix_mulVec]
  rfl

end Site

end

end PBT
end Indefinite
