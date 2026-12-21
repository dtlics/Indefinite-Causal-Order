import Indefinite.PBTInduced
import Indefinite.LAppPortBound

/-!
# PBT track: the one-hole space as an induced module, combinatorial part (module `PBTOneHoleA`)

First half of `PBTOneHole` (split for size; `PBTOneHole` imports this file and carries the full
module documentation: plan, paper, main results, conventions, consumers).

* **Plan.** Tier C outline, Part 5.11, row `PBTOneHole` ("one-hole space ≅ induced
  module; `h(V†V − I) = T` (right multiplication by `X_k`)"), for X1/X2 of Part 6 (Okounkov–Vershik
  route); it replaces `LAppOneHole` (lower-bound appendix outline, Part 3 item E1, requirement (R5)
  "the one-hole space as a subrepresentation").  Imports only `PBTInduced` and `LAppPortBound`.
* **Paper.** Appendix C (`sections/locations.tex`), `app:port`, bound `eq:portbound`: the one-hole
  space `⊕_i (ℂ^h)^{⊗([k+1] ∖ {i})}` with the permutations of the `k + 1` partner sites, whose
  transpositions "move the missing position".

## Main definitions and results

* `holeMove ι V σ`: a permutation `σ` of the sites moves the hole from `c.1` to `σ c.1` and the
  letter at site `l` to site `σ l` (`holeMove_fst`, `holeMove_snd`, `holeMove_one`,
  `holeMove_mul`, `holeMoveEquiv`; `holeIdx_ext` for equalities of configurations).
* `holeRep ι V`: the permutation representation of the sites on the one-hole space,
  `(holeRep ι V σ ψ) c = ψ (holeMove ι V σ⁻¹ c)` (`holeRep_apply`; matrix form
  `holeRep_eq_toEuclideanLin`); unitary (`holeRep_isUnitary`).
* `holeProj ι V i`: the coordinate projection onto the summand with the hole at `i`.
  **`isHoleDecomp_holeRep`**: a hole decomposition (`IsHoleDecomp` of `PBTInduced`), so the
  one-hole space is the module induced from the summand with the hole at the last site.
* That summand is `(ℂ^V)^{⊗k}` with `siteRep V k`: `lastIdx V k`, the inclusion `lastEmbed V k`
  and the restriction `lastSlice V k` (`lastSlice_apply`, `lastEmbed_apply_lastIdx`,
  `lastEmbed_apply_of_ne`, `lastSlice_lastEmbed`, `lastEmbed_lastSlice` (`= P_last`)), and
  **`lastEmbed_intertwines`** (`siteRep V k` to `restrictRep (holeRep (Fin (k + 1)) V)`).

## Conventions

As in `PBTOneHole`: 0-based indices, `k + 1` partner sites `Fin (k + 1)`, `S_k ⊂ S_{k+1}` by
`castPerm`; `σ |c⟩ = |holeMove ι V σ c⟩` (the convention of `siteRep`); the summand with the hole
at the last site is identified with `(ℂ^V)^{⊗k}` by `lastIdx V k x = ⟨Fin.last k, x ∘ castPred⟩`;
a configuration map `φ` acts on vectors by the matrix `(1 : Matrix Ω' Ω' ℂ).submatrix id φ` (and
its adjoint by `ψ ↦ ψ ∘ φ`), the form of `LApp.SiteFamily.IsFieldMap.mapsTo_sector`.
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace Matrix

noncomputable section

/-! ### Moving the hole and the letters -/

section Move

variable (ι V : Type*)

/-- **A permutation of the sites acting on a configuration of the one-hole space**: the hole moves
from `c.1` to `σ c.1` and the letter at site `l` moves to site `σ l` (the letter at site `j` of
the result is the letter at site `σ⁻¹ j` of `c`). -/
def holeMove (σ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) : LApp.HoleIdx ι V :=
  ⟨σ c.1, fun j => c.2 ⟨σ.symm j.1, fun h =>
    j.2 ((Equiv.apply_symm_apply σ j.1).symm.trans (congrArg σ h))⟩⟩

@[simp] theorem holeMove_fst (σ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) :
    (holeMove ι V σ c).1 = σ c.1 :=
  rfl

/-- The letter at site `l` moves to site `σ l`. -/
theorem holeMove_snd (σ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) (l : ι) (hl : l ≠ c.1)
    (hσ : σ l ≠ (holeMove ι V σ c).1) :
    (holeMove ι V σ c).2 ⟨σ l, hσ⟩ = c.2 ⟨l, hl⟩ :=
  congrArg c.2 (Subtype.ext (Equiv.symm_apply_apply σ l))

theorem holeMove_one (c : LApp.HoleIdx ι V) : holeMove ι V 1 c = c :=
  rfl

/-- `holeMove` is a left action. -/
theorem holeMove_mul (σ τ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) :
    holeMove ι V (σ * τ) c = holeMove ι V σ (holeMove ι V τ c) :=
  rfl

theorem holeMove_inv_holeMove (σ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) :
    holeMove ι V σ⁻¹ (holeMove ι V σ c) = c := by
  rw [← holeMove_mul, inv_mul_cancel, holeMove_one]

theorem holeMove_holeMove_inv (σ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) :
    holeMove ι V σ (holeMove ι V σ⁻¹ c) = c := by
  rw [← holeMove_mul, mul_inv_cancel, holeMove_one]

/-- `holeMove ι V σ` as a permutation of the configurations. -/
def holeMoveEquiv (σ : Equiv.Perm ι) : Equiv.Perm (LApp.HoleIdx ι V) where
  toFun := holeMove ι V σ
  invFun := holeMove ι V σ⁻¹
  left_inv := holeMove_inv_holeMove ι V σ
  right_inv := holeMove_holeMove_inv ι V σ

@[simp] theorem holeMoveEquiv_apply (σ : Equiv.Perm ι) (c : LApp.HoleIdx ι V) :
    holeMoveEquiv ι V σ c = holeMove ι V σ c :=
  rfl

theorem holeMove_injective (σ : Equiv.Perm ι) : Function.Injective (holeMove ι V σ) :=
  (holeMoveEquiv ι V σ).injective

variable {ι V} in
/-- **Equality of configurations**: same hole and same letters on the remaining sites. -/
theorem holeIdx_ext {c d : LApp.HoleIdx ι V} (h1 : c.1 = d.1)
    (h2 : ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩) : c = d := by
  obtain ⟨i, y⟩ := c
  obtain ⟨j, z⟩ := d
  obtain rfl : i = j := h1
  obtain rfl : y = z := funext fun l => h2 l.1 l.2 l.2
  rfl

end Move

/-! ### The site permutations on the one-hole space -/

section Rep

variable (ι V : Type*)

/-- **The permutation representation of the sites on the one-hole space**
`⊕_i (ℂ^V)^{⊗(ι ∖ {i})}`: `(holeRep ι V σ ψ) c = ψ (holeMove ι V σ⁻¹ c)`, so that
`σ |c⟩ = |holeMove ι V σ c⟩` (the hole moves from `c.1` to `σ c.1`, the letter at site `l` to site
`σ l`).  It moves the hole: `holeRep ι V σ` maps the summand with the hole at `i` onto the summand
with the hole at `σ i` (`isHoleDecomp_holeRep`). -/
def holeRep : Representation ℂ (Equiv.Perm ι) (EuclideanSpace ℂ (LApp.HoleIdx ι V)) where
  toFun σ :=
    { toFun := fun ψ => WithLp.toLp 2 fun c => ψ (holeMove ι V σ⁻¹ c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' := fun _ _ => LinearMap.ext fun _ => rfl

@[simp] theorem holeRep_apply (σ : Equiv.Perm ι) (ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V))
    (c : LApp.HoleIdx ι V) : holeRep ι V σ ψ c = ψ (holeMove ι V σ⁻¹ c) :=
  rfl

/-- **Matrix form** of the representation: `holeRep ι V σ` is the configuration map
`holeMove ι V σ` acting on vectors (the form of `LApp.SiteFamily.IsFieldMap.mapsTo_sector`).

Proof route: `LinearMap.ext`, `PiLp.ext`; `Matrix.toLpLin_apply`, `Matrix.mulVec`, `dotProduct`,
`Matrix.submatrix_apply`, `Matrix.one_apply`: the entry at `(c, x)` is `[c = holeMove σ x]`, so
the sum is its term at `x = holeMove σ⁻¹ c` (`Fintype.sum_eq_single`; `holeMove_holeMove_inv`,
and for the other `x`, `c ≠ holeMove σ x` by `holeMove_inv_holeMove`). -/
theorem holeRep_eq_toEuclideanLin [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm ι) :
    holeRep ι V σ =
      Matrix.toEuclideanLin
        ((1 : Matrix (LApp.HoleIdx ι V) (LApp.HoleIdx ι V) ℂ).submatrix id (holeMove ι V σ)) := by
  refine LinearMap.ext fun ψ => PiLp.ext fun c => ?_
  rw [holeRep_apply, Matrix.toLpLin_apply]
  show ψ (holeMove ι V σ⁻¹ c) =
    (((1 : Matrix (LApp.HoleIdx ι V) (LApp.HoleIdx ι V) ℂ).submatrix id (holeMove ι V σ)) *ᵥ
      WithLp.ofLp ψ) c
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  symm
  rw [Fintype.sum_eq_single (holeMove ι V σ⁻¹ c)]
  · rw [holeMove_holeMove_inv, if_pos rfl, one_mul]
  · intro x hx
    have hne : c ≠ holeMove ι V σ x := fun h => hx (by rw [h, holeMove_inv_holeMove])
    rw [if_neg hne, zero_mul]

/-- **The representation is unitary** (a permutation of the basis). -/
theorem holeRep_isUnitary [Fintype V] (k : ℕ) : IsUnitaryRep (holeRep (Fin k) V) := by
  intro σ ψ φ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  exact Equiv.sum_comp (holeMoveEquiv (Fin k) V σ⁻¹) (fun c => φ c * star (ψ c))

end Rep

/-! ### The hole projections -/

section Proj

variable (ι V : Type*) [DecidableEq ι]

/-- **The projection onto the summand with the hole at `i`**: it keeps the coordinates of the
configurations with the hole at `i` and kills the others. -/
def holeProj (i : ι) :
    EuclideanSpace ℂ (LApp.HoleIdx ι V) →ₗ[ℂ] EuclideanSpace ℂ (LApp.HoleIdx ι V) where
  toFun ψ := WithLp.toLp 2 fun c => if c.1 = i then ψ c else 0
  map_add' ψ φ := by
    ext c
    show (if c.1 = i then ψ c + φ c else 0) =
      (if c.1 = i then ψ c else 0) + (if c.1 = i then φ c else 0)
    split_ifs <;> simp
  map_smul' z ψ := by
    ext c
    show (if c.1 = i then z • ψ c else 0) = z • (if c.1 = i then ψ c else 0)
    split_ifs <;> simp

@[simp] theorem holeProj_apply (i : ι) (ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V))
    (c : LApp.HoleIdx ι V) : holeProj ι V i ψ c = if c.1 = i then ψ c else 0 :=
  rfl

end Proj

/-! ### The one-hole space is an induced module -/

section Induced

variable (V : Type*) [Fintype V] (k : ℕ)

/-- **The one-hole space is an induced module**: the hole projections form a hole decomposition
of the site permutations (a complete family of orthogonal projections moved around by the
representation, `ρ π P_i = P_{π i} ρ π`).  By `PBTInduced`, the one-hole space is therefore the
module induced from the representation of `S_k` (the stabiliser of the last site) on the summand
with the hole at the last site, which is `(ℂ^V)^{⊗k}` with `siteRep V k`
(`lastEmbed_intertwines`, `lastEmbed_lastSlice`).

Proof route: `IsProjFamily`: (1) each `P i` is symmetric: `EuclideanSpace.inner_eq_star_dotProduct`
on both sides, termwise `holeProj_apply` and `split_ifs`; (2) `P i * P j = 0` for `i ≠ j`:
`LinearMap.ext`, `PiLp.ext`, `holeProj_apply` (`c.1 = i` and `c.1 = j` cannot both hold);
(3) `Σ_i P i = 1`: `LinearMap.ext`, `PiLp.ext`, `LinearMap.sum_apply`, `WithLp.ofLp_sum`
(or `PiLp` sums applied pointwise), `holeProj_apply`, `Finset.sum_ite_eq'` (only `i = c.1`).
Covariance `ρ π * P i = P (π i) * ρ π`: `LinearMap.ext`, `PiLp.ext c`; both sides are
`if c.1 = π i then ψ (holeMove π⁻¹ c) else 0` (`holeRep_apply`, `holeProj_apply`, `holeMove_fst`,
and `π⁻¹ c.1 = i ↔ c.1 = π i`, `Equiv.Perm.inv_eq_iff_eq`). -/
theorem isHoleDecomp_holeRep :
    IsHoleDecomp (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _ ψ φ
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    show φ c * star (holeProj (Fin (k + 1)) V i ψ c) =
      holeProj (Fin (k + 1)) V i φ c * star (ψ c)
    simp only [holeProj_apply]
    split_ifs <;> simp
  · intro i _ j _ hij
    refine LinearMap.ext fun ψ => PiLp.ext fun c => ?_
    simp only [Module.End.mul_apply, LinearMap.zero_apply, holeProj_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · rfl
    · rfl
  · refine LinearMap.ext fun ψ => PiLp.ext fun c => ?_
    rw [LinearMap.sum_apply, Module.End.one_apply]
    have hsum : (∑ i : Fin (k + 1), holeProj (Fin (k + 1)) V i ψ) c =
        ∑ i : Fin (k + 1), holeProj (Fin (k + 1)) V i ψ c := by
      change (WithLp.ofLp (∑ i : Fin (k + 1), holeProj (Fin (k + 1)) V i ψ)) c = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum, Fintype.sum_eq_single c.1]
    · simp
    · intro i hi
      simp [hi.symm]
  · intro π i
    refine LinearMap.ext fun ψ => PiLp.ext fun c => ?_
    simp only [Module.End.mul_apply, holeRep_apply, holeProj_apply, holeMove_fst,
      Equiv.Perm.inv_eq_iff_eq]

end Induced

/-! ### The summand with the hole at the last site is `(ℂ^V)^{⊗k}` -/

section Last

variable (V : Type*) (k : ℕ)

/-- The configuration with the hole at the last site `Fin.last k` and the letter `x j` at the
site `j.castSucc`. -/
def lastIdx (x : Fin k → V) : LApp.HoleIdx (Fin (k + 1)) V :=
  ⟨Fin.last k, fun j => x (j.1.castPred j.2)⟩

@[simp] theorem lastIdx_fst (x : Fin k → V) : (lastIdx V k x).1 = Fin.last k :=
  rfl

theorem lastIdx_injective : Function.Injective (lastIdx V k) := by
  intro x y h
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  funext l
  exact congrFun h2 ⟨l.castSucc, (Fin.castSucc_lt_last l).ne⟩

private theorem exists_lastIdx_of_fst_eq (c : LApp.HoleIdx (Fin (k + 1)) V)
    (hc : c.1 = Fin.last k) : ∃ x : Fin k → V, c = lastIdx V k x := by
  refine ⟨fun j => c.2 ⟨j.castSucc, by rw [hc]; exact (Fin.castSucc_lt_last j).ne⟩, ?_⟩
  refine holeIdx_ext hc fun l hlc hll => ?_
  exact congrArg c.2 (Subtype.ext (Fin.castSucc_castPred l hll).symm)

variable [Fintype V] [DecidableEq V]

/-- **The inclusion of `(ℂ^V)^{⊗k}` as the summand with the hole at the last site**: the
configuration map `lastIdx V k` acting on vectors, `w ↦ (lastIdx V k x ↦ w x, 0 elsewhere)`. -/
def lastEmbed :
    EuclideanSpace ℂ (Fin k → V) →ₗ[ℂ] EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V) :=
  Matrix.toEuclideanLin
    ((1 : Matrix (LApp.HoleIdx (Fin (k + 1)) V) (LApp.HoleIdx (Fin (k + 1)) V) ℂ).submatrix id
      (lastIdx V k))

/-- **The last hole component read as a vector of `(ℂ^V)^{⊗k}`**: the adjoint of `lastEmbed`,
`ψ ↦ ψ ∘ lastIdx V k` (`lastSlice_apply`). -/
def lastSlice :
    EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V) →ₗ[ℂ] EuclideanSpace ℂ (Fin k → V) :=
  Matrix.toEuclideanLin
    ((1 : Matrix (LApp.HoleIdx (Fin (k + 1)) V) (LApp.HoleIdx (Fin (k + 1)) V) ℂ).submatrix id
      (lastIdx V k))ᴴ

/-- Proof route: `Matrix.toLpLin_apply`, `Matrix.mulVec`, `dotProduct`,
`Matrix.conjTranspose_apply`, `Matrix.submatrix_apply`, `Matrix.one_apply` (`apply_ite star`,
`star_one`, `star_zero`), `Finset.sum_ite_eq`. -/
theorem lastSlice_apply (ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V)) (x : Fin k → V) :
    lastSlice V k ψ x = ψ (lastIdx V k x) := by
  rw [lastSlice, Matrix.toLpLin_apply]
  show ((((1 : Matrix (LApp.HoleIdx (Fin (k + 1)) V) (LApp.HoleIdx (Fin (k + 1)) V) ℂ).submatrix
      id (lastIdx V k))ᴴ) *ᵥ WithLp.ofLp ψ) x = ψ (lastIdx V k x)
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq]
  rw [Fintype.sum_eq_single (lastIdx V k x)]
  · rw [if_pos rfl, star_one, one_mul]
  · intro c hc
    rw [if_neg hc, star_zero, zero_mul]

/-- Proof route: `Matrix.toLpLin_apply`, `Matrix.mulVec`, `dotProduct`, `Matrix.submatrix_apply`,
`Matrix.one_apply`; the only nonzero term is `x` (`Fintype.sum_eq_single`, `lastIdx_injective`). -/
theorem lastEmbed_apply_lastIdx (w : EuclideanSpace ℂ (Fin k → V)) (x : Fin k → V) :
    lastEmbed V k w (lastIdx V k x) = w x := by
  rw [lastEmbed, Matrix.toLpLin_apply]
  show (((1 : Matrix (LApp.HoleIdx (Fin (k + 1)) V) (LApp.HoleIdx (Fin (k + 1)) V) ℂ).submatrix
      id (lastIdx V k)) *ᵥ WithLp.ofLp w) (lastIdx V k x) = w x
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  rw [Fintype.sum_eq_single x]
  · rw [if_pos rfl, one_mul]
  · intro y hy
    rw [if_neg ((lastIdx_injective V k).ne hy.symm), zero_mul]

/-- Off the summand with the hole at the last site, `lastEmbed` vanishes.

Proof route: as `lastEmbed_apply_lastIdx`; every term vanishes since `(lastIdx V k x).1` is the
last site (`Finset.sum_eq_zero`). -/
theorem lastEmbed_apply_of_ne (w : EuclideanSpace ℂ (Fin k → V))
    (c : LApp.HoleIdx (Fin (k + 1)) V) (hc : c.1 ≠ Fin.last k) : lastEmbed V k w c = 0 := by
  rw [lastEmbed, Matrix.toLpLin_apply]
  show (((1 : Matrix (LApp.HoleIdx (Fin (k + 1)) V) (LApp.HoleIdx (Fin (k + 1)) V) ℂ).submatrix
      id (lastIdx V k)) *ᵥ WithLp.ofLp w) c = 0
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hne : c ≠ lastIdx V k y := fun h => hc (by rw [h, lastIdx_fst])
  rw [if_neg hne, zero_mul]

/-- `lastSlice ∘ lastEmbed = id` (`PiLp.ext`, `lastSlice_apply`, `lastEmbed_apply_lastIdx`). -/
theorem lastSlice_lastEmbed (w : EuclideanSpace ℂ (Fin k → V)) :
    lastSlice V k (lastEmbed V k w) = w :=
  PiLp.ext fun x => by rw [lastSlice_apply, lastEmbed_apply_lastIdx]

/-- **`lastEmbed ∘ lastSlice` is the projection onto the summand with the hole at the last site.**

Proof route: `PiLp.ext c`, `holeProj_apply`.  If `c.1 = Fin.last k` then `c = lastIdx V k x` for
`x j = c.2 ⟨j.castSucc, _⟩` (`holeIdx_ext`, `Fin.castSucc_castPred`), and both sides are `ψ c`
(`lastEmbed_apply_lastIdx`, `lastSlice_apply`); otherwise both vanish (`lastEmbed_apply_of_ne`). -/
theorem lastEmbed_lastSlice (ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V)) :
    lastEmbed V k (lastSlice V k ψ) = holeProj (Fin (k + 1)) V (Fin.last k) ψ := by
  refine PiLp.ext fun c => ?_
  rw [holeProj_apply]
  by_cases hc : c.1 = Fin.last k
  · obtain ⟨x, rfl⟩ := exists_lastIdx_of_fst_eq V k c hc
    rw [if_pos hc, lastEmbed_apply_lastIdx, lastSlice_apply]
  · rw [if_neg hc, lastEmbed_apply_of_ne V k _ c hc]

/-- **The inducing representation**: `lastEmbed` intertwines the site permutations `siteRep V k`
of `(ℂ^V)^{⊗k}` with the restriction of `holeRep` to `S_k` (the permutations fixing the last
site, `castPerm`).  In the form of the hypothesis of `apply_mem_iSup_shapeSpace_of_intertwines`.

Proof route: `PiLp.ext c`; `restrictRep_apply`, `holeRep_apply`.  If `c.1 = Fin.last k`, write
`c = lastIdx V k y`.  The permutation `(castPerm σ)⁻¹ = castPerm σ⁻¹` (`map_inv`) fixes the last
site (`castPerm_last`) and its inverse maps `j.castSucc` to `(σ j).castSucc` (`castPerm_castSucc`),
so `holeMove (castPerm σ)⁻¹ (lastIdx V k y) = lastIdx V k (y ∘ σ)` (`holeIdx_ext`, `holeMove_snd`
or a direct computation with `Fin.castPred_castSucc`); conclude with `lastEmbed_apply_lastIdx` and
`siteRep_apply`.  If `c.1 ≠ Fin.last k`, then `(castPerm σ)⁻¹ c.1 ≠ Fin.last k` as well, and both
sides vanish (`lastEmbed_apply_of_ne`, `holeMove_fst`). -/
theorem lastEmbed_intertwines (σ : Equiv.Perm (Fin k)) (w : EuclideanSpace ℂ (Fin k → V)) :
    lastEmbed V k (siteRep V k σ w) =
      restrictRep (holeRep (Fin (k + 1)) V) σ (lastEmbed V k w) := by
  refine PiLp.ext fun c => ?_
  rw [restrictRep_apply, holeRep_apply]
  by_cases hc : c.1 = Fin.last k
  · obtain ⟨x, rfl⟩ := exists_lastIdx_of_fst_eq V k c hc
    have hmove : holeMove (Fin (k + 1)) V (castPerm σ)⁻¹ (lastIdx V k x) =
        lastIdx V k (x ∘ σ) := by
      refine holeIdx_ext (by simp only [holeMove_fst, lastIdx_fst, ← map_inv, castPerm_last])
        fun l _ h2 => ?_
      apply congrArg x
      apply Fin.castSucc_injective k
      rw [Fin.castSucc_castPred]
      dsimp only
      rw [Equiv.Perm.inv_def, Equiv.symm_symm, ← castPerm_castSucc, Fin.castSucc_castPred]
    rw [hmove, lastEmbed_apply_lastIdx, lastEmbed_apply_lastIdx, siteRep_apply]
  · have hne : (holeMove (Fin (k + 1)) V (castPerm σ)⁻¹ c).1 ≠ Fin.last k := by
      rw [holeMove_fst, ← map_inv]
      intro h
      exact hc ((castPerm σ⁻¹).injective (h.trans (castPerm_last σ⁻¹).symm))
    rw [lastEmbed_apply_of_ne V k _ c hc, lastEmbed_apply_of_ne V k _ _ hne]

end Last

end

end PBT
end Indefinite
