import Indefinite.PBTOneHoleA

/-!
# PBT track: the one-hole space is an induced module, and `h(V†V − I) = T` (module `PBTOneHole`)

* **Plan.** Tier C outline, Part 5.11, row `PBTOneHole` ("one-hole space ≅ induced
  module; `h(V†V − I) = T` (right multiplication by `X_k`)"), for the external results X1
  (one-sided port-based-teleportation spectrum `V†V ⪯ (1 + a/h) I`, `PortBound`, used by Lemma 9)
  and X2 (two-sided, `‖V†V − I‖ ≤ max(a,a')/h`, `PortBoundTwoSided`, used by the fixed-error
  track) of Part 6, along the Okounkov–Vershik route.  It replaces `LAppOneHole` of the
  `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1, requirement (R5) "the one-hole
  space as a subrepresentation", and §5.1: "`h (V†V − I)` = difference of class sums on the
  one-hole space").  No Part 4 resolution concerns this module.  Imports only `PBTInduced` and
  `LAppPortBound`, through `PBTOneHoleA` (the first half of the module, split for size: the
  representation, the hole projections and the summand with the hole at the last site).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound` (Christandl et al., CMP 2021, Lemmas 3.6–3.7):
  `V = (V_i)_i` inserts a normalized Bell pair on a center of dimension `h` and the missing
  partner `i`; "an off-diagonal block of `V†V` relabels the hole with factor `1/h`.  Thus
  `h(V†V − I)` sums the transpositions that move the missing position.  This is the difference of
  the transposition sums on all sites and on the remaining sites", on the "sectors where the
  remaining sites have Young diagrams of first row at most `a` and first column at most `a'`".

## Main results

The one-hole space of `LAppPortBoundA` on the `k + 1` partner sites `Fin (k + 1)` is
`EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V)` (basis: a hole `i` and letters of `V` on the other
`k` sites); `h = |V|`.

* **The representation** (`PBTOneHoleA`).  `holeMove ι V σ` moves the hole and the letters by a
  permutation `σ` of the sites (`holeMove_fst`, `holeMove_snd`, `holeMove_one`, `holeMove_mul`,
  `holeMoveEquiv`; `holeIdx_ext` for equalities of configurations).  `holeRep ι V` is the
  permutation representation of `S_ι` on the one-hole space,
  `(holeRep ι V σ ψ) c = ψ (holeMove ι V σ⁻¹ c)` (`holeRep_apply`; matrix form
  `holeRep_eq_toEuclideanLin`); it is unitary (`holeRep_isUnitary`).
* **One-hole space ≅ induced module** (`PBTOneHoleA`).  `holeProj ι V i` is the coordinate
  projection onto the summand with the hole at `i`.  **`isHoleDecomp_holeRep`**: these
  projections form a hole decomposition (`IsHoleDecomp` of `PBTInduced`, a transitive system of
  imprimitivity), so the one-hole space is induced from the representation of `S_k` on the summand
  with the hole at the last site.  That summand is `(ℂ^V)^{⊗k}` with the site permutations
  `siteRep V k`: `lastEmbed V k` (inclusion through `lastIdx V k`) and `lastSlice V k`
  (restriction), with `lastSlice_lastEmbed`, `lastEmbed_lastSlice` (`= P_last`) and
  **`lastEmbed_intertwines`** (`siteRep V k` to `restrictRep (holeRep (Fin (k + 1)) V)`).
* **`h(V†V − I) = T`.** **`toEuclideanLin_holeT`**: the transposition sum `LApp.holeT`, which is
  `h(V†V − I)` (`LApp.insertV_gram`), is `holeOp (holeRep …) (holeProj …)`, the right
  multiplication by `X_k` of `PBTInduced`.  Operator form of the Gram identity:
  `toEuclideanLin_insertV_gram` (`V†V = 1 + h⁻¹ • T`).
* **Sectors.** The sectors `LApp.holeSector` (Def B.5 on the remaining sites) are invariant under
  the representation (`isFieldMap_holeMove`, `holeRep_mapsTo_holeSector`); the last slice of a
  sector vector lies in the sector `𝒢_a = ker N_{a+1}` of the `k` tensor sites
  (`isFieldMap_lastIdx`, `lastSlice_mem_tensor_sector`).  Hence
  **`holeSector_le_holeShapeSector`**: if the sector of the tensor sites contains only shapes
  satisfying `Q`, the one-hole sector lies in `holeShapeSector … Q` of `PBTInduced`.
* **The content bounds, given the shape bound of the tensor sites** (proved in `PBTFirstRow`):
  `re_inner_holeT_le` (`re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²` on the row sector), `norm_holeT_apply_le`
  (`‖T ψ‖ ≤ max(a, a') ‖ψ‖` on the row and column sectors), and the `LApp` forms
  **`contentBoundAt_of_tensor_sector`** (`LApp.ContentBoundAt a`) and
  **`contentBoundTwoSidedAt_of_tensor_sector`** (`LApp.ContentBoundTwoSidedAt a a'`).

## Conventions

* Indices are 0-based, as in `PBTInduced`: the `k + 1` partner sites (hole positions) are
  `Fin (k + 1)`, the remaining sites are `k`; the plan's `X_k` is `jmOp ρ (Fin.last k)`, and
  `S_k ⊂ S_{k+1}` is `castPerm` (the stabiliser of `Fin.last k`).  The summand with the hole at
  the last site is identified with `(ℂ^V)^{⊗k}` by `lastIdx V k x = ⟨Fin.last k, x ∘ castPred⟩`
  (site `j.castSucc` carries the letter `x j`).
* `holeMove ι V σ c` moves the hole from `c.1` to `σ c.1` and the letter at site `l` to site
  `σ l`.  The representation acts on vectors by `ψ ↦ ψ ∘ holeMove ι V σ⁻¹`, i.e. on basis vectors
  `σ |c⟩ = |holeMove ι V σ c⟩`: the convention of `siteRep` (`σ |y⟩ = |y ∘ σ⁻¹⟩`, the letter at
  site `i` moves to site `σ i`).
* Operators are linear maps (`Module.End ℂ _`), as in `PBTInduced`; the matrices of
  `LAppPortBound` are turned into operators by `Matrix.toEuclideanLin`.
* A configuration map `φ : Ω → Ω'` acts on vectors by the matrix
  `(1 : Matrix Ω' Ω' ℂ).submatrix id φ` (`ψ ↦ (c ↦ ψ x` if `c = φ x`, `0` off the range of `φ`)
  and its adjoint `ψ ↦ ψ ∘ φ`: the form of
  `LApp.SiteFamily.IsFieldMap.mapsTo_sector` and `IsFieldMap.conjTranspose_mapsTo_sector`, which
  transport the sectors.  `lastEmbed` and `lastSlice` are defined in this form, and so is
  `holeRep` up to `holeRep_eq_toEuclideanLin`.
* Edge cases: no hypothesis on `k`, `a`, `a'` or `V` is needed.  For `k = 0` there is one hole
  position and `T = 0`; for `V` empty and `k ≥ 1` the one-hole space is `0`.  The `LApp` forms also
  cover the sites `Fin 0` (empty one-hole space).  Only `toEuclideanLin_insertV_gram` needs
  `[Nonempty V]` (as `LApp.insertV_gram`).

## Consumers

* `PBTPortBound`: `contentBound : LApp.ContentBound :=
  fun a => contentBoundAt_of_tensor_sector fun _ _ _ _ => tensor_sector_le_iSup_shapeSpace_rowLen a`
  (`PBTFirstRow`), then `portBound := LApp.portBound_of_contentBound contentBound`.
* `PBTTwoSided`: `contentBoundTwoSidedAt_of_tensor_sector` with
  `tensor_sector_le_iSup_shapeSpace_rowLen` and `tensor_sector_le_iSup_shapeSpace_colLen`
  (`PBTFirstRow`), then `LApp.portBoundTwoSided_of_contentBoundTwoSided`.
* The finer statements (`isHoleDecomp_holeRep`, `holeRep_isUnitary`, `toEuclideanLin_holeT`,
  `holeSector_le_holeShapeSector`) for other forms, for example operator norms on the sectors
  with `IsHoleDecomp.holeOp_apply_mem_holeShapeSector`.
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace Matrix

noncomputable section

/-! ### `h(V†V − I) = T` -/

private theorem holeT_apply_eq_ite {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (c d : LApp.HoleIdx ι V) (h : c.1 ≠ d.1) :
    LApp.holeT ι V c d = if d = holeMove ι V (Equiv.swap c.1 d.1) c then 1 else 0 := by
  rw [LApp.holeT_apply, dif_neg h]
  let σ : Equiv.Perm ι := Equiv.swap c.1 d.1
  let m : LApp.HoleIdx ι V := holeMove ι V σ c
  have hm1 : m.1 = d.1 := by simp [m, σ]
  have hm_c : ∀ hc : c.1 ≠ m.1, m.2 ⟨c.1, hc⟩ = c.2 ⟨d.1, Ne.symm h⟩ := fun _ =>
    congrArg c.2 (Subtype.ext (by simp [σ]))
  have hm_rest : ∀ (l : ι) (hlc : l ≠ c.1) (hld : l ≠ d.1) (hlm : l ≠ m.1),
      m.2 ⟨l, hlm⟩ = c.2 ⟨l, hlc⟩ := fun l hlc hld _ =>
    congrArg c.2 (Subtype.ext (by simp [σ, Equiv.swap_apply_of_ne_of_ne hlc hld]))
  have hiff : (c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
      ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩) ↔ d = m := by
    constructor
    · rintro ⟨hswap, hrest⟩
      refine holeIdx_ext hm1.symm fun l hld hlm => ?_
      by_cases hlc : l = c.1
      · subst hlc
        rw [hm_c hlm]
        exact hswap.symm
      · rw [hm_rest l hlc hld hlm]
        exact (hrest l hlc hld).symm
    · intro hdm
      have h2 : ∀ {d' : LApp.HoleIdx ι V}, d = d' →
          ∀ (l : ι) (hd : l ≠ d.1) (hd' : l ≠ d'.1), d.2 ⟨l, hd⟩ = d'.2 ⟨l, hd'⟩ := by
        rintro _ rfl _ _ _
        rfl
      refine ⟨?_, fun l hlc hld => ?_⟩
      · have hcm : c.1 ≠ m.1 := by rwa [hm1]
        rw [h2 hdm c.1 h hcm, hm_c hcm]
      · have hlm : l ≠ m.1 := by rwa [hm1]
        rw [h2 hdm l hld hlm, hm_rest l hlc hld hlm]
  simp only [hiff]
  rfl

section HoleT

variable (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)

/-- **`h(V†V − I) = T`**: the transposition sum `LApp.holeT` of `LAppPortBound` (by
`LApp.insertV_gram`, `V†V = 1 + h⁻¹ holeT`) is the operator `holeOp` of `PBTInduced` for the
site permutations and the hole projections, the right multiplication by the last Jucys–Murphy
element `X_k` on the induced module (`IsHoleDecomp.holeOp_mul_proj_last`,
`IsHoleDecomp.commute_holeOp`).  The paper: an off-diagonal block of `V†V` relabels the hole, and
`h(V†V − I)` sums the transpositions that move the missing position.

Proof route: `LinearMap.ext ψ`, `PiLp.ext c`; write `c = ⟨i, y⟩`.  Right side: `holeOp_apply`,
`holeRep_apply`, `holeProj_apply`, `Equiv.swap_inv`; the term `(i', j')` is
`[swap i' j' i = j'] ψ (holeMove (swap i' j') c)`, and `swap i' j' i = j'` with `i' ≠ j'` holds iff
`i' = i` (`Equiv.swap_apply_left`, `Equiv.swap_apply_of_ne_of_ne`), so the double sum is
`Σ_{j ≠ i} ψ (holeMove (swap i j) c)` (`Finset.sum_eq_single`, `Finset.mem_erase`).  Left side:
`Matrix.toLpLin_apply`, `Matrix.mulVec`, `dotProduct`, `LApp.holeT_apply`; split the sum over
`d = ⟨j, z⟩` by the hole (`Fintype.sum_sigma`): the block `j = i` vanishes, and for `j ≠ i` the
only `z` with entry `1` is the one of `holeMove (swap i j) c` (`Fintype.sum_eq_single`;
`holeIdx_ext`, `holeMove_snd`: the letter of `c` at `j` moves to `i`, the others stay).  Both are
`Σ_{j ≠ i} ψ (holeMove (swap i j) c)` (`Finset.sum_erase` / `Finset.sum_ite`).  Alternatively:
`IsHoleDecomp.eq_holeOp_of_commute` (the matrix `holeT` is invariant under simultaneous
relabelling by `holeMove π`, and equals `jmOp _ (Fin.last k)` on the vectors with the hole at the
last site, `jmOp_last`). -/
theorem toEuclideanLin_holeT :
    Matrix.toEuclideanLin (LApp.holeT (Fin (k + 1)) V) =
      holeOp (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V) := by
  refine LinearMap.ext fun ψ => PiLp.ext fun c => ?_
  have hlhs : Matrix.toEuclideanLin (LApp.holeT (Fin (k + 1)) V) ψ c =
      ∑ j : Fin (k + 1),
        if j = c.1 then 0 else ψ (holeMove (Fin (k + 1)) V (Equiv.swap c.1 j) c) := by
    rw [Matrix.toLpLin_apply]
    show (LApp.holeT (Fin (k + 1)) V *ᵥ WithLp.ofLp ψ) c = _
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = c.1
    · rw [if_pos hj]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [LApp.holeT_apply, dif_pos hj.symm, zero_mul]
    · rw [if_neg hj]
      let m := holeMove (Fin (k + 1)) V (Equiv.swap c.1 j) c
      have hm1 : m.1 = j := by simp [m]
      let z₀ : {l : Fin (k + 1) // l ≠ j} → V :=
        fun l => m.2 ⟨l.1, by rw [hm1]; exact l.2⟩
      have hmz : (⟨j, z₀⟩ : LApp.HoleIdx (Fin (k + 1)) V) = m :=
        holeIdx_ext hm1.symm fun _ _ _ => rfl
      rw [Fintype.sum_eq_single z₀]
      · rw [holeT_apply_eq_ite c ⟨j, z₀⟩ (Ne.symm hj)]
        dsimp only
        rw [if_pos hmz, one_mul]
        exact congrArg (WithLp.ofLp ψ) hmz
      · intro z hz
        rw [holeT_apply_eq_ite c ⟨j, z⟩ (Ne.symm hj)]
        dsimp only
        have hne : (⟨j, z⟩ : LApp.HoleIdx (Fin (k + 1)) V) ≠ m := fun h =>
          hz (eq_of_heq (Sigma.mk.inj_iff.mp (h.trans hmz.symm)).2)
        rw [if_neg hne, zero_mul]
  have hrhs : holeOp (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V) ψ c =
      ∑ j : Fin (k + 1),
        if j = c.1 then 0 else ψ (holeMove (Fin (k + 1)) V (Equiv.swap c.1 j) c) := by
    rw [holeOp_apply]
    have hsum1 :
        (∑ j : Fin (k + 1), ∑ i ∈ Finset.univ.erase j,
          holeRep (Fin (k + 1)) V (Equiv.swap i j) (holeProj (Fin (k + 1)) V j ψ)) c =
        ∑ j : Fin (k + 1), ∑ i ∈ Finset.univ.erase j,
          holeRep (Fin (k + 1)) V (Equiv.swap i j) (holeProj (Fin (k + 1)) V j ψ) c := by
      change (WithLp.ofLp (∑ j : Fin (k + 1), ∑ i ∈ Finset.univ.erase j,
        holeRep (Fin (k + 1)) V (Equiv.swap i j) (holeProj (Fin (k + 1)) V j ψ))) c = _
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ i : Fin (k + 1),
        holeRep (Fin (k + 1)) V (Equiv.swap i j) (holeProj (Fin (k + 1)) V j ψ) c =
          if i = c.1 then ψ (holeMove (Fin (k + 1)) V (Equiv.swap i j) c) else 0 := by
      intro i
      rw [holeRep_apply, holeProj_apply, Equiv.swap_inv, holeMove_fst]
      have hiff : Equiv.swap i j c.1 = j ↔ i = c.1 := by
        constructor
        · intro h
          exact ((Equiv.swap i j).injective (h.trans (Equiv.swap_apply_left i j).symm)).symm
        · rintro rfl
          exact Equiv.swap_apply_left c.1 j
      simp only [hiff]
    simp_rw [hterm]
    by_cases hj : j = c.1
    · rw [if_pos hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ c.1 := by
        rw [← hj]
        exact (Finset.mem_erase.mp hi).1
      rw [if_neg hne]
    · rw [if_neg hj, Finset.sum_eq_single c.1]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg hi]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ c.1⟩) hnot
  rw [hlhs, hrhs]

/-- **The Gram identity as an operator identity**: `V†V = 1 + h⁻¹ T` with `T` the right
multiplication by `X_k` (`LApp.insertV_gram`, `toEuclideanLin_holeT`). -/
theorem toEuclideanLin_insertV_gram [Nonempty V] :
    Matrix.toEuclideanLin ((LApp.insertV (Fin (k + 1)) V)ᴴ * LApp.insertV (Fin (k + 1)) V) =
      1 + (Fintype.card V : ℂ)⁻¹ •
        holeOp (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V) := by
  rw [LApp.insertV_gram, map_add, map_smul, toEuclideanLin_holeT, Matrix.toLpLin_one]
  rfl

end HoleT

/-! ### Sectors -/

section Sectors

/-- **The site permutations are field maps of the one-hole sites**: reading site `σ j` of
`holeMove ι V σ c` reads site `j` of `c` (absent exactly at the hole), and writing commutes with
the move.

Proof route: `get_map`: `LApp.holeLens_get`, `holeMove_fst`; `σ j = σ c.1 ↔ j = c.1`
(`σ.injective.eq_iff`), and `holeMove_snd` for the letter.  `set_map`: `LApp.holeLens_set`; if
`j = c.1` both sides are `holeMove ι V σ c`; otherwise `holeIdx_ext` and `Function.update_apply`
(site `σ j` of the left side carries `v`, the site `σ l` with `l ≠ j` carries the letter of `c`
at `l`; `Equiv.symm_apply_apply`). -/
theorem isFieldMap_holeMove (ι V : Type*) [DecidableEq ι] (σ : Equiv.Perm ι) :
    (LApp.holeSites ι V).IsFieldMap ((LApp.holeSites ι V).comap σ.toEmbedding) id
      (holeMove ι V σ) where
  get_map j c := by
    simp only [LApp.SiteFamily.comap_lens, Equiv.coe_toEmbedding, LApp.holeSites_lens,
      LApp.holeLens_get, Option.map_id_apply]
    by_cases hj : j = c.1
    · have hσ : σ j = (holeMove ι V σ c).1 := congrArg σ hj
      rw [dif_pos hσ, dif_pos hj]
    · have hσ : σ j ≠ (holeMove ι V σ c).1 := σ.injective.ne hj
      rw [dif_neg hσ, dif_neg hj, holeMove_snd ι V σ c j hj hσ]
  set_map j c v := by
    simp only [LApp.SiteFamily.comap_lens, Equiv.coe_toEmbedding, LApp.holeSites_lens,
      LApp.holeLens_set, id_eq]
    by_cases hj : j = c.1
    · have hσ : σ j = (holeMove ι V σ c).1 := congrArg σ hj
      rw [dif_pos hσ, dif_pos hj]
    · have hσ : σ j ≠ (holeMove ι V σ c).1 := σ.injective.ne hj
      rw [dif_neg hσ, dif_neg hj]
      refine holeIdx_ext rfl fun l h1 h2 => ?_
      dsimp only [holeMove]
      simp only [Function.update_apply, Subtype.mk.injEq, Equiv.symm_apply_eq]

/-- **The sectors of the one-hole space are invariant under the site permutations** (the
permutations relabel the sites, and the sectors involve all sites). -/
theorem holeRep_mapsTo_holeSector (ι V : Type*) [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] (σ : Equiv.Perm ι) (t : Bool) (a : ℕ) :
    Set.MapsTo (holeRep ι V σ) (LApp.holeSector ι V t a) (LApp.holeSector ι V t a) := by
  have h := (isFieldMap_holeMove ι V σ).mapsTo_sector Function.injective_id
    (holeMove_injective ι V σ) t a Finset.univ
  rw [LApp.SiteFamily.comap_sector, Finset.map_univ_equiv, ← holeRep_eq_toEuclideanLin] at h
  exact h

/-- **`lastIdx` is a field map** from the tensor sites `Fin k → V` to the sites `j.castSucc` of
the one-hole space (letters unchanged).

Proof route: `get_map`: `LApp.holeLens_get` with `j.castSucc ≠ Fin.last k`
(`Fin.castSucc_lt_last`) and `Fin.castPred_castSucc`; on the tensor side `TC.Lens.pi`,
`TC.Lens.whole` give `get x = some (x j)`.  `set_map`: `LApp.holeLens_set`; both sides have the
hole at the last site (`holeIdx_ext`) and letters `Function.update x j v` (`Function.update_apply`,
`Fin.castSucc_castPred`, `Fin.castPred_inj`). -/
theorem isFieldMap_lastIdx (V : Type*) (k : ℕ) :
    (LApp.SiteFamily.tensor (Fin k) V).IsFieldMap
      ((LApp.holeSites (Fin (k + 1)) V).comap Fin.castSuccEmb) id (lastIdx V k) where
  get_map j x := by
    simp only [LApp.SiteFamily.comap_lens, Fin.castSuccEmb_apply, LApp.holeSites_lens,
      LApp.holeLens_get, LApp.SiteFamily.tensor_lens, TC.Lens.pi, TC.Lens.whole,
      Option.map_id_apply]
    have hneq : j.castSucc ≠ (lastIdx V k x).1 := (Fin.castSucc_lt_last j).ne
    rw [dif_neg hneq]
    simp [lastIdx]
  set_map j x v := by
    simp only [LApp.SiteFamily.comap_lens, Fin.castSuccEmb_apply, LApp.holeSites_lens,
      LApp.holeLens_set, LApp.SiteFamily.tensor_lens, TC.Lens.pi, TC.Lens.whole, id_eq]
    have hneq : j.castSucc ≠ (lastIdx V k x).1 := (Fin.castSucc_lt_last j).ne
    rw [dif_neg hneq]
    refine holeIdx_ext rfl fun l h1 h2 => ?_
    by_cases hl : l = j.castSucc
    · have hsub : (⟨l, h1⟩ : {y // y ≠ (lastIdx V k x).1}) = ⟨j.castSucc, hneq⟩ := Subtype.ext hl
      have hpred : l.castPred h2 = j := by
        apply Fin.castSucc_injective k
        rw [Fin.castSucc_castPred, hl]
      change Function.update (lastIdx V k x).2 ⟨j.castSucc, hneq⟩ v ⟨l, h1⟩ =
        Function.update x j v (l.castPred h2)
      rw [hsub, hpred, Function.update_self, Function.update_self]
    · have hsub : (⟨l, h1⟩ : {y // y ≠ (lastIdx V k x).1}) ≠ ⟨j.castSucc, hneq⟩ :=
        fun h => hl (congrArg Subtype.val h)
      have hpred : l.castPred h2 ≠ j := fun h => hl (by rw [← h, Fin.castSucc_castPred])
      change Function.update (lastIdx V k x).2 ⟨j.castSucc, hneq⟩ v ⟨l, h1⟩ =
        Function.update x j v (l.castPred h2)
      rw [Function.update_of_ne hsub, Function.update_of_ne hpred]
      rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- **The last slice of a sector vector lies in the sector of the tensor sites**: if the
remaining sites of every summand have first row (column) at most `a`, the summand with the hole
at the last site, read in `(ℂ^V)^{⊗k}`, lies in `𝒢_a = ker N_{a+1}` of the `k` tensor sites. -/
theorem lastSlice_mem_tensor_sector {t : Bool} {a : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V)}
    (hψ : ψ ∈ LApp.holeSector (Fin (k + 1)) V t a) :
    lastSlice V k ψ ∈ (LApp.SiteFamily.tensor (Fin k) V).sector t a Finset.univ := by
  have h := (isFieldMap_lastIdx V k).conjTranspose_mapsTo_sector Function.injective_id
    (lastIdx_injective V k) t a Finset.univ
  rw [LApp.SiteFamily.comap_sector] at h
  have hψ' : ψ ∈ (LApp.holeSites (Fin (k + 1)) V).sector t a
      (Finset.univ.map Fin.castSuccEmb) :=
    (LApp.holeSites (Fin (k + 1)) V).sector_mono t le_rfl (Finset.subset_univ _) hψ
  exact h hψ'

/-- **The one-hole sectors lie in the sectors of prescribed shapes of the induced module**: if
the sector `𝒢_a` (`t = false`: first row; `t = true`: first column) of the `k` tensor sites
contains only shapes satisfying `Q` (`PBTFirstRow`: `tensor_sector_le_iSup_shapeSpace_rowLen`,
`tensor_sector_le_iSup_shapeSpace_colLen`), then the one-hole sector lies in the sector of the
shapes satisfying `Q` of `PBTInduced` ("the remaining sites have Young diagrams satisfying
`Q`"). -/
theorem holeSector_le_holeShapeSector {t : Bool} {a : ℕ} {Q : YoungDiagram → Prop}
    (hQ : (LApp.SiteFamily.tensor (Fin k) V).sector t a Finset.univ ≤
      ⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (siteRep V k) α) :
    LApp.holeSector (Fin (k + 1)) V t a ≤
      holeShapeSector (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V) Q := by
  intro v hv
  rw [mem_holeShapeSector_iff]
  intro i
  rw [(isHoleDecomp_holeRep V k).rep_swap_proj_apply i v, ← lastEmbed_lastSlice]
  have h1 : holeRep (Fin (k + 1)) V (Equiv.swap i (Fin.last k)) v ∈
      LApp.holeSector (Fin (k + 1)) V t a :=
    holeRep_mapsTo_holeSector (Fin (k + 1)) V (Equiv.swap i (Fin.last k)) t a hv
  have h2 := hQ (lastSlice_mem_tensor_sector h1)
  exact apply_mem_iSup_shapeSpace_of_intertwines (lastEmbed_intertwines V k) h2

end Sectors

/-! ### The content bounds, given the shape bound of the tensor sites -/

section Content

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- **X1 on `k + 1` sites**: if the first-row sector of the `k` tensor sites contains only shapes
with `α₁ ≤ a` (`PBTFirstRow.tensor_sector_le_iSup_shapeSpace_rowLen`), then
`re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²` on the one-hole sector of first row at most `a`
(`toEuclideanLin_holeT`, `holeSector_le_holeShapeSector`, `IsHoleDecomp.re_inner_holeOp_le`). -/
theorem re_inner_holeT_le {a : ℕ}
    (hrow : (LApp.SiteFamily.tensor (Fin k) V).sector false a Finset.univ ≤
      ⨆ (α : YoungDiagram) (_ : α.rowLen 0 ≤ a), shapeSpace (siteRep V k) α)
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V)}
    (hψ : ψ ∈ LApp.holeSector (Fin (k + 1)) V false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT (Fin (k + 1)) V) ψ)).re ≤
      (a : ℝ) * ‖ψ‖ ^ 2 := by
  rw [toEuclideanLin_holeT]
  exact (isHoleDecomp_holeRep V k).re_inner_holeOp_le (holeRep_isUnitary V (k + 1))
    (holeSector_le_holeShapeSector hrow hψ)

/-- **X2 on `k + 1` sites**: if the first-row sector of the `k` tensor sites contains only shapes
with `α₁ ≤ a` and the first-column sector only shapes with `ℓ(α) ≤ a'`, then
`‖T ψ‖ ≤ max(a, a') ‖ψ‖` on the one-hole vectors of first row at most `a` and first column at
most `a'` (`holeShapeSector_inf`, `IsHoleDecomp.norm_holeOp_apply_le`). -/
theorem norm_holeT_apply_le {a a' : ℕ}
    (hrow : (LApp.SiteFamily.tensor (Fin k) V).sector false a Finset.univ ≤
      ⨆ (α : YoungDiagram) (_ : α.rowLen 0 ≤ a), shapeSpace (siteRep V k) α)
    (hcol : (LApp.SiteFamily.tensor (Fin k) V).sector true a' Finset.univ ≤
      ⨆ (α : YoungDiagram) (_ : α.colLen 0 ≤ a'), shapeSpace (siteRep V k) α)
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin (k + 1)) V)}
    (hψ : ψ ∈ LApp.holeSector (Fin (k + 1)) V false a)
    (hψ' : ψ ∈ LApp.holeSector (Fin (k + 1)) V true a') :
    ‖Matrix.toEuclideanLin (LApp.holeT (Fin (k + 1)) V) ψ‖ ≤ ((max a a' : ℕ) : ℝ) * ‖ψ‖ := by
  rw [toEuclideanLin_holeT, Nat.cast_max]
  have hv := (holeShapeSector_inf (P := holeProj (Fin (k + 1)) V) (holeRep_isUnitary V (k + 1))
      (fun α => α.rowLen 0 ≤ a) (fun α => α.colLen 0 ≤ a')).le
    (Submodule.mem_inf.mpr
      ⟨holeSector_le_holeShapeSector hrow hψ, holeSector_le_holeShapeSector hcol hψ'⟩)
  exact (isHoleDecomp_holeRep V k).norm_holeOp_apply_le (holeRep_isUnitary V (k + 1)) hv

end Content

/-- **`LApp.ContentBoundAt a` from the shape bound of the tensor sites**: the form for
`PBTPortBound`, whose hypothesis is `PBTFirstRow.tensor_sector_le_iSup_shapeSpace_rowLen a`.  The
sites are reduced to `Fin k` (`LApp.contentBoundAt_of_fin`); `Fin 0` has an empty one-hole space,
and `Fin (k + 1)` is `re_inner_holeT_le`. -/
theorem contentBoundAt_of_tensor_sector {a : ℕ}
    (hrow : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      (LApp.SiteFamily.tensor (Fin k) V).sector false a Finset.univ ≤
        ⨆ (α : YoungDiagram) (_ : α.rowLen 0 ≤ a), shapeSpace (siteRep V k) α) :
    LApp.ContentBoundAt a := by
  refine LApp.contentBoundAt_of_fin ?_
  intro k V _ _ _ ψ hψ
  cases k with
  | zero =>
    have h0 : ψ = 0 := PiLp.ext fun c => (Nat.not_lt_zero _ c.1.2).elim
    subst h0
    simp
  | succ k => exact re_inner_holeT_le (hrow k V) hψ

/-- **`LApp.ContentBoundTwoSidedAt a a'` from the shape bounds of the tensor sites**: the form for
`PBTTwoSided`, whose hypotheses are `PBTFirstRow.tensor_sector_le_iSup_shapeSpace_rowLen a` and
`PBTFirstRow.tensor_sector_le_iSup_shapeSpace_colLen a'`. -/
theorem contentBoundTwoSidedAt_of_tensor_sector {a a' : ℕ}
    (hrow : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      (LApp.SiteFamily.tensor (Fin k) V).sector false a Finset.univ ≤
        ⨆ (α : YoungDiagram) (_ : α.rowLen 0 ≤ a), shapeSpace (siteRep V k) α)
    (hcol : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      (LApp.SiteFamily.tensor (Fin k) V).sector true a' Finset.univ ≤
        ⨆ (α : YoungDiagram) (_ : α.colLen 0 ≤ a'), shapeSpace (siteRep V k) α) :
    LApp.ContentBoundTwoSidedAt a a' := by
  refine LApp.contentBoundTwoSidedAt_of_fin ?_
  intro k V _ _ _ ψ hψ hψ'
  cases k with
  | zero =>
    have h0 : ψ = 0 := PiLp.ext fun c => (Nat.not_lt_zero _ c.1.2).elim
    subst h0
    simp
  | succ k => exact norm_holeT_apply_le (hrow k V) (hcol k V) hψ hψ'

end

end PBT
end Indefinite
