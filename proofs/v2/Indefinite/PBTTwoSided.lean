import Indefinite.PBTPortBound

/-!
# PBT track: the two-sided port-based-teleportation bound `PortBoundTwoSided` (module `PBTTwoSided`)

* **Plan.** Tier C outline, Part 5.11, row `PBTTwoSided` ("`portBoundTwoSided :
  PortBoundTwoSided` (lower content bound from the first column)"), Part 3.5 (row `PortBound`,
  `PortBoundTwoSided`), Part 4 resolution R20 (the fixed-error track is mandatory for Theorem 2
  and needs `PortBoundTwoSided`), Part 5.12 (`TCFinal`), and Part 6, external result X2 (two-sided
  port-based-teleportation spectrum `‖V†V − I‖ ≤ max(a,a')/h` on sectors with first row `≤ a` and
  first column `≤ a'`, used by the fixed-error track `[X2]`, hence Theorem 2 for `ε ≥ c_*`), along
  the Okounkov–Vershik route; P25 (sectors are defined as `ker N_{a+1}`, without Schur–Weyl
  duality).  Together with `PBTPortBound` it completes the replacement of the `LAppYoung*` track of
  lower-bound appendix outline (Part 3 item E1, `[L6]`, `[X2]`, and §5.1 `LAppPortBound`).  The
  column/sign-twist representation theory was factored symmetrically into `PBTFirstRow`
  (`colLen_le_of_isShape`, `tensor_sector_le_iSup_shapeSpace_colLen`), `PBTInduced`
  (`holeShapeSector_inf`, `IsHoleDecomp.neg_le_re_inner_holeOp`,
  `IsHoleDecomp.norm_holeOp_apply_le`), and `PBTOneHole` (`norm_holeT_apply_le`,
  `contentBoundTwoSidedAt_of_tensor_sector`).  Imports only `PBTPortBound` (which re-exports
  `PBTOneHole` and `PBTFirstRow`).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), second inequality of `eq:portbound` (Christandl et al., CMP 2021,
  Lemmas 3.6–3.7), and subsection `app:sequences` (the fixed-error middle factor
  `P_f V_C† (I ⊗ D') V_C P_r = (I ⊗ D') P_f (V_C† V_C − I) P_r`): for a center of dimension `h`
  and `V = (V_i)_i` inserting a normalized Bell pair on the center and the missing partner `i`, on
  sectors where the remaining sites have Young diagrams of first row at most `a` and first column
  at most `a'`, `‖V†V − I‖ ≤ max(a, a')/h`.  The argument: `h(V†V − I) = T` is right
  multiplication by the last Jucys–Murphy element `X_k` on the one-hole space (`PBTOneHole`); the
  remaining-site row sector `ker N_{a+1}` contains only shapes with `α₁ ≤ a` and the column sector
  (antisymmetrizers, sign twist) contains only shapes with `ℓ(α) ≤ a'` (`PBTFirstRow`); addable
  boxes of such shapes have contents in `[−ℓ(α), α₁] ⊆ [−a', a]` (`PBTInduced`), giving
  `−a' ‖ψ‖² ≤ re ⟪ψ, T ψ⟫` on the column sector, `‖T ψ‖ ≤ max(a, a') ‖ψ‖` on the intersection
  (`ContentBoundTwoSided`), and `‖(V†V − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖` (`PortBoundTwoSided`, via
  `LAppPortBound`).

## Main results

* **One-hole column and two-sided sectors on `Fin k`** (without `[Nonempty V]`):
  * `holeSector_col_le_holeShapeSector`: the one-hole column sector
    `LApp.holeSector (Fin (k + 1)) V true a'` lies in
    `holeShapeSector (holeRep …) (holeProj …) (fun α => α.colLen 0 ≤ a')`.
  * `holeSector_inf_le_holeShapeSector`: the intersection
    `LApp.holeSector (Fin (k + 1)) V false a ⊓ LApp.holeSector (Fin (k + 1)) V true a'` lies in
    `holeShapeSector (holeRep …) (holeProj …) (fun α => α.rowLen 0 ≤ a ∧ α.colLen 0 ≤ a')`.
  * `neg_le_re_inner_holeT_fin`: the lower content bound `−a' ‖ψ‖² ≤ re ⟪ψ, T ψ⟫` on
    `LApp.holeSector (Fin k) V true a'` for every `k : ℕ` (including `k = 0`).
  * `norm_holeT_fin_apply_le`: `‖T ψ‖ ≤ max(a, a') ‖ψ‖` on the two-sided sector of `Fin k`.
* **The plan theorems (X2)**:
  * **`contentBoundTwoSidedAt`** (`LApp.ContentBoundTwoSidedAt a a'`) and
    **`contentBoundTwoSided`** (`LApp.ContentBoundTwoSided`):
    `‖T ψ‖ ≤ max(a, a') ‖ψ‖` on the intersection of `holeSector ι V false a` and
    `holeSector ι V true a'` for all finite sites `ι`, nonempty finite letters `V`, and `a, a' : ℕ`.
  * **`portBoundTwoSidedAt`** (`LApp.PortBoundTwoSidedAt a a'`) and
    **`portBoundTwoSided`** (`LApp.PortBoundTwoSided`):
    `LApp.portBoundTwoSided_of_contentBoundTwoSided contentBoundTwoSided`, discharging the interface
    `Prop` `LApp.PortBoundTwoSided` of `LAppPortBound` (Tier C outline, Part 3.5).
* **Arbitrary finite sites — lower content bound and sector invariance**:
  * `neg_le_re_inner_holeT_of_mem_holeSector`: `−a' ‖ψ‖² ≤ re ⟪ψ, T ψ⟫` on
    `LApp.holeSector ι V true a'`.
  * `holeT_commute_Nsym`, `holeT_commute_sectorProj`, `holeT_mapsTo_holeSector`: `T` commutes with
    every symmetrizer/antisymmetrizer sum `N_m` and sector projection, and preserves every sector.
* **Unconditional forms of the lower bound and `eq:portbound` (second inequality)** for all
  `ι V E : Type` with `[Nonempty V]`:
  * `norm_holeT_le_of_mem_holeSector`: `‖T ψ‖ ≤ max(a, a') ‖ψ‖`;
  * `norm_insertV_gram_sub_one_le`, `norm_insertVE_gram_sub_one_le`:
    `‖(V†V − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖` (without and with a spectator `E`);
  * `one_sub_le_norm_insertV_sq`, `one_sub_le_norm_insertVE_sq`:
    `(1 − a'/h) ‖ψ‖² ≤ ‖V ψ‖²` on column sectors (without and with a spectator `E`);
  * `insertVE_gram_sub_one_commute_sectorProj`: `(V ⊗ I_E)†(V ⊗ I_E) − I` commutes with every
    one-hole sector projection;
  * `one_sub_smul_sectorProj_le_insertVE_gram`:
    `(1 − a'/h) P'_{a'} ⪯ P'_{a'} (V ⊗ I_E)† (V ⊗ I_E) P'_{a'}`;
  * `neg_smul_twoSidedProj_le_insertVE_gram_sub_one` and
    `twoSidedProj_mul_insertVE_gram_sub_one_le`:
    `−(a'/h) P_a P'_{a'} ⪯ P_a P'_{a'} ((V ⊗ I_E)†(V ⊗ I_E) − I) P_a P'_{a'} ⪯ (a/h) P_a P'_{a'}`;
  * `norm_insertVE_gram_sub_one_mul_sectorProj_le`,
    `norm_sectorProj_mul_insertVE_gram_sub_one_le`,
    `norm_sectorProj_mul_insertVE_gram_sub_one_mul_sectorProj_le`:
    L2 operator-norm bounds `≤ max(a, a')/h` on right-, left- and two-sided-projected
    `(V ⊗ I_E)†(V ⊗ I_E) − I`.

## Names (plan → Lean)

| plan | here |
|---|---|
| `portBoundTwoSided : PortBoundTwoSided` | `portBoundTwoSided : LApp.PortBoundTwoSided` |
| `PortBoundTwoSided` at fixed `(a, a')` | `portBoundTwoSidedAt a a' : LApp.PortBoundTwoSidedAt a a'` |
| `ContentBoundTwoSided` | `contentBoundTwoSided : LApp.ContentBoundTwoSided` |
| `ContentBoundTwoSided` at fixed `(a, a')` | `contentBoundTwoSidedAt a a' : LApp.ContentBoundTwoSidedAt a a'` |

## Conventions

* As in `PBTPortBound`, `LAppPortBound` and `PBTOneHole`: `t = false` selects first-row sectors
  (`ker N_{a+1}`, symmetrizers) and `t = true` selects first-column sectors (antisymmetrizers,
  sign twist); matrices act on `EuclideanSpace ℂ _` via `Matrix.toEuclideanLin`; Loewner
  inequalities use `open scoped MatrixOrder`, and operator norms use
  `open scoped Matrix.Norms.L2Operator` (scoped to the operator-norm section so vector norms stay
  unambiguous).
* Edge cases: no positivity hypothesis on `k`, `a`, `a'`, `|ι|` or `|E|` is needed.  When `k = 0`
  or `ι` is empty, the one-hole space is `0`; when `k = 1`, `holeT = 0` and `V†V = I`; when
  `a = 0` or `a' = 0` and `k ≥ 2`, the sector is `0`; when `a' > h`, `1 − a'/h < 0 ≤ ‖V ψ‖²`.
  Only the forms involving `insertV`/`insertVE` (and `LApp.ContentBoundTwoSidedAt`) require
  `[Nonempty V]` so that `h = Fintype.card V > 0`.

## Consumers

* `TCFinal`: passes `PBT.portBound` (from `PBTPortBound`) and `PBT.portBoundTwoSided` (from this
  module) to `LAppFixedBound.fixedError_of_portBound` to discharge `LApp.PortBoundTwoSided`
  unconditionally and close `FixedErrorStatement` for Theorem 2.
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

noncomputable section

/-! ### One-hole column and two-sided sectors on `Fin k` -/

section OneHole

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **One-hole column sector containment**: on `Fin (k + 1)` partner sites, the one-hole column
sector `LApp.holeSector (Fin (k + 1)) V true a'` (`⊕_i ker N'_{a'+1}` on the remaining sites,
antisymmetrizers / sign twist) lies in the induced-module sector of Young diagrams with first
column at most `a'` (`PBTOneHole`, `PBTFirstRow`). -/
theorem holeSector_col_le_holeShapeSector {k : ℕ} (a' : ℕ) :
    LApp.holeSector (Fin (k + 1)) V true a' ≤
      holeShapeSector (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V)
        (fun α => α.colLen 0 ≤ a') :=
  holeSector_le_holeShapeSector (tensor_sector_le_iSup_shapeSpace_colLen a')

/-- **One-hole two-sided sector containment**: on `Fin (k + 1)` partner sites, the intersection of
the row sector (`a`) and column sector (`a'`) lies in the induced-module sector of Young diagrams
with first row at most `a` and first column at most `a'` (`holeShapeSector_inf`). -/
theorem holeSector_inf_le_holeShapeSector {k : ℕ} (a a' : ℕ) :
    LApp.holeSector (Fin (k + 1)) V false a ⊓ LApp.holeSector (Fin (k + 1)) V true a' ≤
      holeShapeSector (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V)
        (fun α => α.rowLen 0 ≤ a ∧ α.colLen 0 ≤ a') := by
  rw [← holeShapeSector_inf (P := holeProj (Fin (k + 1)) V) (holeRep_isUnitary V (k + 1))]
  exact inf_le_inf (holeSector_row_le_holeShapeSector a) (holeSector_col_le_holeShapeSector a')

/-- **Lower content bound from the first column on `Fin k`** (unconditional, including `k = 0` and
empty `V`): on the one-hole sector of first column at most `a'`, `−a' ‖ψ‖² ≤ re ⟪ψ, T ψ⟫`. -/
theorem neg_le_re_inner_holeT_fin {k a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin k) V)}
    (hψ : ψ ∈ LApp.holeSector (Fin k) V true a') :
    -(a' : ℝ) * ‖ψ‖ ^ 2 ≤
      (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT (Fin k) V) ψ)).re := by
  cases k with
  | zero =>
    have h0 : ψ = 0 := PiLp.ext fun c => (Nat.not_lt_zero _ c.1.2).elim
    subst h0
    simp
  | succ k =>
    rw [toEuclideanLin_holeT]
    exact (isHoleDecomp_holeRep V k).neg_le_re_inner_holeOp (holeRep_isUnitary V (k + 1))
      (holeSector_col_le_holeShapeSector a' hψ)

/-- **Two-sided content bound on `Fin k`** (unconditional, including `k = 0` and empty `V`): on
the intersection of the row sector (`a`) and column sector (`a'`),
`‖T ψ‖ ≤ max(a, a') ‖ψ‖`. -/
theorem norm_holeT_fin_apply_le {k a a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin k) V)}
    (hψ : ψ ∈ LApp.holeSector (Fin k) V false a)
    (hψ' : ψ ∈ LApp.holeSector (Fin k) V true a') :
    ‖Matrix.toEuclideanLin (LApp.holeT (Fin k) V) ψ‖ ≤ ((max a a' : ℕ) : ℝ) * ‖ψ‖ := by
  cases k with
  | zero =>
    have h0 : ψ = 0 := PiLp.ext fun c => (Nat.not_lt_zero _ c.1.2).elim
    subst h0
    simp
  | succ k =>
    exact norm_holeT_apply_le (tensor_sector_le_iSup_shapeSpace_rowLen a)
      (tensor_sector_le_iSup_shapeSpace_colLen a') hψ hψ'

end OneHole

/-! ### `ContentBoundTwoSided` and `PortBoundTwoSided` (external result X2) -/

/-- **Two-sided content bound at `(a, a')`**: on the intersection of the one-hole row sector (`a`)
and column sector (`a'`) for any finite site set `ι` and nonempty finite letter set `V`,
`‖T ψ‖ ≤ max(a, a') ‖ψ‖`. -/
theorem contentBoundTwoSidedAt (a a' : ℕ) : LApp.ContentBoundTwoSidedAt a a' :=
  contentBoundTwoSidedAt_of_tensor_sector
    (fun _ _ _ _ => tensor_sector_le_iSup_shapeSpace_rowLen a)
    (fun _ _ _ _ => tensor_sector_le_iSup_shapeSpace_colLen a')

/-- **`contentBoundTwoSided : LApp.ContentBoundTwoSided`**: the two-sided content bound for all
`a, a' : ℕ`. -/
theorem contentBoundTwoSided : LApp.ContentBoundTwoSided :=
  contentBoundTwoSidedAt

/-- **Two-sided port bound at `(a, a')`**: the second inequality of `eq:portbound` at row bound
`a` and column bound `a'`, `‖((V ⊗ I_E)†(V ⊗ I_E) − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖` on
`LApp.holeSectorE ι V E false a ∩ LApp.holeSectorE ι V E true a'`. -/
theorem portBoundTwoSidedAt (a a' : ℕ) : LApp.PortBoundTwoSidedAt a a' :=
  LApp.portBoundTwoSidedAt_of_contentBoundTwoSidedAt (contentBoundTwoSidedAt a a')

/-- **`portBoundTwoSided : LApp.PortBoundTwoSided`** (plan name, Tier C outline Part 5.11,
Part 5.12 and Part 3.5, external result X2): the second inequality of `eq:portbound` for all
`a, a' : ℕ`, proved from `contentBoundTwoSided` via
`LApp.portBoundTwoSided_of_contentBoundTwoSided`. -/
theorem portBoundTwoSided : LApp.PortBoundTwoSided :=
  LApp.portBoundTwoSided_of_contentBoundTwoSided contentBoundTwoSided

/-! ### Arbitrary finite sites: lower content bound and sector invariance -/

section ArbitrarySites

variable (ι V : Type*) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- **Lower content bound from the first column** for arbitrary finite sites `ι` and letters `V`
(without `[Nonempty V]`): on `LApp.holeSector ι V true a'`, `−a' ‖ψ‖² ≤ re ⟪ψ, T ψ⟫`.

Proof route: relabel sites by `e := Fintype.equivFin ι : ι ≃ Fin (Fintype.card ι)`.  The induced
bijection `φ : HoleIdx ι V ≃ HoleIdx (Fin (Fintype.card ι)) V`,
`⟨i, y⟩ ↦ ⟨e i, fun j => y ⟨e.symm j.1, …⟩⟩`, is a field map (`LApp.SiteFamily.IsFieldMap`) from
`LApp.holeSites ι V` to `(LApp.holeSites (Fin (Fintype.card ι)) V).comap e.toEmbedding` with
`w = id`.  Its permutation matrix `R = (1).submatrix id φ` maps `LApp.holeSector ι V true a'`
into `LApp.holeSector (Fin (Fintype.card ι)) V true a'` (`IsFieldMap.mapsTo_sector`,
`comap_sector`, `Finset.map_univ_equiv`), preserves norms and inner products (`Equiv.sum_comp`),
and satisfies `holeT (Fin (Fintype.card ι)) V * R = R * holeT ι V` (entrywise,
`LApp.holeT_apply`).  Apply `neg_le_re_inner_holeT_fin` to `R ψ`. -/
private def relabelHoleIdx {ι κ V : Type*} (e : ι ≃ κ) :
    LApp.HoleIdx ι V ≃ LApp.HoleIdx κ V where
  toFun c := ⟨e c.1, fun j => c.2 ⟨e.symm j.1, fun h =>
    j.2 ((Equiv.apply_symm_apply e j.1).symm.trans (congrArg e h))⟩⟩
  invFun d := ⟨e.symm d.1, fun l => d.2 ⟨e l.1, fun h =>
    l.2 ((Equiv.symm_apply_apply e l.1).symm.trans (congrArg e.symm h))⟩⟩
  left_inv c := holeIdx_ext (Equiv.symm_apply_apply e c.1) fun l _ _ =>
    congrArg c.2 (Subtype.ext (Equiv.symm_apply_apply e l))
  right_inv d := holeIdx_ext (Equiv.apply_symm_apply e d.1) fun j _ _ =>
    congrArg d.2 (Subtype.ext (Equiv.apply_symm_apply e j))

private theorem isFieldMap_relabelHoleIdx {ι κ V : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) :
    (LApp.holeSites ι V).IsFieldMap ((LApp.holeSites κ V).comap e.toEmbedding) id
      (relabelHoleIdx e) where
  get_map j c := by
    simp only [LApp.SiteFamily.comap_lens, Equiv.coe_toEmbedding, LApp.holeSites_lens,
      LApp.holeLens_get, Option.map_id_apply]
    by_cases hj : j = c.1
    · have he : e j = (relabelHoleIdx e c).1 := congrArg e hj
      rw [dif_pos he, dif_pos hj]
    · have he : e j ≠ (relabelHoleIdx e c).1 := e.injective.ne hj
      rw [dif_neg he, dif_neg hj]
      exact congrArg some (congrArg c.2 (Subtype.ext (Equiv.symm_apply_apply e j)))
  set_map j c v := by
    simp only [LApp.SiteFamily.comap_lens, Equiv.coe_toEmbedding, LApp.holeSites_lens,
      LApp.holeLens_set, id_eq]
    by_cases hj : j = c.1
    · have he : e j = (relabelHoleIdx e c).1 := congrArg e hj
      rw [dif_pos he, dif_pos hj]
    · have he : e j ≠ (relabelHoleIdx e c).1 := e.injective.ne hj
      rw [dif_neg he, dif_neg hj]
      refine holeIdx_ext rfl fun l _ _ => ?_
      dsimp only [relabelHoleIdx, Equiv.coe_fn_mk]
      simp only [Function.update_apply, Subtype.mk.injEq, Equiv.symm_apply_eq]

private theorem holeT_relabelHoleIdx {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq V] (e : ι ≃ κ) (c d : LApp.HoleIdx ι V) :
    LApp.holeT κ V (relabelHoleIdx e c) (relabelHoleIdx e d) = LApp.holeT ι V c d := by
  rw [LApp.holeT_apply, LApp.holeT_apply]
  by_cases h : c.1 = d.1
  · have he : (relabelHoleIdx e c).1 = (relabelHoleIdx e d).1 := congrArg e h
    rw [dif_pos he, dif_pos h]
  · have he : (relabelHoleIdx e c).1 ≠ (relabelHoleIdx e d).1 := e.injective.ne h
    rw [dif_neg he, dif_neg h]
    have hiff : ((relabelHoleIdx e c).2 ⟨(relabelHoleIdx e d).1, Ne.symm (e.injective.ne h)⟩ =
          (relabelHoleIdx e d).2 ⟨(relabelHoleIdx e c).1, e.injective.ne h⟩ ∧
        ∀ (l : κ) (hc : l ≠ (relabelHoleIdx e c).1) (hd : l ≠ (relabelHoleIdx e d).1),
          (relabelHoleIdx e c).2 ⟨l, hc⟩ = (relabelHoleIdx e d).2 ⟨l, hd⟩) ↔
        (c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun l hlc hld => ?_⟩
        · have := h1
          dsimp only [relabelHoleIdx, Equiv.coe_fn_mk] at this
          convert this using 2 <;> exact Subtype.ext (Equiv.symm_apply_apply e _).symm
        · have := h2 (e l) (e.injective.ne hlc) (e.injective.ne hld)
          dsimp only [relabelHoleIdx, Equiv.coe_fn_mk] at this
          convert this using 2 <;> exact Subtype.ext (Equiv.symm_apply_apply e l).symm
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun l hlc hld => ?_⟩
        · dsimp only [relabelHoleIdx, Equiv.coe_fn_mk]
          convert h1 using 2 <;> exact Subtype.ext (Equiv.symm_apply_apply e _)
        · have hlc' : e.symm l ≠ c.1 := fun h' => hlc (by rw [← Equiv.apply_symm_apply e l, h']; rfl)
          have hld' : e.symm l ≠ d.1 := fun h' => hld (by rw [← Equiv.apply_symm_apply e l, h']; rfl)
          exact h2 (e.symm l) hlc' hld'
    simp only [hiff]

private theorem holeT_apply_eq_ite_aux {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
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

private theorem holeSites_writeOn_fst {ι V : Type*} [DecidableEq ι] (T : Finset ι)
    (g : T → V) (c : LApp.HoleIdx ι V) :
    ((LApp.holeSites ι V).writeOn T g c).1 = c.1 := by
  change (T.attach.toList.foldr (fun (i : T) ω' => (LApp.holeLens ι V i).set ω' (g i)) c).1 = c.1
  induction T.attach.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, LApp.holeLens_set]
    split_ifs <;> exact ih

private theorem holeSites_symProjAt_eq_zero_of_fst_ne {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (t : Bool) (T : Finset ι) {c d : LApp.HoleIdx ι V}
    (h : c.1 ≠ d.1) : (LApp.holeSites ι V).symProjAt t T c d = 0 := by
  rw [LApp.SiteFamily.symProjAt, TC.Lens.op_apply]
  cases hl : ((LApp.holeSites ι V).lensOn T).link c d with
  | none => rfl
  | some p =>
    exfalso
    have hset := ((TC.Lens.link_eq_some_iff ((LApp.holeSites ι V).lensOn_lawful T)).mp hl).2
    have hfst : (((LApp.holeSites ι V).lensOn T).set c p.2).1 = c.1 := by
      dsimp only [LApp.SiteFamily.lensOn]
      split_ifs
      · exact holeSites_writeOn_fst T p.2 c
      · rfl
    exact h (hfst.symm.trans (congrArg Sigma.fst hset))

theorem neg_le_re_inner_holeT_of_mem_holeSector {a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)} (hψ : ψ ∈ LApp.holeSector ι V true a') :
    -(a' : ℝ) * ‖ψ‖ ^ 2 ≤
      (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re := by
  let k := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let φ : LApp.HoleIdx ι V ≃ LApp.HoleIdx (Fin k) V := relabelHoleIdx e
  let R : Matrix (LApp.HoleIdx (Fin k) V) (LApp.HoleIdx ι V) ℂ :=
    (1 : Matrix (LApp.HoleIdx (Fin k) V) (LApp.HoleIdx (Fin k) V) ℂ).submatrix id φ
  let ψ' : EuclideanSpace ℂ (LApp.HoleIdx (Fin k) V) := Matrix.toEuclideanLin R ψ
  have hψ'_apply : ∀ d, ψ' d = ψ (φ.symm d) := fun d => by
    show (R *ᵥ WithLp.ofLp ψ) d = ψ (φ.symm d)
    simp only [R, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    rw [Fintype.sum_eq_single (φ.symm d)]
    · rw [φ.apply_symm_apply, if_pos rfl, one_mul]
    · intro c hc
      have hne : d ≠ φ c := fun h => hc (by rw [h, φ.symm_apply_apply])
      rw [if_neg hne, zero_mul]
  have hψ'_mem : ψ' ∈ LApp.holeSector (Fin k) V true a' := by
    have hmaps := (isFieldMap_relabelHoleIdx e).mapsTo_sector Function.injective_id φ.injective
      true a' Finset.univ
    rw [LApp.SiteFamily.comap_sector, Finset.map_univ_equiv] at hmaps
    exact hmaps hψ
  have hnorm : ‖ψ'‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [hψ'_apply]
    exact Equiv.sum_comp φ.symm (fun c => ‖ψ c‖ ^ 2)
  have hT_apply : ∀ d, Matrix.toEuclideanLin (LApp.holeT (Fin k) V) ψ' d =
      Matrix.toEuclideanLin (LApp.holeT ι V) ψ (φ.symm d) := fun d => by
    show (LApp.holeT (Fin k) V *ᵥ WithLp.ofLp ψ') d =
      (LApp.holeT ι V *ᵥ WithLp.ofLp ψ) (φ.symm d)
    simp only [Matrix.mulVec, dotProduct]
    change ∑ d', LApp.holeT (Fin k) V d d' * ψ' d' =
      ∑ c', LApp.holeT ι V (φ.symm d) c' * ψ c'
    simp_rw [hψ'_apply]
    rw [← Equiv.sum_comp φ (fun d' => LApp.holeT (Fin k) V d d' * ψ (φ.symm d'))]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [φ.symm_apply_apply]
    congr 1
    conv_lhs => rw [show d = φ (φ.symm d) from (φ.apply_symm_apply d).symm]
    exact holeT_relabelHoleIdx e (φ.symm d) c'
  have hinner : inner ℂ ψ' (Matrix.toEuclideanLin (LApp.holeT (Fin k) V) ψ') =
      inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    change ∑ d, Matrix.toEuclideanLin (LApp.holeT (Fin k) V) ψ' d * star (ψ' d) =
      ∑ c, Matrix.toEuclideanLin (LApp.holeT ι V) ψ c * star (ψ c)
    simp_rw [hT_apply, hψ'_apply]
    exact Equiv.sum_comp φ.symm (fun c => Matrix.toEuclideanLin (LApp.holeT ι V) ψ c * star (ψ c))
  rw [← hnorm, ← hinner]
  exact neg_le_re_inner_holeT_fin hψ'_mem

/-- **`T` commutes with every (anti)symmetrizer sum `N_m`**: for any twist `t` and subset size
`m`, `LApp.holeT ι V` commutes with `(LApp.holeSites ι V).Nsym t m Finset.univ`.

Proof route: decompose `holeT ι V = ∑ j : ι, ∑ i ∈ Finset.univ.erase j, R_{swap i j} * P_j`,
where `R_σ = (1).submatrix id (holeMove ι V σ)` (`holeRep_eq_toEuclideanLin`) and `P_j` is the
diagonal projection onto `{c | c.1 = j}` (`Matrix.diagonal (fun c => if c.1 = j then 1 else 0)`),
checked entrywise via `LApp.holeT_apply`, `holeMove_fst`, `holeMove_snd`, `holeIdx_ext`.  First,
each `R_σ` commutes with `Nsym t m univ`: by `isFieldMap_holeMove` and `IsFieldMap.symProjAt_mul`,
`symProjAt t (T.map σ.toEmbedding) * R_σ = R_σ * symProjAt t T`, and `T ↦ T.map σ.toEmbedding`
permutes `univ.powersetCard m` (`Finset.sum_nbij'`).  Second, each `P_j` commutes with every
`symProjAt t T` (hence with `Nsym t m univ`): writing sites via `holeLens` never changes `c.1`,
so `(symProjAt t T) c d = 0` whenever `c.1 ≠ d.1`.  Conclude by `Commute.sum_left` and
`Commute.mul_left`. -/
theorem holeT_commute_Nsym (t : Bool) (m : ℕ) :
    Commute (LApp.holeT ι V) ((LApp.holeSites ι V).Nsym t m Finset.univ) := by
  let R : Equiv.Perm ι → Matrix (LApp.HoleIdx ι V) (LApp.HoleIdx ι V) ℂ := fun σ =>
    (1 : Matrix (LApp.HoleIdx ι V) (LApp.HoleIdx ι V) ℂ).submatrix id (holeMove ι V σ)
  let P : ι → Matrix (LApp.HoleIdx ι V) (LApp.HoleIdx ι V) ℂ := fun j =>
    Matrix.diagonal fun c => if c.1 = j then (1 : ℂ) else 0
  have hT_eq : LApp.holeT ι V =
      ∑ j : ι, ∑ i ∈ Finset.univ.erase j, R (Equiv.swap i j) * P j := by
    ext c d
    have hterm : ∀ (j i : ι),
        (R (Equiv.swap i j) * P j) c d =
          if d.1 = j ∧ c = holeMove ι V (Equiv.swap i j) d then (1 : ℂ) else 0 := by
      intro j i
      simp only [R, P, Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      by_cases hd : d.1 = j <;> by_cases hc : c = holeMove ι V (Equiv.swap i j) d <;>
        simp [hd, hc]
    simp only [Matrix.sum_apply]
    simp_rw [hterm]
    rw [Fintype.sum_eq_single d.1]
    · by_cases hcd : c.1 = d.1
      · rw [LApp.holeT_apply, dif_pos hcd]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hine : i ≠ d.1 := (Finset.mem_erase.mp hi).1
        rw [if_neg]
        rintro ⟨_, hmove⟩
        have hfst := congrArg Sigma.fst hmove
        rw [holeMove_fst, Equiv.swap_apply_right, hcd] at hfst
        exact hine hfst.symm
      · rw [holeT_apply_eq_ite_aux c d hcd]
        symm
        rw [Finset.sum_eq_single c.1]
        · have hsq : Equiv.swap c.1 d.1 * Equiv.swap c.1 d.1 = 1 :=
            Equiv.ext fun x => Equiv.swap_apply_self c.1 d.1 x
          have hiff : (d.1 = d.1 ∧ c = holeMove ι V (Equiv.swap c.1 d.1) d) ↔
              d = holeMove ι V (Equiv.swap c.1 d.1) c := by
            constructor
            · rintro ⟨_, hc⟩
              exact ((congrArg (holeMove ι V (Equiv.swap c.1 d.1)) hc).trans
                (by rw [← holeMove_mul, hsq, holeMove_one])).symm
            · intro hd
              exact ⟨rfl, ((congrArg (holeMove ι V (Equiv.swap c.1 d.1)) hd).trans
                (by rw [← holeMove_mul, hsq, holeMove_one])).symm⟩
          rw [if_congr hiff rfl rfl]
        · intro i _ hi
          rw [if_neg]
          rintro ⟨_, hmove⟩
          have hfst := congrArg Sigma.fst hmove
          rw [holeMove_fst, Equiv.swap_apply_right] at hfst
          exact hi hfst.symm
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hcd, Finset.mem_univ c.1⟩) hnot
    · intro j hj
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      rintro ⟨hdj, _⟩
      exact hj hdj.symm
  have hR_comm : ∀ σ : Equiv.Perm ι,
      Commute (R σ) ((LApp.holeSites ι V).Nsym t m Finset.univ) := by
    intro σ
    rw [Commute, SemiconjBy, LApp.SiteFamily.Nsym_def, Matrix.mul_sum, Matrix.sum_mul]
    have hstep : ∀ T : Finset ι,
        R σ * (LApp.holeSites ι V).symProjAt t T =
          (LApp.holeSites ι V).symProjAt t (T.map σ.toEmbedding) * R σ := by
      intro T
      have h := (isFieldMap_holeMove ι V σ).symProjAt_mul Function.injective_id
        (holeMove_injective ι V σ) t T
      rw [LApp.SiteFamily.comap_symProjAt] at h
      exact h.symm
    simp_rw [hstep]
    refine Finset.sum_nbij' (fun T => T.map σ.toEmbedding) (fun T => T.map σ⁻¹.toEmbedding)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
    · intro T hT
      rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
    · intro T _
      ext x
      simp [Equiv.Perm.inv_def]
    · intro T _
      ext x
      simp [Equiv.Perm.inv_def]
    · intro T _
      rfl
  have hP_comm : ∀ j : ι,
      Commute (P j) ((LApp.holeSites ι V).Nsym t m Finset.univ) := by
    intro j
    rw [LApp.SiteFamily.Nsym_def]
    refine Commute.sum_right _ _ _ fun T _ => ?_
    rw [Commute, SemiconjBy]
    ext c d
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hcd : c.1 = d.1
    · rw [hcd]
      exact mul_comm _ _
    · rw [holeSites_symProjAt_eq_zero_of_fst_ne t T hcd, mul_zero, zero_mul]
  rw [hT_eq]
  exact Commute.sum_left _ _ _ fun j _ =>
    Commute.sum_left _ _ _ fun i _ =>
      (hR_comm (Equiv.swap i j)).mul_left (hP_comm j)

/-- **`T` commutes with every one-hole sector projection** (`holeT_commute_Nsym`,
`LApp.nullProj_commute`). -/
theorem holeT_commute_sectorProj (t : Bool) (a : ℕ) :
    Commute (LApp.holeT ι V) ((LApp.holeSites ι V).sectorProj t a Finset.univ) :=
  (LApp.nullProj_commute (holeT_commute_Nsym ι V t (a + 1)).symm).symm

/-- **`T` preserves every one-hole sector** (`t = false`: first row; `t = true`: first column). -/
theorem holeT_mapsTo_holeSector (t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin (LApp.holeT ι V))
      (LApp.holeSector ι V t a) (LApp.holeSector ι V t a) := by
  intro ψ hψ
  rw [SetLike.mem_coe, LApp.holeSector, LApp.SiteFamily.mem_sector_iff] at hψ ⊢
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    ← (holeT_commute_Nsym ι V t (a + 1)).eq, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_zero]

end ArbitrarySites

/-! ### Unconditional forms of the lower bound and the two-sided port bound `eq:portbound` -/

section Forms

variable (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]

/-- Vector form of `contentBoundTwoSided` for arbitrary finite sites `ι` and nonempty letters
`V`: `‖T ψ‖ ≤ max(a, a') ‖ψ‖` on the intersection of the row sector (`a`) and column sector
(`a'`). -/
theorem norm_holeT_le_of_mem_holeSector {a a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)}
    (hψ : ψ ∈ LApp.holeSector ι V false a) (hψ' : ψ ∈ LApp.holeSector ι V true a') :
    ‖Matrix.toEuclideanLin (LApp.holeT ι V) ψ‖ ≤ ((max a a' : ℕ) : ℝ) * ‖ψ‖ :=
  contentBoundTwoSidedAt a a' ι V ψ hψ hψ'

/-- **Spectator-free vector form of `eq:portbound` (second inequality)**: on the intersection of
the row sector (`a`) and column sector (`a'`), `‖(V†V − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖` with
`h = Fintype.card V`. -/
theorem norm_insertV_gram_sub_one_le {a a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)}
    (hψ : ψ ∈ LApp.holeSector ι V false a) (hψ' : ψ ∈ LApp.holeSector ι V true a') :
    ‖Matrix.toEuclideanLin ((LApp.insertV ι V)ᴴ * LApp.insertV ι V - 1) ψ‖ ≤
      ((max a a' : ℕ) : ℝ) / Fintype.card V * ‖ψ‖ := by
  rw [LApp.insertV_gram, add_sub_cancel_left, map_smul, LinearMap.smul_apply, norm_smul,
    norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_holeT_le_of_mem_holeSector ι V hψ hψ')
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Spectator-free lower bound from the first column**: on the one-hole sector of first column at
most `a'`, `(1 − a'/h) ‖ψ‖² ≤ ‖V ψ‖²` with `h = Fintype.card V` (companion to
`PBTPortBound.norm_insertV_sq_le`).

Proof route: as `PBTPortBound.norm_insertV_sq_le`, writing
`‖V ψ‖² = re ⟪ψ, V†V ψ⟫ = ‖ψ‖² + h⁻¹ re ⟪ψ, T ψ⟫` via `LApp.insertV_gram`, and bounding
`re ⟪ψ, T ψ⟫ ≥ −a' ‖ψ‖²` by `neg_le_re_inner_holeT_of_mem_holeSector`. -/
theorem one_sub_le_norm_insertV_sq {a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)} (hψ : ψ ∈ LApp.holeSector ι V true a') :
    (1 - (a' : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (LApp.insertV ι V) ψ‖ ^ 2 := by
  have hnorm : ‖Matrix.toEuclideanLin (LApp.insertV ι V) ψ‖ ^ 2 =
      (inner ℂ ψ (Matrix.toEuclideanLin ((LApp.insertV ι V)ᴴ * LApp.insertV ι V) ψ)).re := by
    have h1 : ‖Matrix.toEuclideanLin (LApp.insertV ι V) ψ‖ ^ 2 =
        (inner ℂ (Matrix.toEuclideanLin (LApp.insertV ι V) ψ)
          (Matrix.toEuclideanLin (LApp.insertV ι V) ψ)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [h1]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, dotProduct_comm]
  rw [hnorm, LApp.insertV_gram, map_add, map_smul, Matrix.toLpLin_one, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right, Complex.add_re]
  have hself : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  have hre : ((Fintype.card V : ℂ)⁻¹ *
      inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re =
      (Fintype.card V : ℝ)⁻¹ *
        (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re := by
    have hcast : (Fintype.card V : ℂ)⁻¹ = (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hself, hre]
  have hT := neg_le_re_inner_holeT_of_mem_holeSector ι V hψ
  have hinv : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hT hinv
  linarith [show (1 - (a' : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 =
      ‖ψ‖ ^ 2 + (Fintype.card V : ℝ)⁻¹ * (-(a' : ℝ) * ‖ψ‖ ^ 2) by rw [div_eq_mul_inv]; ring]

variable [Fintype E] [DecidableEq E]

/-- **Vector form of `eq:portbound` (second inequality) with spectator `E`**: on the intersection
of `LApp.holeSectorE ι V E false a` and `LApp.holeSectorE ι V E true a'`,
`‖((V ⊗ I_E)†(V ⊗ I_E) − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖`. -/
theorem norm_insertVE_gram_sub_one_le {a a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V × E)}
    (hψ : ψ ∈ LApp.holeSectorE ι V E false a) (hψ' : ψ ∈ LApp.holeSectorE ι V E true a') :
    ‖Matrix.toEuclideanLin ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1) ψ‖ ≤
      ((max a a' : ℕ) : ℝ) / Fintype.card V * ‖ψ‖ :=
  portBoundTwoSidedAt a a' ι V E ψ hψ hψ'

/-- **Lower bound from the first column with spectator `E`**: on `LApp.holeSectorE ι V E true a'`,
`(1 − a'/h) ‖ψ‖² ≤ ‖(V ⊗ I_E) ψ‖²` (companion to `PBTPortBound.norm_insertVE_sq_le`).

Proof route: expand `‖ψ‖² = ∑_e ‖ψ_e‖²` and `‖(V ⊗ I_E) ψ‖² = ∑_e ‖V ψ_e‖²` over slices
`ψ_e := WithLp.toLp 2 (fun c => ψ (c, e))` (`EuclideanSpace.norm_sq_eq`, `Fintype.sum_prod_type`,
`LApp.insertVE`, `Matrix.kroneckerMap_apply`), use `LApp.mem_holeSectorE_iff` to place each `ψ_e`
in `LApp.holeSector ι V true a'`, and sum `one_sub_le_norm_insertV_sq` over `e : E`
(`Finset.sum_le_sum`, `Finset.mul_sum`). -/
theorem one_sub_le_norm_insertVE_sq {a' : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V × E)} (hψ : ψ ∈ LApp.holeSectorE ι V E true a') :
    (1 - (a' : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (LApp.insertVE ι V E) ψ‖ ^ 2 := by
  let slice : E → EuclideanSpace ℂ (LApp.HoleIdx ι V) := fun e => WithLp.toLp 2 fun c => ψ (c, e)
  have hψ_sq : ‖ψ‖ ^ 2 = ∑ e : E, ‖slice e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hslice_apply : ∀ (p : LApp.FullIdx ι V) (e : E),
      Matrix.toEuclideanLin (LApp.insertVE ι V E) ψ (p, e) =
        Matrix.toEuclideanLin (LApp.insertV ι V) (slice e) p := by
    intro p e
    show (LApp.insertVE ι V E *ᵥ WithLp.ofLp ψ) (p, e) =
      (LApp.insertV ι V *ᵥ WithLp.ofLp (slice e)) p
    simp only [LApp.insertVE, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single e]
    · simp only [↓reduceIte, mul_one]
      rfl
    · intro e' _ he'
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg he'.symm, mul_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ e) hnot
  have hV_sq : ‖Matrix.toEuclideanLin (LApp.insertVE ι V E) ψ‖ ^ 2 =
      ∑ e : E, ‖Matrix.toEuclideanLin (LApp.insertV ι V) (slice e)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hslice_apply p e]
  rw [hψ_sq, hV_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    one_sub_le_norm_insertV_sq ι V ((LApp.mem_holeSectorE_iff ι V E true a' ψ).mp hψ e)

/-- **`(V ⊗ I_E)†(V ⊗ I_E) − I` commutes with every one-hole sector projection** (`t = false` or
`t = true`).

Proof route: by `LApp.insertVE_gram`,
`(insertVE ι V E)ᴴ * insertVE ι V E − 1 = ((Fintype.card V : ℂ)⁻¹ • holeT ι V) ⊗ₖ 1`
(using `Matrix.add_kronecker`, `Matrix.one_kronecker_one`), and by `LApp.holeSitesE_symProjAt`,
`(holeSitesE ι V E).Nsym t (a + 1) Finset.univ = (holeSites ι V).Nsym t (a + 1) Finset.univ ⊗ₖ 1`
(linearity of `⊗ₖ` over sums).  These commute by `holeT_commute_Nsym` and
`Matrix.mul_kronecker_mul`; apply `LApp.nullProj_commute`. -/
theorem insertVE_gram_sub_one_commute_sectorProj (t : Bool) (a : ℕ) :
    Commute ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1)
      ((LApp.holeSitesE ι V E).sectorProj t a Finset.univ) := by
  open scoped Kronecker in
  have hcomm : Commute ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1)
      ((LApp.holeSitesE ι V E).Nsym t (a + 1) Finset.univ) := by
    have hG : (LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1 =
        ((Fintype.card V : ℂ)⁻¹ • LApp.holeT ι V) ⊗ₖ (1 : Matrix E E ℂ) := by
      rw [LApp.insertVE_gram, Matrix.add_kronecker, Matrix.one_kronecker_one, add_sub_cancel_left]
    have hN : (LApp.holeSitesE ι V E).Nsym t (a + 1) Finset.univ =
        (LApp.holeSites ι V).Nsym t (a + 1) Finset.univ ⊗ₖ (1 : Matrix E E ℂ) := by
      ext ⟨c, e⟩ ⟨d, e'⟩
      simp only [LApp.SiteFamily.Nsym_def, Matrix.sum_apply, LApp.holeSitesE_symProjAt,
        Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [hG, hN, Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ((holeT_commute_Nsym ι V t (a + 1)).smul_left _).eq]
  rw [LApp.SiteFamily.sectorProj_def]
  exact (LApp.nullProj_commute hcomm.symm).symm

/-- **Compressed Loewner lower bound on the column sector**:
`(1 − a'/h) P'_{a'} ⪯ P'_{a'} (V ⊗ I_E)† (V ⊗ I_E) P'_{a'}` (companion to
`PBTPortBound.sectorProj_mul_insertVE_gram_mul_sectorProj_le`).

Proof route: `Matrix.le_iff`; show the difference
`P' (V_Eᴴ V_E) P' − (1 − a'/h) • P'` is Hermitian (`sectorProj_isHermitian`, `Complex.conj_ofReal`)
and has nonnegative quadratic form on every `x`: setting `ψ := WithLp.toLp 2 (P' *ᵥ x)` gives
`ψ ∈ LApp.holeSectorE ι V E true a'` (`range_sectorProj`), and using `P'ᴴ = P'`, `P' * P' = P'`
reduces the quadratic form to `‖V_E ψ‖² − (1 − a'/h) ‖ψ‖² ≥ 0` by `one_sub_le_norm_insertVE_sq`. -/
private theorem star_dotProduct_self_eq {α : Type*} [Fintype α] (u : α → ℂ) :
    star u ⬝ᵥ u = ((‖(WithLp.toLp 2 u : EuclideanSpace ℂ α)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem twoSided_conj_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {Pa P' G : Matrix n n ℂ} {c : ℝ}
    (hPaH : Paᴴ = Pa) (hP'H : P'ᴴ = P')
    (hPaI : Pa * Pa = Pa) (hP'I : P' * P' = P')
    (hcomm : Pa * P' = P' * Pa) :
    ((c : ℂ) • P' ≤ P' * G * P' →
      (((c - 1 : ℝ) : ℂ) • (Pa * P') ≤ (Pa * P') * (G - 1) * (Pa * P'))) ∧
    (Pa * G * Pa ≤ (c : ℂ) • Pa →
      (Pa * P') * (G - 1) * (Pa * P') ≤ (((c - 1 : ℝ) : ℂ) • (Pa * P'))) := by
  have hPidem : (Pa * P') * (Pa * P') = Pa * P' := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P' Pa P', ← hcomm, Matrix.mul_assoc Pa P' P',
      hP'I, ← Matrix.mul_assoc, hPaI]
  have hsub_smul : (c : ℂ) • (Pa * P') - Pa * P' = ((c - 1 : ℝ) : ℂ) • (Pa * P') := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hsub_mul : (Pa * P') * G * (Pa * P') - Pa * P' = (Pa * P') * (G - 1) * (Pa * P') := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPidem]
  constructor
  · intro h
    have hconj := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same Pa
    rw [hPaH] at hconj
    have hsimp : Pa * (P' * G * P' - (c : ℂ) • P') * Pa =
        (Pa * P') * G * (Pa * P') - (c : ℂ) • (Pa * P') := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · have : Pa * (P' * G * P') * Pa = (Pa * P') * G * (P' * Pa) := by
          simp only [Matrix.mul_assoc]
        rw [this, hcomm.symm]
      · congr 1
        rw [Matrix.mul_assoc, hcomm.symm, ← Matrix.mul_assoc, hPaI]
    rw [hsimp] at hconj
    have hsub := sub_le_sub_right (Matrix.le_iff.mpr hconj) (Pa * P')
    rwa [hsub_smul, hsub_mul] at hsub
  · intro h
    have hconj := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same P'
    rw [hP'H] at hconj
    have hsimp : P' * ((c : ℂ) • Pa - Pa * G * Pa) * P' =
        (c : ℂ) • (Pa * P') - (Pa * P') * G * (Pa * P') := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · congr 1
        rw [← hcomm, Matrix.mul_assoc, hP'I]
      · have : P' * (Pa * G * Pa) * P' = (P' * Pa) * G * (Pa * P') := by
          simp only [Matrix.mul_assoc]
        rw [this, ← hcomm]
    rw [hsimp] at hconj
    have hsub := sub_le_sub_right (Matrix.le_iff.mpr hconj) (Pa * P')
    rwa [hsub_mul, hsub_smul] at hsub

theorem one_sub_smul_sectorProj_le_insertVE_gram (a' : ℕ) :
    ((1 - (a' : ℝ) / Fintype.card V : ℝ) : ℂ) •
        (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ ≤
      (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ *
        ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E) *
        (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ := by
  let P := (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ
  let Vm := LApp.insertVE ι V E
  let c : ℝ := 1 - (a' : ℝ) / Fintype.card V
  have hP : P.IsHermitian := (LApp.holeSitesE ι V E).sectorProj_isHermitian true a' Finset.univ
  have hPP : P * P = P := (LApp.holeSitesE ι V E).sectorProj_mul_self true a' Finset.univ
  rw [Matrix.le_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · change (P * (Vmᴴ * Vm) * P - (c : ℂ) • P)ᴴ = P * (Vmᴴ * Vm) * P - (c : ℂ) • P
    have hG : (Vmᴴ * Vm)ᴴ = Vmᴴ * Vm := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hP.eq, hG,
      ← Matrix.mul_assoc]
  · let ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V × E) := WithLp.toLp 2 (P *ᵥ x)
    have hψ : ψ ∈ LApp.holeSectorE ι V E true a' := by
      rw [LApp.holeSectorE, ← (LApp.holeSitesE ι V E).range_sectorProj]
      exact ⟨WithLp.toLp 2 x, by simp [Matrix.toLpLin_apply, P, ψ]⟩
    have h1 : star x ⬝ᵥ (P * (Vmᴴ * Vm) * P) *ᵥ x =
        ((‖Matrix.toEuclideanLin Vm ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hmid : star x ⬝ᵥ (P * (Vmᴴ * Vm) * P) *ᵥ x =
          star (Vm *ᵥ (P *ᵥ x)) ⬝ᵥ (Vm *ᵥ (P *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← hP.eq, ← Matrix.star_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hP.eq]
      rw [hmid, star_dotProduct_self_eq]
      rfl
    have h2 : star x ⬝ᵥ ((c : ℂ) • P) *ᵥ x = (c : ℂ) * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hPsq : star x ⬝ᵥ P *ᵥ x = star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
        conv_lhs => rw [← hPP]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hP.eq, ← Matrix.star_mulVec, hP.eq]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hPsq, star_dotProduct_self_eq]
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.le_def.mpr
      ⟨by rw [Complex.zero_re, Complex.ofReal_re]
          exact sub_nonneg.mpr (one_sub_le_norm_insertVE_sq ι V E hψ),
       by rw [Complex.zero_im, Complex.ofReal_im]⟩

/-- **Compressed Loewner lower bound on the two-sided sector**: with `P = P_a P'_{a'}`,
`−(a'/h) P ⪯ P ((V ⊗ I_E)†(V ⊗ I_E) − I) P`.

Proof route: conjugate `one_sub_smul_sectorProj_le_insertVE_gram` by
`P_a = (holeSitesE ι V E).sectorProj false a Finset.univ` (`Matrix.le_iff`,
`Matrix.PosSemidef.conjTranspose_mul_mul_same`, `sectorProj_isHermitian`), simplify using
`sectorProj_commute_nested` and `sectorProj_mul_self` to obtain
`(1 − a'/h) • P ≤ P * (V_Eᴴ V_E) * P`, and subtract `P = P * 1 * P` (`sub_le_sub_right`). -/
theorem neg_smul_twoSidedProj_le_insertVE_gram_sub_one (a a' : ℕ) :
    ((-(a' : ℝ) / Fintype.card V : ℝ) : ℂ) •
        ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) ≤
      ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) *
        ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1) *
        ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) := by
  have h := (twoSided_conj_sub_le
    (Pa := (LApp.holeSitesE ι V E).sectorProj false a Finset.univ)
    (P' := (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ)
    (G := (LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E)
    (c := 1 - (a' : ℝ) / Fintype.card V)
    ((LApp.holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ).eq
    ((LApp.holeSitesE ι V E).sectorProj_isHermitian true a' Finset.univ).eq
    ((LApp.holeSitesE ι V E).sectorProj_mul_self false a Finset.univ)
    ((LApp.holeSitesE ι V E).sectorProj_mul_self true a' Finset.univ)
    ((LApp.holeSitesE ι V E).sectorProj_commute_nested false true a a'
      (Or.inl Finset.Subset.rfl)).eq).1 (one_sub_smul_sectorProj_le_insertVE_gram ι V E a')
  rwa [show 1 - (a' : ℝ) / Fintype.card V - 1 = -(a' : ℝ) / Fintype.card V by ring] at h

/-- **Compressed Loewner upper bound on the two-sided sector**: with `P = P_a P'_{a'}`,
`P ((V ⊗ I_E)†(V ⊗ I_E) − I) P ⪯ (a/h) P`.

Proof route: conjugate `PBTPortBound.sectorProj_mul_insertVE_gram_mul_sectorProj_le` by
`P'_{a'} = (holeSitesE ι V E).sectorProj true a' Finset.univ` (`Matrix.le_iff`,
`Matrix.PosSemidef.conjTranspose_mul_mul_same`, `sectorProj_isHermitian`), simplify using
`sectorProj_commute_nested` and `sectorProj_mul_self` to obtain
`P * (V_Eᴴ V_E) * P ≤ (1 + a/h) • P`, and subtract `P = P * 1 * P` (`sub_le_sub_right`). -/
theorem twoSidedProj_mul_insertVE_gram_sub_one_le (a a' : ℕ) :
    ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) *
        ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1) *
        ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) ≤
      (((a : ℝ) / Fintype.card V : ℝ) : ℂ) •
        ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) := by
  have h := (twoSided_conj_sub_le
    (Pa := (LApp.holeSitesE ι V E).sectorProj false a Finset.univ)
    (P' := (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ)
    (G := (LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E)
    (c := 1 + (a : ℝ) / Fintype.card V)
    ((LApp.holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ).eq
    ((LApp.holeSitesE ι V E).sectorProj_isHermitian true a' Finset.univ).eq
    ((LApp.holeSitesE ι V E).sectorProj_mul_self false a Finset.univ)
    ((LApp.holeSitesE ι V E).sectorProj_mul_self true a' Finset.univ)
    ((LApp.holeSitesE ι V E).sectorProj_commute_nested false true a a'
      (Or.inl Finset.Subset.rfl)).eq).2 (sectorProj_mul_insertVE_gram_mul_sectorProj_le ι V E a)
  rwa [show 1 + (a : ℝ) / Fintype.card V - 1 = (a : ℝ) / Fintype.card V by ring] at h

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- **L2 operator-norm form of `eq:portbound` (second inequality, right projection)**:
`‖((V ⊗ I_E)†(V ⊗ I_E) − I) P_a P'_{a'}‖ ≤ max(a, a')/h`. -/
theorem norm_insertVE_gram_sub_one_mul_sectorProj_le (a a' : ℕ) :
    ‖((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1) *
        ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ)‖ ≤
      ((max a a' : ℕ) : ℝ) / Fintype.card V :=
  (portBoundTwoSidedAt a a').norm_gram_sub_one_mul_le ι V E

/-- **L2 operator-norm form of `eq:portbound` (second inequality, left projection)**:
`‖P_a P'_{a'} ((V ⊗ I_E)†(V ⊗ I_E) − I)‖ ≤ max(a, a')/h`. -/
theorem norm_sectorProj_mul_insertVE_gram_sub_one_le (a a' : ℕ) :
    ‖((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) *
        ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1)‖ ≤
      ((max a a' : ℕ) : ℝ) / Fintype.card V := by
  have hP : ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
      (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      ((LApp.holeSitesE ι V E).sectorProj_isHermitian true a' Finset.univ).eq,
      ((LApp.holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ).eq]
    exact ((LApp.holeSitesE ι V E).sectorProj_commute_nested false true a a'
      (Or.inl Finset.Subset.rfl)).symm.eq
  have hG : ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, hG.eq, hP.eq]
  exact norm_insertVE_gram_sub_one_mul_sectorProj_le ι V E a a'

/-- **Compressed L2 operator-norm form of `eq:portbound` (second inequality)**:
`‖P_a P'_{a'} ((V ⊗ I_E)†(V ⊗ I_E) − I) P_a P'_{a'}‖ ≤ max(a, a')/h`. -/
theorem norm_sectorProj_mul_insertVE_gram_sub_one_mul_sectorProj_le (a a' : ℕ) :
    ‖((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ) *
        ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E - 1) *
        ((LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
          (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ)‖ ≤
      ((max a a' : ℕ) : ℝ) / Fintype.card V := by
  have hle : ∀ (t : Bool) (b : ℕ),
      ‖(LApp.holeSitesE ι V E).sectorProj t b Finset.univ‖ ≤ 1 := fun t b => by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self
      ((LApp.holeSitesE ι V E).sectorProj t b Finset.univ)
    rw [((LApp.holeSitesE ι V E).sectorProj_isHermitian t b Finset.univ).eq,
      (LApp.holeSitesE ι V E).sectorProj_mul_self] at hsq
    nlinarith [norm_nonneg ((LApp.holeSitesE ι V E).sectorProj t b Finset.univ)]
  have hP : ‖(LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
      (LApp.holeSitesE ι V E).sectorProj true a' Finset.univ‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans
      (by simpa only [one_mul] using mul_le_mul (hle false a) (hle true a') (norm_nonneg _) zero_le_one)
  rw [Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_mul hP (norm_insertVE_gram_sub_one_mul_sectorProj_le ι V E a a')
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end OpNorm

end Forms

end

end PBT
end Indefinite
