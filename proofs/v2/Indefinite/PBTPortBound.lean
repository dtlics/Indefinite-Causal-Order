import Indefinite.PBTOneHole
import Indefinite.PBTFirstRow

/-!
# PBT track: the one-sided port-based-teleportation bound `PortBound` (module `PBTPortBound`)

* **Plan.** Tier C outline, Part 5.11, row `PBTPortBound` ("`contentBound : ContentBound`;
  `portBound : PortBound := portBound_of_contentBound contentBound`"), Part 3.5 (row `PortBound`,
  `PortBoundTwoSided`), Part 5.12 (`TCFinal`), and Part 6, external result X1 (one-sided
  port-based-teleportation spectrum `V†V ⪯ (1 + a/h) I`, `PortBound`, used by Lemma 9, hence
  Theorem 2 regime 1 and Theorem 6 `[S4]`), along the Okounkov–Vershik route; P25 (sectors are
  defined as `ker N_{a+1}`, without Schur–Weyl duality).  It replaces `LAppPortBoundProof` of the
  `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1, `[L6]`, and §5.1:
  "`LAppPortBoundProof` (`ContentBound`, hence `PortBound`)").  No Part 4 resolution concerns this
  module.  Imports only `PBTOneHole` and `PBTFirstRow`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), first inequality of `eq:portbound` (Christandl et al., CMP 2021,
  Lemmas 3.6–3.7): for a center of dimension `h` and `V = (V_i)_i` inserting a normalized Bell pair
  on the center and the missing partner `i`, on sectors where the remaining sites have Young
  diagrams of first row at most `a`, `‖V‖² ≤ 1 + a/h` (and by deletion, the same bound holds for
  `V†` on the corresponding full-list sectors).  The argument: `h(V†V − I) = T` is right
  multiplication by the last Jucys–Murphy element `X_k` on the one-hole space, viewed as the module
  induced from the `k` remaining sites (`PBTOneHole`); the remaining-site sector `ker N_{a+1}`
  contains only Young diagrams with first row `α₁ ≤ a` (`PBTFirstRow`), whose addable boxes have
  contents at most `α₁ ≤ a` (`PBTInduced`), giving `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²` (`ContentBound`) and
  hence `‖V ψ‖² ≤ (1 + a/h) ‖ψ‖²` (`PortBound`, via `LAppPortBound`).

## Main results

* **One-hole sectors on `Fin k`** (combining `PBTOneHole` and `PBTFirstRow`, without `[Nonempty V]`):
  * `holeSector_row_le_holeShapeSector`: the one-hole sector `LApp.holeSector (Fin (k + 1)) V false a`
    lies in `holeShapeSector (holeRep …) (holeProj …) (fun α => α.rowLen 0 ≤ a)`.
  * `re_inner_holeT_fin_le`: `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²` on `LApp.holeSector (Fin k) V false a` for
    every `k : ℕ` (including `k = 0`).
* **The plan theorems (X1)**:
  * **`contentBoundAt`** (`LApp.ContentBoundAt a`) and **`contentBound`** (`LApp.ContentBound`):
    `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²` on `LApp.holeSector ι V false a` for all finite sites `ι`, nonempty
    finite letters `V`, and `a : ℕ`.
  * **`portBoundAt`** (`LApp.PortBoundAt a`) and **`portBound`** (`LApp.PortBound`):
    `LApp.portBound_of_contentBound contentBound`, discharging the interface `Prop` `LApp.PortBound`
    of `LAppPortBound` (Tier C outline, Part 3.5).
* **Unconditional forms of `eq:portbound` (first inequality)** for all `ι V E : Type`:
  * `re_inner_holeT_le_of_mem_holeSector`: `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²`;
  * `norm_insertV_sq_le` and `norm_insertVE_sq_le`: `‖V ψ‖² ≤ (1 + a/h) ‖ψ‖²` (without and with a
    spectator `E`);
  * `norm_insertVE_conjTranspose_sq_le`: `‖(V ⊗ I_E)† ψ‖² ≤ (1 + a/h) ‖ψ‖²` on full-list sectors;
  * `sectorProj_mul_insertVE_gram_mul_sectorProj_le`: `P_a (V ⊗ I_E)† (V ⊗ I_E) P_a ⪯ (1 + a/h) P_a`;
  * `norm_insertVE_mul_sectorProj_le`: `‖(V ⊗ I_E) P_a‖ ≤ √(1 + a/h)`;
  * `norm_insertVE_conjTranspose_mul_sectorProj_le`: `‖(V ⊗ I_E)† Q_a‖ ≤ √(1 + a/h)`.

## Names (plan → Lean)

| plan | here |
|---|---|
| `contentBound : ContentBound` | `contentBound : LApp.ContentBound` |
| `portBound : PortBound` | `portBound : LApp.PortBound` |
| `ContentBound` at fixed `a` | `contentBoundAt a : LApp.ContentBoundAt a` |
| `PortBound` at fixed `a` | `portBoundAt a : LApp.PortBoundAt a` |

## Conventions

* As in `LAppPortBound` and `PBTOneHole`: `t = false` selects the first-row sectors
  (`ker N_{a+1}`, symmetrizers); matrices act on `EuclideanSpace ℂ _` via `Matrix.toEuclideanLin`;
  Loewner inequalities use `open scoped MatrixOrder`, and operator norms use
  `open scoped Matrix.Norms.L2Operator` (scoped to the operator-norm section so vector norms stay
  unambiguous).
* Edge cases: no positivity hypothesis on `k`, `a`, `|ι|` or `|E|` is needed.  When `k = 0` or `ι`
  is empty, the one-hole space is `0`; when `k = 1`, `holeT = 0`; when `a = 0` and `k ≥ 2`, the
  sector is `0`.  Only the forms involving `insertV`/`insertVE` (and `LApp.ContentBoundAt`) require
  `[Nonempty V]` so that `h = Fintype.card V > 0`.

## Consumers

* `PBTTwoSided` (imports `PBTPortBound`, which re-exports `PBTOneHole` and `PBTFirstRow`): combines
  `holeSector_row_le_holeShapeSector` / `tensor_sector_le_iSup_shapeSpace_rowLen` with the column
  bound `tensor_sector_le_iSup_shapeSpace_colLen` (`PBTFirstRow`) and
  `contentBoundTwoSidedAt_of_tensor_sector` (`PBTOneHole`) to prove `LApp.PortBoundTwoSided` (X2).
* `TCFinal`: passes `PBT.portBound` to `LAppLemma9.lemma9TwoList_of_portBound` and
  `LAppFixedBound.fixedError_of_portBound` (together with `PBT.portBoundTwoSided` from
  `PBTTwoSided`) to discharge `LApp.PortBound` unconditionally.
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

noncomputable section

/-! ### One-hole row sectors on `Fin k` -/

section OneHole

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **One-hole row sector containment**: on `Fin (k + 1)` partner sites, the one-hole sector
`LApp.holeSector (Fin (k + 1)) V false a` (`⊕_i ker N_{a+1}` on the remaining sites) lies in the
induced-module sector of Young diagrams with first row at most `a` (`PBTOneHole`, `PBTFirstRow`). -/
theorem holeSector_row_le_holeShapeSector {k : ℕ} (a : ℕ) :
    LApp.holeSector (Fin (k + 1)) V false a ≤
      holeShapeSector (holeRep (Fin (k + 1)) V) (holeProj (Fin (k + 1)) V)
        (fun α => α.rowLen 0 ≤ a) :=
  holeSector_le_holeShapeSector (tensor_sector_le_iSup_shapeSpace_rowLen a)

/-- **One-sided content bound on `Fin k`** (unconditional, including `k = 0` and empty `V`): on the
one-hole sector of first row at most `a`, `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²`. -/
theorem re_inner_holeT_fin_le {k a : ℕ} {ψ : EuclideanSpace ℂ (LApp.HoleIdx (Fin k) V)}
    (hψ : ψ ∈ LApp.holeSector (Fin k) V false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT (Fin k) V) ψ)).re ≤ (a : ℝ) * ‖ψ‖ ^ 2 := by
  cases k with
  | zero =>
    have h0 : ψ = 0 := PiLp.ext fun c => (Nat.not_lt_zero _ c.1.2).elim
    subst h0
    simp
  | succ k =>
    exact re_inner_holeT_le (tensor_sector_le_iSup_shapeSpace_rowLen a) hψ

end OneHole

/-! ### `ContentBound` and `PortBound` (external result X1) -/

/-- **Content bound at `a`**: on the one-hole sector of first row at most `a` for any finite site
set `ι` and nonempty finite letter set `V`, `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²`. -/
theorem contentBoundAt (a : ℕ) : LApp.ContentBoundAt a :=
  contentBoundAt_of_tensor_sector fun _ _ _ _ => tensor_sector_le_iSup_shapeSpace_rowLen a

/-- **`contentBound : LApp.ContentBound`** (plan name, Tier C outline Part 5.11): the one-sided
content bound for every `a : ℕ`. -/
theorem contentBound : LApp.ContentBound :=
  contentBoundAt

/-- **Port bound at `a`**: the first inequality of `eq:portbound` at first-row bound `a`,
`‖(V ⊗ I_E) ψ‖² ≤ (1 + a/h) ‖ψ‖²` on `LApp.holeSectorE ι V E false a`. -/
theorem portBoundAt (a : ℕ) : LApp.PortBoundAt a :=
  LApp.portBoundAt_of_contentBoundAt (contentBoundAt a)

/-- **`portBound : LApp.PortBound`** (plan name, Tier C outline Part 5.11 and Part 3.5, external
result X1): the first inequality of `eq:portbound` for every `a : ℕ`, proved from `contentBound`
via `LApp.portBound_of_contentBound`. -/
theorem portBound : LApp.PortBound :=
  LApp.portBound_of_contentBound contentBound

/-! ### Unconditional forms of the one-sided port bound `eq:portbound` -/

section Forms

variable (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]

/-- Vector form of `contentBound` for arbitrary finite sites `ι` and nonempty letters `V`. -/
theorem re_inner_holeT_le_of_mem_holeSector {a : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)} (hψ : ψ ∈ LApp.holeSector ι V false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re ≤ (a : ℝ) * ‖ψ‖ ^ 2 :=
  contentBoundAt a ι V ψ hψ

/-- **Spectator-free vector form of `eq:portbound` (first inequality)**: on the one-hole sector of
first row at most `a`, `‖V ψ‖² ≤ (1 + a/h) ‖ψ‖²` with `h = Fintype.card V`. -/
theorem norm_insertV_sq_le {a : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)} (hψ : ψ ∈ LApp.holeSector ι V false a) :
    ‖Matrix.toEuclideanLin (LApp.insertV ι V) ψ‖ ^ 2 ≤
      (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 := by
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
  have hT := contentBoundAt a ι V ψ hψ
  have hinv : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hT hinv
  linarith [show (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 =
      ‖ψ‖ ^ 2 + (Fintype.card V : ℝ)⁻¹ * ((a : ℝ) * ‖ψ‖ ^ 2) by rw [div_eq_mul_inv]; ring]

variable [Fintype E] [DecidableEq E]

/-- **Vector form of `eq:portbound` with spectator `E`**: on `LApp.holeSectorE ι V E false a`,
`‖(V ⊗ I_E) ψ‖² ≤ (1 + a/h) ‖ψ‖²`. -/
theorem norm_insertVE_sq_le {a : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V × E)} (hψ : ψ ∈ LApp.holeSectorE ι V E false a) :
    ‖Matrix.toEuclideanLin (LApp.insertVE ι V E) ψ‖ ^ 2 ≤
      (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 :=
  portBoundAt a ι V E ψ hψ

/-- **Adjoint vector form on full-list sectors**: on `LApp.fullSectorE ι V E false a`,
`‖(V ⊗ I_E)† ψ‖² ≤ (1 + a/h) ‖ψ‖²` (deletion cannot increase the first row). -/
theorem norm_insertVE_conjTranspose_sq_le {a : ℕ}
    {ψ : EuclideanSpace ℂ (LApp.FullIdx ι V × E)} (hψ : ψ ∈ LApp.fullSectorE ι V E false a) :
    ‖Matrix.toEuclideanLin (LApp.insertVE ι V E)ᴴ ψ‖ ^ 2 ≤
      (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 :=
  (portBoundAt a).norm_conjTranspose_sq_le ι V E ψ hψ

/-- **Compressed Loewner form of `eq:portbound` (first inequality)**:
`P_a (V ⊗ I_E)† (V ⊗ I_E) P_a ⪯ (1 + a/h) P_a`. -/
theorem sectorProj_mul_insertVE_gram_mul_sectorProj_le (a : ℕ) :
    (LApp.holeSitesE ι V E).sectorProj false a Finset.univ *
        ((LApp.insertVE ι V E)ᴴ * LApp.insertVE ι V E) *
        (LApp.holeSitesE ι V E).sectorProj false a Finset.univ ≤
      ((1 + (a : ℝ) / Fintype.card V : ℝ) : ℂ) •
        (LApp.holeSitesE ι V E).sectorProj false a Finset.univ :=
  (portBoundAt a).sectorProj_mul_gram_mul_sectorProj_le ι V E

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- **L2 operator-norm form on one-hole sectors**: `‖(V ⊗ I_E) P_a‖ ≤ √(1 + a/h)`. -/
theorem norm_insertVE_mul_sectorProj_le (a : ℕ) :
    ‖LApp.insertVE ι V E * (LApp.holeSitesE ι V E).sectorProj false a Finset.univ‖ ≤
      Real.sqrt (1 + (a : ℝ) / Fintype.card V) :=
  (portBoundAt a).norm_mul_sectorProj_le ι V E

/-- **L2 operator-norm form on full-list sectors**: `‖(V ⊗ I_E)† Q_a‖ ≤ √(1 + a/h)`. -/
theorem norm_insertVE_conjTranspose_mul_sectorProj_le (a : ℕ) :
    ‖(LApp.insertVE ι V E)ᴴ * (LApp.fullSitesE ι V E).sectorProj false a Finset.univ‖ ≤
      Real.sqrt (1 + (a : ℝ) / Fintype.card V) :=
  (portBoundAt a).norm_conjTranspose_mul_sectorProj_le ι V E

end OpNorm

end Forms

end

end PBT
end Indefinite
