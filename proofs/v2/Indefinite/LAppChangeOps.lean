import Indefinite.LAppChangeOpsA
import Indefinite.LAppExceptional

/-!
# Low-range change operators: sector projections, word norm bounds and exceptional tails
(`LAppChangeOps`)

Tier C module `LAppChangeOps` (row `LAppChangeOps` of Tier C outline Part 5.7, Lemma 9
chain).  The first, self-contained part `LAppChangeOpsA` (`norm_rearranged_le`, `coloring_average`,
`stepSumOn`, `coloredStepSum`, `coloredWordOp`, crude `norm_wordOpDistinct_le`, one-hole space
`EnvHoleIdx`, Bell insertions `envInsert`/`envInsertC`/`envInsertP`, `sum_changeOp_eq`,
`coloredStepSum_rev_fwd_eq`, fresh site families `envFreshSites`/`auxFreshSites`/`holeFreshSites`,
`[L6b]` sector mapping and `PortBound`/`PortBoundTwoSided` norm transfers) is imported and
re-exported; consumers (`LAppLongTerms`, `LAppFixedMiddle`) import this file only.

**Paper.**  Appendix C (`sections/locations.tex`), subsections `app:port` (`eq:rows`,
`eq:portbound`) and `app:sequences` (lines 193–272), and Appendix F (`sections/unequal.tex`,
`[S4]`):
* Combining the four fresh lists (`C`/`P` at box `A`/`B`) yields a commuting family of sector
  projections `rowSectorProj` (rows only, first setting) and `twoSidedSectorProj` (rows and
  columns, fixed-error second setting).
* Each change step increases the relevant first row (and column) by at most `1` (`[L6b]`) and has
  L2 operator norm at most `√((1 + c/n)(1 + p/n))` (`[L10]`(2), `norm_sum_changeOp_le`).
* Averaging over colorings (`coloring_average`) gives the full-word typical-sector norm bound on
  `wordOpDistinct * auxRowSectorProj` (`[L10]`(6), for `LAppLongTerms`).
* In the fixed-error setting (`[X2]`, `locations.tex` lines 257–271), grouping each adjacent
  `(rev, fwd)` pair on the same box (`validWord_rev_fwd_same_box`) via `coloredStepSum_rev_fwd_eq`
  yields `l - 1` factors of `(max a a' + 2l) / n` in `wordOpDistinct * auxTwoSidedSectorProj`
  (for `LAppFixedMiddle`).
* Restricting `basePsiMask *ᵥ ψ` to the typical sector splits `closedTermIntegrand` and
  `openTermIntegrand` into a typical term (using `norm_rearranged_le` and `auxBlock`) plus an
  atypical tail bounded directly via `LAppExceptional` (`rowC_tail`, `weighted_row_tail`,
  `exceptional_mass_le`).

**Plan.**  Tier C outline Part 5.7 (row `LAppChangeOps`: imports `LAppSequences`,
`LAppPortBound`, `LAppExceptional`; consumers `LAppLongTerms`, `LAppFixedMiddle`), Part 3.2
(split rule), Part 5.9 (`LAppFixedMiddle`); lower-bound appendix outline §1.B `[L8]`, `[L10]`, §1.C
`[X2]`, §2.B `[L10]`, §2.C `[X2]`, §5.3 entry `LAppChangeOps` (`sum_changeOp_eq`,
`norm_sum_changeOp_le`, `coloring_average`, `norm_rearranged_le`).

## Contents

* **Four-list sector projections:** `FreshBounds` (`uniform`, `bump`, `addConst`, `cOf`, `pOf`,
  `le`), `regime1Bounds`, `boxStepBound`, `twistSectorProj`, `rowSectorProj`,
  `twoSidedSectorProj`, `auxRowSectorProj`, `auxTwoSidedSectorProj`, with Hermiticity,
  idempotence, monotonicity (`twistSectorProj_mul_of_le`) and commutation with `baseEnvMask`.
* **Step & pair sector propagation and norm bounds:**
  * `coloredStepSum_mul_auxRowSectorProj_eq`, `coloredStepSum_mul_auxTwoSidedSectorProj_eq`,
    `coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_eq`;
  * `norm_coloredStepSum_mul_auxRowSectorProj_le`,
    `norm_coloredStepSum_mul_auxTwoSidedSectorProj_le`, **`norm_sum_changeOp_le`**,
    `norm_sum_changeOp_regime1_le`;
  * `norm_coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_le` (`[X2]`).
* **Full-word `wordOpDistinct` norm bounds & integrand splitting:**
  * `norm_wordOpDistinct_mul_auxRowSectorProj_le` (for `LAppLongTerms`);
  * `norm_wordOpDistinct_mul_auxTwoSidedSectorProj_le` (for `LAppFixedMiddle`);
  * `norm_closedTermIntegrand_le`, `norm_openTermIntegrand_le`.
* **Box freshness and exceptional-mass bridges (`LAppExceptional`):**
  * `boxA1_tagCOut_isFresh`, `boxA1_tagPOut_isFresh`, `boxB1_tagCOut_isFresh`,
    `boxB1_tagPOut_isFresh`;
  * `weighted_row_tail` (general `|sites| * z ≤ M` extension of `rowP_tail`, covering box `B`
    with activation probability `r`);
  * `slotFamily_fresh_sectorProj_eq`, `normSq_one_sub_liftEnv_mulVec_ψ_le`;
  * `normSq_exceptional_regime1_le` (4-list row tail `≤ 4 * (1/2)^(Cr * 2^k + 1)`),
    `normSq_exceptional_twoSided_le` (8-list two-sided tail for `LAppFixedMiddle`).

## Proof routes

* `twistSectorProj_isHermitian/mul_self`, `twoSidedSectorProj_isHermitian/mul_self`: the four
  (resp. eight) `sectorProj` factors pairwise commute (`envFreshSites_sectorProj_commute_other_tag`,
  `envFreshSites_sectorProj_commute_disjoint`, `SiteFamily.sectorProj_commute_nested`) and each is
  Hermitian idempotent (`sectorProj_isHermitian`, `sectorProj_mul_self`).
* `twistSectorProj_commute_baseEnvMask`: for `ValidBaseCfg`, `(baseCfg s).toLabOp κ` is `1`,
  `LC.activeProj` or `LC.idleProj`, each diagonal and invariant under modifying `tagCOut`/`tagPOut`;
  hence `baseEnvMask` commutes with every `symProjAt`, `Nsym` and `sectorProj` of `envFreshSites`.
* `coloredStepSum_mul_auxRowSectorProj_eq`, `norm_coloredStepSum_mul_auxRowSectorProj_le`:
  rewrite via `coloredStepSum_eq_fwd/rev`; push the four commuting `sectorProj` factors through
  `auxSwap`, `envInsert`, `holeSwap`, `holeColorProj` using `LAppChangeOpsA` commutation and
  `sectorProj_mul_eq_of_mapsTo`; apply `norm_envInsert_mul_sectorProj_le` and
  `norm_envInsert_conjTranspose_mul_sectorProj_le`.
* `coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_eq`,
  `norm_coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_le`: rewrite via
  `coloredStepSum_rev_fwd_eq`; push the eight `sectorProj` factors through using `LAppChangeOpsA`
  and apply `norm_envInsert_mul_sectorProj_le`, `norm_envInsert_conjTranspose_mul_sectorProj_le`,
  `norm_envInsert_gram_sub_one_mul_le` and `norm_holeAuxOp_le`.
* `norm_wordOpDistinct_mul_auxRowSectorProj_le`: prove the colored-word bound by induction on `w`
  from the right (`List.reverseRecOn`, `coloredWordOp_concat`), using
  `coloredStepSum_mul_auxRowSectorProj_eq`, `auxFilter_commute_sectorProj`, `norm_auxFilter_le`
  and `boxStepBound_mono`; then average over `col` with `coloring_average` and `norm_sum_le`.
* `norm_wordOpDistinct_mul_auxTwoSidedSectorProj_le`: for `w` of even length `2 * l ≥ 2`, prove
  the colored-word bound by regrouping `w` as `T_0 * F_0`, the `l - 1` adjacent `(rev, fwd)` pairs
  `T_{2j} * F_{2j} * T_{2j-1} * F_{2j-1}` (each same-box by `validWord_rev_fwd_same_box`), and
  `T_{2l-1} * F_{2l-1}`; propagate `auxTwoSidedSectorProj` via
  `coloredStepSum_mul_auxTwoSidedSectorProj_eq` and
  `coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_eq`; then apply `coloring_average`.
* `norm_closedTermIntegrand_le`, `norm_openTermIntegrand_le`: split `v₂ = liftEnv G *ᵥ v₂ +
  (1 - liftEnv G) *ᵥ v₂`; absorb `liftEnv G` into `W * (1 ⊗ₖ G)` using `liftFREnv_one_kron`,
  `liftFREnv_mul`, `rearrange_mul_one_kron`, `auxBlock_mul_one_kron`; bound by
  `norm_rearranged_le`, `norm_liftFREnv_le`, `norm_liftEnv_le`, `norm_auxBlock_le`,
  `norm_auxFilter_rowFiltersOf_le` and Cauchy–Schwarz (`|star x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ ‖x‖ ‖y‖`).
* `boxA1/B1_tagCOut/POut_isFresh`: `box1_tagCOut_effect`/`box1_tagPOut_effect` (`LAppTestsLowA`),
  `TC.EnvBox.krausOf_iso` and `S.pathProj_le_one`.
* `weighted_row_tail`: identical numerics to `LAppExceptional.rowP_tail` using
  `LAppExceptional.exceptional_mass_le` at `a = Cr * M / n + 1`.
* `normSq_one_sub_liftEnv_mulVec_ψ_le`: commute `1 - liftEnv G` past `basePsiMask` (a contraction),
  bound `restrictPath0Control` by the full `LowOmegaOut` norm, commute `1 - LC.lift (1 ⊗ₖ G)` past
  the unitary `outRefOp (corrLow)` and use `(1 - 1 ⊗ₖ G)² = 1 - 1 ⊗ₖ G`.
* `normSq_exceptional_regime1_le`, `normSq_exceptional_twoSided_le`: apply
  `normSq_one_sub_liftEnv_mulVec_ψ_le`, iterate `finalExp_one_sub_mul_le` over the 4 (resp. 8)
  commuting projections, rewrite each via `slotFamily_fresh_sectorProj_eq`, and apply `rowC_tail` /
  `weighted_row_tail` (resp. `exceptional_mass_le`) with `LC.basisInput_norm`.

Private helpers go in the namespace `Indefinite.LApp.LAppChangeOpsAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Four-list sector bounds and combined environment projections -/

section SectorMasks

/-- Sector thresholds for the four fresh lists (`C`/`P` at box `A`/`B`). -/
structure FreshBounds where
  /-- Threshold for the `C`-fresh list at box `A`. -/
  cA : ℕ
  /-- Threshold for the `P`-fresh list at box `A`. -/
  pA : ℕ
  /-- Threshold for the `C`-fresh list at box `B`. -/
  cB : ℕ
  /-- Threshold for the `P`-fresh list at box `B`. -/
  pB : ℕ
  deriving DecidableEq

namespace FreshBounds

/-- Equal threshold `a` on all four fresh lists (used in the fixed-error track). -/
def uniform (a : ℕ) : FreshBounds := ⟨a, a, a, a⟩

/-- Sector-bound update after applying a single change `c` (`[L6b]`): a forward change bumps the
`P`-list of `c.box` by `1`, and a reverse change bumps the `C`-list of `c.box` by `1`. -/
def bump (B : FreshBounds) : Change → FreshBounds
  | .fwdA => { B with pA := B.pA + 1 }
  | .revA => { B with cA := B.cA + 1 }
  | .fwdB => { B with pB := B.pB + 1 }
  | .revB => { B with cB := B.cB + 1 }

/-- Uniformly add `m` to all four thresholds. -/
def addConst (B : FreshBounds) (m : ℕ) : FreshBounds :=
  ⟨B.cA + m, B.pA + m, B.cB + m, B.pB + m⟩

/-- The `C`-list threshold for box `b` (`false` = `A`, `true` = `B`). -/
def cOf (B : FreshBounds) (b : Bool) : ℕ := if b then B.cB else B.cA

/-- The `P`-list threshold for box `b` (`false` = `A`, `true` = `B`). -/
def pOf (B : FreshBounds) (b : Bool) : ℕ := if b then B.pB else B.pA

/-- Componentwise partial order on `FreshBounds`. -/
def le (B₁ B₂ : FreshBounds) : Prop :=
  B₁.cA ≤ B₂.cA ∧ B₁.pA ≤ B₂.pA ∧ B₁.cB ≤ B₂.cB ∧ B₁.pB ≤ B₂.pB

theorem le_refl (B : FreshBounds) : B.le B := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {B₁ B₂ B₃ : FreshBounds} (h12 : B₁.le B₂) (h23 : B₂.le B₃) : B₁.le B₃ :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

theorem le_bump (B : FreshBounds) (c : Change) : B.le (B.bump c) := by
  cases c <;> simp [bump, le]

theorem bump_le_addConst_one (B : FreshBounds) (c : Change) : (B.bump c).le (B.addConst 1) := by
  cases c <;> simp [bump, addConst, le]

theorem addConst_le_addConst (B : FreshBounds) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (B.addConst m₁).le (B.addConst m₂) :=
  ⟨Nat.add_le_add_left h _, Nat.add_le_add_left h _, Nat.add_le_add_left h _,
    Nat.add_le_add_left h _⟩

theorem addConst_add (B : FreshBounds) (m₁ m₂ : ℕ) :
    (B.addConst m₁).addConst m₂ = B.addConst (m₁ + m₂) := by
  simp [addConst, Nat.add_assoc]

theorem uniform_addConst (a m : ℕ) : (uniform a).addConst m = uniform (a + m) := rfl

theorem cOf_le {B₁ B₂ : FreshBounds} (h : B₁.le B₂) (b : Bool) : B₁.cOf b ≤ B₂.cOf b := by
  cases b
  · exact h.1
  · exact h.2.2.1

theorem pOf_le {B₁ B₂ : FreshBounds} (h : B₁.le B₂) (b : Bool) : B₁.pOf b ≤ B₂.pOf b := by
  cases b
  · exact h.2.1
  · exact h.2.2.2

end FreshBounds

/-- Regime-1 typical-sector thresholds (`[L8]`, `LAppExceptional`): `C` lists bounded by `Cr * n`,
`P` lists bounded by `Cr * mA / n` and `Cr * mB / n` (`n = 2^k`). -/
def regime1Bounds (k mA mB : ℕ) : FreshBounds :=
  ⟨Cr * 2 ^ k, Cr * mA / 2 ^ k, Cr * 2 ^ k, Cr * mB / 2 ^ k⟩

/-- Single-step port-bound norm factor `√((1 + c_b / n)(1 + p_b / n))` for box `b` at thresholds
`B` (`n = 2^k`). -/
def boxStepBound (k : ℕ) (B : FreshBounds) (b : Bool) : ℝ :=
  Real.sqrt ((1 + (B.cOf b : ℝ) / (2 : ℝ) ^ k) * (1 + (B.pOf b : ℝ) / (2 : ℝ) ^ k))

theorem boxStepBound_nonneg (k : ℕ) (B : FreshBounds) (b : Bool) : 0 ≤ boxStepBound k B b :=
  Real.sqrt_nonneg _

theorem boxStepBound_mono (k : ℕ) {B₁ B₂ : FreshBounds} (h : B₁.le B₂) (b : Bool) :
    boxStepBound k B₁ b ≤ boxStepBound k B₂ b := by
  unfold boxStepBound
  have hc : (B₁.cOf b : ℝ) ≤ (B₂.cOf b : ℝ) := Nat.cast_le.mpr (B₁.cOf_le h b)
  have hp : (B₁.pOf b : ℝ) ≤ (B₂.pOf b : ℝ) := Nat.cast_le.mpr (B₁.pOf_le h b)
  gcongr

theorem boxStepBound_uniform (k a : ℕ) (b : Bool) :
    boxStepBound k (FreshBounds.uniform a) b = 1 + (a : ℝ) / (2 : ℝ) ^ k := by
  unfold boxStepBound FreshBounds.uniform FreshBounds.cOf FreshBounds.pOf
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    exact Real.sqrt_mul_self (by positivity)

/-- Convenient numeric upper bound on `boxStepBound` at `(regime1Bounds k mA mB).addConst j`
(used by `LAppLongTerms`). -/
theorem boxStepBound_regime1Bounds_addConst_le (k mA mB j : ℕ) (b : Bool) :
    boxStepBound k ((regime1Bounds k mA mB).addConst j) b ≤
      Real.sqrt ((1 + (Cr : ℝ) + (j : ℝ) / (2 : ℝ) ^ k) *
        (1 + (Cr : ℝ) * ((if b then mB else mA : ℕ) : ℝ) / ((2 : ℝ) ^ k) ^ 2 +
          (j : ℝ) / (2 : ℝ) ^ k)) := by
  unfold boxStepBound regime1Bounds FreshBounds.addConst FreshBounds.cOf FreshBounds.pOf
  have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcast_div : ∀ a : ℕ, ((a / 2 ^ k : ℕ) : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ k := fun a => by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := a) (n := 2 ^ k))
  have hc : (1 + ((Cr * 2 ^ k + j : ℕ) : ℝ) / (2 : ℝ) ^ k) =
      1 + (Cr : ℝ) + (j : ℝ) / (2 : ℝ) ^ k := by
    push_cast; field_simp; ring
  have hp : ∀ m : ℕ, 1 + ((Cr * m / 2 ^ k + j : ℕ) : ℝ) / (2 : ℝ) ^ k ≤
      1 + (Cr : ℝ) * (m : ℝ) / ((2 : ℝ) ^ k) ^ 2 + (j : ℝ) / (2 : ℝ) ^ k := fun m => by
    have hdiv := hcast_div (Cr * m)
    push_cast at hdiv ⊢
    have h1 : (Cr * m / 2 ^ k : ℕ) / (2 : ℝ) ^ k ≤ (Cr : ℝ) * (m : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
      have := div_le_div_of_nonneg_right hdiv hn.le
      calc ((Cr * m / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k
          ≤ ((Cr : ℝ) * (m : ℝ) / (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by simpa using this
        _ = (Cr : ℝ) * (m : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by rw [div_div, sq]
    rw [add_div]
    linarith
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hp mA) (by positivity))
  · simp only [↓reduceIte, hc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hp mB) (by positivity))

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem disjoint_openSlots (baseCfg : Fin P.L → SlotInsert k) :
    Disjoint (openSlots P baseCfg false) (openSlots P baseCfg true) := by
  rw [Finset.disjoint_left]
  intro s hsA hsB
  simp only [openSlots, Finset.mem_filter, mem_slotSet] at hsA hsB
  rw [hsA.1] at hsB
  exact Bool.false_ne_true hsB.1

variable (k κ) in
/-- Combined pure-`LowEnv` sector projection for a single twist `t` (`false` = rows, `true` =
columns) across all four fresh lists (`C`/`P` on `SA` and `C`/`P` on `SB`). -/
def twistSectorProj (SA SB : Finset (Fin P.L)) (t : Bool) (B : FreshBounds) :
    CMatrix (LowEnv P k κ) :=
  (envFreshSites P k κ true).sectorProj t B.cA SA *
    (envFreshSites P k κ false).sectorProj t B.pA SA *
    (envFreshSites P k κ true).sectorProj t B.cB SB *
    (envFreshSites P k κ false).sectorProj t B.pB SB

variable (k κ) in
/-- Combined pure-`LowEnv` row-sector projection (`t = false`, Regime 1). -/
abbrev rowSectorProj (SA SB : Finset (Fin P.L)) (B : FreshBounds) : CMatrix (LowEnv P k κ) :=
  twistSectorProj P k κ SA SB false B

variable (k κ) in
/-- Combined pure-`LowEnv` two-sided sector projection (rows `R` and columns `C`, fixed error). -/
def twoSidedSectorProj (SA SB : Finset (Fin P.L)) (R C : FreshBounds) :
    CMatrix (LowEnv P k κ) :=
  rowSectorProj P k κ SA SB R * twistSectorProj P k κ SA SB true C

variable (k κ) in
/-- Lift of `rowSectorProj` to `AuxEnv` (`1 ⊗ₖ rowSectorProj`). -/
abbrev auxRowSectorProj (SA SB : Finset (Fin P.L)) (B : FreshBounds) :
    CMatrix (AuxEnv P k κ) :=
  (1 : CMatrix (Aux k)) ⊗ₖ rowSectorProj P k κ SA SB B

variable (k κ) in
/-- Lift of `twoSidedSectorProj` to `AuxEnv` (`1 ⊗ₖ twoSidedSectorProj`). -/
abbrev auxTwoSidedSectorProj (SA SB : Finset (Fin P.L)) (R C : FreshBounds) :
    CMatrix (AuxEnv P k κ) :=
  (1 : CMatrix (Aux k)) ⊗ₖ twoSidedSectorProj P k κ SA SB R C

namespace LAppChangeOpsAux

private theorem sectorProj_mul_of_le {Ω ι V : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] [Fintype V] [DecidableEq V] (F : SiteFamily Ω ι V)
    (t : Bool) {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (T : Finset ι) :
    F.sectorProj t a₂ T * F.sectorProj t a₁ T = F.sectorProj t a₁ T := by
  have hm := sectorProj_mul_eq_of_mapsTo (F := F) (F' := F) (X := 1)
    (show Set.MapsTo (Matrix.toEuclideanLin (1 : CMatrix Ω))
        (F.sector t a₁ T) (F.sector t a₂ T) from fun ψ hψ => by
      simpa [Matrix.toLpLin_apply] using F.sector_mono t h (Finset.Subset.refl T) hψ)
  simpa [Matrix.one_mul] using hm

private theorem envFreshSites_factor_commute {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (isC₁ isC₂ t₁ t₂ : Bool) (a₁ a₂ : ℕ) (b₁ b₂ : Bool) :
    Commute ((envFreshSites P k κ isC₁).sectorProj t₁ a₁ (if b₁ then SB else SA))
      ((envFreshSites P k κ isC₂).sectorProj t₂ a₂ (if b₂ then SB else SA)) := by
  cases b₁ <;> cases b₂
  · by_cases h : isC₁ = isC₂
    · subst h; exact (envFreshSites P k κ isC₁).sectorProj_commute_nested t₁ t₂ a₁ a₂
        (Or.inl Finset.Subset.rfl)
    · cases isC₁ <;> cases isC₂
      · exact absurd rfl h
      · exact (envFreshSites_sectorProj_commute_other_tag P t₂ t₁ a₂ a₁ SA SA).symm
      · exact envFreshSites_sectorProj_commute_other_tag P t₁ t₂ a₁ a₂ SA SA
      · exact absurd rfl h
  · exact envFreshSites_sectorProj_commute_disjoint P isC₁ isC₂ t₁ t₂ a₁ a₂ hdisj
  · exact envFreshSites_sectorProj_commute_disjoint P isC₁ isC₂ t₁ t₂ a₁ a₂ hdisj.symm
  · by_cases h : isC₁ = isC₂
    · subst h; exact (envFreshSites P k κ isC₁).sectorProj_commute_nested t₁ t₂ a₁ a₂
        (Or.inl Finset.Subset.rfl)
    · cases isC₁ <;> cases isC₂
      · exact absurd rfl h
      · exact (envFreshSites_sectorProj_commute_other_tag P t₂ t₁ a₂ a₁ SB SB).symm
      · exact envFreshSites_sectorProj_commute_other_tag P t₁ t₂ a₁ a₂ SB SB
      · exact absurd rfl h

private theorem prod4_mul_self {α : Type*} [Ring α] {a b c d : α}
    (ha : a * a = a) (hb : b * b = b) (hc : c * c = c) (hd : d * d = d)
    (hab : Commute a b) (hac : Commute a c) (had : Commute a d)
    (hbc : Commute b c) (hbd : Commute b d) (hcd : Commute c d) :
    (a * b * c * d) * (a * b * c * d) = a * b * c * d := by
  have h1 : Commute (b * c * d) a := (hab.symm.mul_left hac.symm).mul_left had.symm
  have h2 : Commute (c * d) b := hbc.symm.mul_left hbd.symm
  calc a * b * c * d * (a * b * c * d)
      = a * ((b * c * d) * a) * (b * c * d) := by simp only [mul_assoc]
    _ = (a * a) * (b * ((c * d) * b) * (c * d)) := by rw [h1.eq]; simp only [mul_assoc]
    _ = a * ((b * b) * (c * (d * c) * d)) := by rw [ha, h2.eq]; simp only [mul_assoc]
    _ = a * (b * ((c * c) * (d * d))) := by rw [hb, hcd.symm.eq]; simp only [mul_assoc]
    _ = a * b * c * d := by rw [hc, hd]; simp only [mul_assoc]

private theorem prod4_conj_eq {α : Type*} [Fintype α] [DecidableEq α] {a b c d : CMatrix α}
    (ha : a.IsHermitian) (hb : b.IsHermitian) (hc : c.IsHermitian) (hd : d.IsHermitian)
    (hab : Commute a b) (hac : Commute a c) (had : Commute a d)
    (hbc : Commute b c) (hbd : Commute b d) (hcd : Commute c d) :
    (a * b * c * d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, ha.eq, hb.eq, hc.eq, hd.eq]
  calc d * (c * (b * a))
      = d * (c * (a * b)) := by rw [hab.symm.eq]
    _ = d * ((c * a) * b) := by simp only [Matrix.mul_assoc]
    _ = d * (a * (c * b)) := by rw [hac.symm.eq]; simp only [Matrix.mul_assoc]
    _ = d * (a * (b * c)) := by rw [hbc.symm.eq]
    _ = (d * a) * (b * c) := by simp only [Matrix.mul_assoc]
    _ = a * ((d * b) * c) := by rw [had.symm.eq]; simp only [Matrix.mul_assoc]
    _ = a * (b * (d * c)) := by rw [hbd.symm.eq]; simp only [Matrix.mul_assoc]
    _ = a * b * c * d := by rw [hcd.symm.eq]; simp only [Matrix.mul_assoc]

private theorem prod4_mul_prod4_absorb {α : Type*} [Ring α]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α}
    (ha : a₂ * a₁ = a₁) (hb : b₂ * b₁ = b₁) (hc : c₂ * c₁ = c₁) (hd : d₂ * d₁ = d₁)
    (h1 : Commute b₂ a₁) (h2 : Commute c₂ a₁) (h3 : Commute d₂ a₁)
    (h4 : Commute c₂ b₁) (h5 : Commute d₂ b₁) (h6 : Commute d₂ c₁) :
    (a₂ * b₂ * c₂ * d₂) * (a₁ * b₁ * c₁ * d₁) = a₁ * b₁ * c₁ * d₁ := by
  have hda : Commute (b₂ * c₂ * d₂) a₁ := (h1.mul_left h2).mul_left h3
  have hdb : Commute (c₂ * d₂) b₁ := h4.mul_left h5
  calc a₂ * b₂ * c₂ * d₂ * (a₁ * b₁ * c₁ * d₁)
      = a₂ * ((b₂ * c₂ * d₂) * a₁) * (b₁ * c₁ * d₁) := by simp only [mul_assoc]
    _ = (a₂ * a₁) * (b₂ * ((c₂ * d₂) * b₁) * (c₁ * d₁)) := by rw [hda.eq]; simp only [mul_assoc]
    _ = a₁ * ((b₂ * b₁) * (c₂ * (d₂ * c₁) * d₁)) := by rw [ha, hdb.eq]; simp only [mul_assoc]
    _ = a₁ * (b₁ * ((c₂ * c₁) * (d₂ * d₁))) := by rw [hb, h6.eq]; simp only [mul_assoc]
    _ = a₁ * b₁ * c₁ * d₁ := by rw [hc, hd]; simp only [mul_assoc]

private theorem baseEnvMask_commute_envSectorProj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    (isC t : Bool) (a : ℕ) (T : Finset (Fin P.L)) :
    Commute ((envFreshSites P k κ isC).sectorProj t a T) (baseEnvMask P κ baseCfg) := by
  have hslot_diag : ∀ (s : Fin P.L) (l' l : LC.Lab1 k κ),
      ((baseCfg s).toLabOp κ) l' l = if l' = l then ((baseCfg s).toLabOp κ) l l else 0 := by
    intro s l' l
    rcases hBase s with h | h | h
    · rw [h]; simp [SlotInsert.toLabOp, Matrix.one_apply]
    · rw [h]
      by_cases heq : l' = l
      · subst heq; simp [SlotInsert.toLabOp]
      · simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj,
          Matrix.single_apply, heq]
        intro h1 h2; exact heq (h1.symm.trans h2)
    · rw [h]
      by_cases heq : l' = l
      · subst heq; simp [SlotInsert.toLabOp]
      · simp [SlotInsert.toLabOp, LC.idleProj, Matrix.single_apply, heq]
        intro h1 h2; exact heq (h1.symm.trans h2)
  have hslot_inv : ∀ (s : Fin P.L) (l : LC.Lab1 k κ) (w : TC.Dat k),
      ((baseCfg s).toLabOp κ) ((if isC then tagCOutLens else tagPOutLens).set l w)
        ((if isC then tagCOutLens else tagPOutLens).set l w) =
      ((baseCfg s).toLabOp κ) l l := by
    intro s l w
    rcases hBase s with h | h | h
    · rw [h]; simp [SlotInsert.toLabOp]
    · rw [h]; cases isC <;> cases l <;>
        simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj, tagCOutLens, tagPOutLens]
    · rw [h]; cases isC <;> cases l <;>
        simp [SlotInsert.toLabOp, LC.idleProj, tagCOutLens, tagPOutLens]
  let f : LowEnv P k κ → ℂ := fun e =>
    ∏ s : Fin P.L, match P.pattern s, e s with
      | false, some (.inl l) => ((baseCfg s).toLabOp κ) l l
      | true, some (.inr l) => ((baseCfg s).toLabOp κ) l l
      | _, _ => 0
  have hdiag : baseEnvMask P κ baseCfg = Matrix.diagonal f := by
    ext e' e
    by_cases h : e' = e
    · subst h
      simp only [baseEnvMask, envMaskOp, Matrix.of_apply, Matrix.diagonal_apply_eq, f]
      refine Finset.prod_congr rfl fun s _ => ?_
      cases P.pattern s <;> cases e' s with
      | none => rfl
      | some v => cases v <;> rfl
    · rw [Matrix.diagonal_apply_ne _ h, baseEnvMask, envMaskOp, Matrix.of_apply]
      have hex : ∃ s : Fin P.L, e' s ≠ e s := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨s, hs⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      cases h1 : e' s <;> cases h2 : e s
      · exact absurd (h1.trans h2.symm) hs
      · cases P.pattern s <;> rfl
      · rename_i x; cases P.pattern s <;> cases x <;> rfl
      · rename_i x y
        have hxy : x ≠ y := fun hxy => hs (by rw [h1, h2, hxy])
        cases P.pattern s <;> cases x <;> cases y <;> try rfl
        · dsimp only; rw [hslot_diag]; exact if_neg (fun h => hxy (congrArg Sum.inl h))
        · dsimp only; rw [hslot_diag]; exact if_neg (fun h => hxy (congrArg Sum.inr h))
  have hf_set : ∀ (s : Fin P.L) (e : LowEnv P k κ) (w : TC.Dat k),
      f (((envFreshSites P k κ isC).lens s).set e w) = f e := by
    intro s e w
    simp only [f]
    refine Finset.prod_congr rfl fun s' _ => ?_
    by_cases h : s' = s
    · subst h
      simp only [envFreshSites, TC.Lens.pi, Function.update_self, TC.Lens.option, slotTagLens]
      cases hp : P.pattern s' <;> cases he : e s' with
      | none => rfl
      | some x =>
        cases x with
        | inl l => simp [TC.Lens.sum, TC.Lens.empty, hslot_inv]
        | inr l => simp [TC.Lens.sum, TC.Lens.empty, hslot_inv]
    · simp only [envFreshSites, TC.Lens.pi, Function.update_of_ne h]
  have hf_lensOn : ∀ (S : Finset (Fin P.L)) (e : LowEnv P k κ) (g : S → TC.Dat k),
      f (((envFreshSites P k κ isC).lensOn S).set e g) = f e := by
    intro S e g
    have hwr : ∀ (l : List S) (x : LowEnv P k κ),
        f (l.foldr (fun (i : S) y => ((envFreshSites P k κ isC).lens i.1).set y (g i)) x) = f x := by
      intro l x; induction l with
      | nil => rfl
      | cons i tl ih => simp only [List.foldr_cons, hf_set, ih]
    simp only [SiteFamily.lensOn, SiteFamily.writeOn]
    split_ifs
    · exact hwr S.attach.toList e
    · rfl
  have hN : Commute (baseEnvMask P κ baseCfg) ((envFreshSites P k κ isC).Nsym t (a + 1) T) := by
    rw [SiteFamily.Nsym_def]
    refine Commute.sum_right _ _ _ fun S _ => ?_
    change baseEnvMask P κ baseCfg * (envFreshSites P k κ isC).symProjAt t S =
      (envFreshSites P k κ isC).symProjAt t S * baseEnvMask P κ baseCfg
    ext e' e
    rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal, SiteFamily.symProjAt, TC.Lens.op_apply]
    cases hl : ((envFreshSites P k κ isC).lensOn S).link e' e with
    | none => simp
    | some pr =>
      have hs := ((TC.Lens.link_eq_some_iff ((envFreshSites P k κ isC).lensOn_lawful S)).mp hl).2
      rw [← hs, hf_lensOn S e' pr.2, mul_comm]
  exact nullProj_commute hN.symm

end LAppChangeOpsAux

theorem twistSectorProj_isHermitian {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (t : Bool) (B : FreshBounds) :
    (twistSectorProj P k κ SA SB t B).IsHermitian :=
  LAppChangeOpsAux.prod4_conj_eq
    ((envFreshSites P k κ true).sectorProj_isHermitian t B.cA SA)
    ((envFreshSites P k κ false).sectorProj_isHermitian t B.pA SA)
    ((envFreshSites P k κ true).sectorProj_isHermitian t B.cB SB)
    ((envFreshSites P k κ false).sectorProj_isHermitian t B.pB SB)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B.cA B.pA false false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true true t t B.cA B.cB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B.cA B.pB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true t t B.pA B.cB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false false t t B.pA B.pB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B.cB B.pB true true)

theorem twistSectorProj_mul_self {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (t : Bool) (B : FreshBounds) :
    twistSectorProj P k κ SA SB t B * twistSectorProj P k κ SA SB t B =
      twistSectorProj P k κ SA SB t B :=
  LAppChangeOpsAux.prod4_mul_self
    ((envFreshSites P k κ true).sectorProj_mul_self t B.cA SA)
    ((envFreshSites P k κ false).sectorProj_mul_self t B.pA SA)
    ((envFreshSites P k κ true).sectorProj_mul_self t B.cB SB)
    ((envFreshSites P k κ false).sectorProj_mul_self t B.pB SB)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B.cA B.pA false false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true true t t B.cA B.cB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B.cA B.pB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true t t B.pA B.cB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false false t t B.pA B.pB false true)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B.cB B.pB true true)

theorem twistSectorProj_commute_twist {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (t₁ t₂ : Bool) (B₁ B₂ : FreshBounds) :
    Commute (twistSectorProj P k κ SA SB t₁ B₁) (twistSectorProj P k κ SA SB t₂ B₂) := by
  unfold twistSectorProj
  have hc : ∀ (isC₁ : Bool) (a₁ : ℕ) (b₁ : Bool),
      Commute ((envFreshSites P k κ isC₁).sectorProj t₁ a₁ (if b₁ then SB else SA))
        ((envFreshSites P k κ true).sectorProj t₂ B₂.cA SA *
          (envFreshSites P k κ false).sectorProj t₂ B₂.pA SA *
          (envFreshSites P k κ true).sectorProj t₂ B₂.cB SB *
          (envFreshSites P k κ false).sectorProj t₂ B₂.pB SB) := fun isC₁ a₁ b₁ =>
    (((LAppChangeOpsAux.envFreshSites_factor_commute P hdisj isC₁ true t₁ t₂ a₁ B₂.cA b₁ false).mul_right
      (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj isC₁ false t₁ t₂ a₁ B₂.pA b₁ false)).mul_right
      (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj isC₁ true t₁ t₂ a₁ B₂.cB b₁ true)).mul_right
      (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj isC₁ false t₁ t₂ a₁ B₂.pB b₁ true)
  exact (((hc true B₁.cA false).mul_left (hc false B₁.pA false)).mul_left
    (hc true B₁.cB true)).mul_left (hc false B₁.pB true)

theorem twoSidedSectorProj_isHermitian {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (R C : FreshBounds) :
    (twoSidedSectorProj P k κ SA SB R C).IsHermitian := by
  rw [twoSidedSectorProj, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    (twistSectorProj_isHermitian P hdisj true C).eq,
    (twistSectorProj_isHermitian P hdisj false R).eq]
  exact (twistSectorProj_commute_twist P hdisj false true R C).symm

theorem twoSidedSectorProj_mul_self {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (R C : FreshBounds) :
    twoSidedSectorProj P k κ SA SB R C * twoSidedSectorProj P k κ SA SB R C =
      twoSidedSectorProj P k κ SA SB R C := by
  have hc := twistSectorProj_commute_twist (k := k) (κ := κ) P hdisj false true R C
  simp only [twoSidedSectorProj]
  calc rowSectorProj P k κ SA SB R * twistSectorProj P k κ SA SB true C *
          (rowSectorProj P k κ SA SB R * twistSectorProj P k κ SA SB true C)
      = rowSectorProj P k κ SA SB R * (twistSectorProj P k κ SA SB true C *
          rowSectorProj P k κ SA SB R) * twistSectorProj P k κ SA SB true C := by
          simp only [Matrix.mul_assoc]
    _ = (rowSectorProj P k κ SA SB R * rowSectorProj P k κ SA SB R) *
          (twistSectorProj P k κ SA SB true C * twistSectorProj P k κ SA SB true C) := by
          rw [hc.symm.eq]; simp only [Matrix.mul_assoc]
    _ = rowSectorProj P k κ SA SB R * twistSectorProj P k κ SA SB true C := by
          rw [twistSectorProj_mul_self P hdisj false R,
            twistSectorProj_mul_self P hdisj true C]

theorem twistSectorProj_mul_of_le {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (t : Bool) {B₁ B₂ : FreshBounds} (hle : B₁.le B₂) :
    twistSectorProj P k κ SA SB t B₂ * twistSectorProj P k κ SA SB t B₁ =
      twistSectorProj P k κ SA SB t B₁ :=
  LAppChangeOpsAux.prod4_mul_prod4_absorb
    (LAppChangeOpsAux.sectorProj_mul_of_le _ t hle.1 SA)
    (LAppChangeOpsAux.sectorProj_mul_of_le _ t hle.2.1 SA)
    (LAppChangeOpsAux.sectorProj_mul_of_le _ t hle.2.2.1 SB)
    (LAppChangeOpsAux.sectorProj_mul_of_le _ t hle.2.2.2 SB)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true t t B₂.pA B₁.cA false false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true true t t B₂.cB B₁.cA true false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true t t B₂.pB B₁.cA true false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t B₂.cB B₁.pA true false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false false t t B₂.pB B₁.pA true false)
    (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true t t B₂.pB B₁.cB true true)

theorem twoSidedSectorProj_mul_of_le {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    {R₁ R₂ C₁ C₂ : FreshBounds} (hR : R₁.le R₂) (hC : C₁.le C₂) :
    twoSidedSectorProj P k κ SA SB R₂ C₂ * twoSidedSectorProj P k κ SA SB R₁ C₁ =
      twoSidedSectorProj P k κ SA SB R₁ C₁ := by
  have hc := twistSectorProj_commute_twist (k := k) (κ := κ) P hdisj true false C₂ R₁
  simp only [twoSidedSectorProj]
  calc rowSectorProj P k κ SA SB R₂ * twistSectorProj P k κ SA SB true C₂ *
          (rowSectorProj P k κ SA SB R₁ * twistSectorProj P k κ SA SB true C₁)
      = rowSectorProj P k κ SA SB R₂ * (twistSectorProj P k κ SA SB true C₂ *
          rowSectorProj P k κ SA SB R₁) * twistSectorProj P k κ SA SB true C₁ := by
          simp only [Matrix.mul_assoc]
    _ = (rowSectorProj P k κ SA SB R₂ * rowSectorProj P k κ SA SB R₁) *
          (twistSectorProj P k κ SA SB true C₂ * twistSectorProj P k κ SA SB true C₁) := by
          rw [hc.eq]; simp only [Matrix.mul_assoc]
    _ = rowSectorProj P k κ SA SB R₁ * twistSectorProj P k κ SA SB true C₁ := by
          rw [twistSectorProj_mul_of_le P hdisj false hR,
            twistSectorProj_mul_of_le P hdisj true hC]

theorem twistSectorProj_commute_baseEnvMask (SA SB : Finset (Fin P.L)) (t : Bool)
    (B : FreshBounds) {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    Commute (twistSectorProj P k κ SA SB t B) (baseEnvMask P κ baseCfg) :=
  (((LAppChangeOpsAux.baseEnvMask_commute_envSectorProj P hBase true t B.cA SA).mul_left
    (LAppChangeOpsAux.baseEnvMask_commute_envSectorProj P hBase false t B.pA SA)).mul_left
    (LAppChangeOpsAux.baseEnvMask_commute_envSectorProj P hBase true t B.cB SB)).mul_left
    (LAppChangeOpsAux.baseEnvMask_commute_envSectorProj P hBase false t B.pB SB)

theorem twoSidedSectorProj_commute_baseEnvMask (SA SB : Finset (Fin P.L)) (R C : FreshBounds)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    Commute (twoSidedSectorProj P k κ SA SB R C) (baseEnvMask P κ baseCfg) :=
  (twistSectorProj_commute_baseEnvMask P SA SB false R hBase).mul_left
    (twistSectorProj_commute_baseEnvMask P SA SB true C hBase)

end SectorMasks

/-! ### Sector propagation through colored steps and reverse–forward pairs -/

section Propagation

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace LAppChangeOpsAux

private theorem auxTwistSectorProj_eq_prod {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (SA SB : Finset (Fin P.L)) (t : Bool) (B : FreshBounds) :
    (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B =
      (auxFreshSites P k κ true).sectorProj t B.cA SA *
        (auxFreshSites P k κ false).sectorProj t B.pA SA *
        (auxFreshSites P k κ true).sectorProj t B.cB SB *
        (auxFreshSites P k κ false).sectorProj t B.pB SB := by
  simp only [auxFreshSites_sectorProj_eq, twistSectorProj, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

private theorem auxFreshSites_factor_commute {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (isC₁ isC₂ t₁ t₂ : Bool) (a₁ a₂ : ℕ) (b₁ b₂ : Bool) :
    Commute ((auxFreshSites P k κ isC₁).sectorProj t₁ a₁ (if b₁ then SB else SA))
      ((auxFreshSites P k κ isC₂).sectorProj t₂ a₂ (if b₂ then SB else SA)) := by
  rw [Commute, SemiconjBy, auxFreshSites_sectorProj_eq, auxFreshSites_sectorProj_eq,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  exact congrArg (fun M => (1 : CMatrix (Aux k)) ⊗ₖ M)
    (envFreshSites_factor_commute P hdisj isC₁ isC₂ t₁ t₂ a₁ a₂ b₁ b₂).eq

private theorem envInsert_sector_push {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (b_ins isC_ins isC t : Bool) (a : ℕ) (b : Bool) :
    let S := openSlots P baseCfg b_ins
    let T := openSlots P baseCfg b
    let a' := if isC = isC_ins ∧ b = b_ins then a + 1 else a
    (auxFreshSites P k κ isC).sectorProj t a' T *
        (envInsert P k κ S isC_ins * (holeFreshSites P k κ S isC).sectorProj t a T) =
      envInsert P k κ S isC_ins * (holeFreshSites P k κ S isC).sectorProj t a T := by
  intro S T a'
  refine sectorProj_mul_eq_of_mapsTo ?_
  by_cases hb : b = b_ins
  · subst hb
    by_cases htag : isC = isC_ins
    · subst htag
      simpa [a'] using envInsert_mapsTo_same P S isC t a
    · have hne : isC = !isC_ins := by cases isC <;> cases isC_ins <;> simp_all
      subst hne
      simpa [a', htag] using envInsert_mapsTo_other_tag P S isC_ins t a S
  · have hdisj : Disjoint T S := by
      cases b <;> cases b_ins
      · exact absurd rfl hb
      · exact disjoint_openSlots P baseCfg
      · exact (disjoint_openSlots P baseCfg).symm
      · exact absurd rfl hb
    simpa [a', hb] using envInsert_mapsTo_disjoint P S isC_ins isC t a hdisj

private theorem envInsert_conj_sector_push {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (b_ins isC_ins isC t : Bool) (a : ℕ) (b : Bool) :
    let S := openSlots P baseCfg b_ins
    let T := openSlots P baseCfg b
    (holeFreshSites P k κ S isC).sectorProj t a T *
        ((envInsert P k κ S isC_ins)ᴴ * (auxFreshSites P k κ isC).sectorProj t a T) =
      (envInsert P k κ S isC_ins)ᴴ * (auxFreshSites P k κ isC).sectorProj t a T := by
  intro S T
  refine sectorProj_mul_eq_of_mapsTo ?_
  by_cases hb : b = b_ins
  · subst hb
    by_cases htag : isC = isC_ins
    · subst htag
      exact envInsert_conjTranspose_mapsTo_same P S isC t a
    · have hne : isC = !isC_ins := by cases isC <;> cases isC_ins <;> simp_all
      subst hne
      exact envInsert_conjTranspose_mapsTo_other_tag P S isC_ins t a S
  · have hdisj : Disjoint T S := by
      cases b <;> cases b_ins
      · exact absurd rfl hb
      · exact disjoint_openSlots P baseCfg
      · exact (disjoint_openSlots P baseCfg).symm
      · exact absurd rfl hb
    exact envInsert_conjTranspose_mapsTo_disjoint P S isC_ins isC t a hdisj

private theorem auxSectorProj_mul_coloredStepSum_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (c : Change)
    (isC t : Bool) (a : ℕ) (b : Bool) :
    let T := openSlots P baseCfg b
    let a' := if isC = !c.isFwd ∧ b = c.box then a + 1 else a
    (auxFreshSites P k κ isC).sectorProj t a' T *
        (coloredStepSum P k κ baseCfg col c * (auxFreshSites P k κ isC).sectorProj t a T) =
      coloredStepSum P k κ baseCfg col c * (auxFreshSites P k κ isC).sectorProj t a T := by
  intro T a'
  set S := openSlots P baseCfg c.box
  set Q := (auxFreshSites P k κ isC).sectorProj t a T
  set Q' := (auxFreshSites P k κ isC).sectorProj t a' T
  set H := (holeFreshSites P k κ S isC).sectorProj t a T
  have hW : Commute Q' (if c.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ) := by
    cases c.box
    · exact (auxSwap_commute_sectorProj P isC t a' T).symm
    · exact Commute.one_right _
  have hWQ : Commute Q (if c.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ) := by
    cases c.box
    · exact (auxSwap_commute_sectorProj P isC t a T).symm
    · exact Commute.one_right _
  cases hdir : c.isFwd
  · rw [coloredStepSum_eq_rev P baseCfg col hdir]
    set W : CMatrix (AuxEnv P k κ) := if c.box then 1 else auxSwap P k κ
    have hWQ' : Q * W = W * Q := hWQ.eq
    have h1 : H * ((envInsertP P k κ S)ᴴ * Q) = (envInsertP P k κ S)ᴴ * Q :=
      envInsert_conj_sector_push (κ := κ) P baseCfg c.box false isC t a b
    have h2 : Q' * (envInsertC P k κ S * H) = envInsertC P k κ S * H := by
      have h := envInsert_sector_push (κ := κ) P baseCfg c.box true isC t a b
      have ha' : (if isC = true ∧ b = c.box then a + 1 else a) = a' := by simp [a', hdir]
      rwa [ha'] at h
    have hU' : holeSwap P k κ S * H = H * holeSwap P k κ S :=
      (holeSwap_commute_sectorProj (k := k) (κ := κ) P S isC t a T).eq
    have hPr' : holeColorProj P k κ S col false * H = H * holeColorProj P k κ S col false :=
      (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col false isC t a T).eq
    calc Q' * (envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
            (envInsertP P k κ S)ᴴ * W * Q)
        = Q' * (envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
            ((envInsertP P k κ S)ᴴ * Q)) * W := by
          rw [Matrix.mul_assoc _ W Q, ← hWQ']; simp only [Matrix.mul_assoc]
      _ = Q' * (envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
            (H * ((envInsertP P k κ S)ᴴ * Q))) * W := by
          rw [h1]
      _ = Q' * (envInsertC P k κ S * holeColorProj P k κ S col false *
            (H * holeSwap P k κ S) * ((envInsertP P k κ S)ᴴ * Q)) * W := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (holeSwap P k κ S) H, hU']
          simp only [Matrix.mul_assoc]
      _ = (Q' * (envInsertC P k κ S * H)) * holeColorProj P k κ S col false * holeSwap P k κ S *
            ((envInsertP P k κ S)ᴴ * Q) * W := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (holeColorProj P k κ S col false) H, hPr']
          simp only [Matrix.mul_assoc]
      _ = envInsertC P k κ S * (H * holeColorProj P k κ S col false * holeSwap P k κ S *
            ((envInsertP P k κ S)ᴴ * Q)) * W := by
          rw [h2]; simp only [Matrix.mul_assoc]
      _ = envInsertC P k κ S * holeColorProj P k κ S col false * (H * holeSwap P k κ S) *
            ((envInsertP P k κ S)ᴴ * Q) * W := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc H (holeColorProj P k κ S col false), ← hPr']
          simp only [Matrix.mul_assoc]
      _ = envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
            (H * ((envInsertP P k κ S)ᴴ * Q)) * W := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc H (holeSwap P k κ S), ← hU']
          simp only [Matrix.mul_assoc]
      _ = envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
            (envInsertP P k κ S)ᴴ * W * Q := by
          rw [h1]; simp only [Matrix.mul_assoc, hWQ']
  · rw [coloredStepSum_eq_fwd P baseCfg col hdir]
    set W : CMatrix (AuxEnv P k κ) := if c.box then 1 else auxSwap P k κ
    have hW' : Q' * W = W * Q' := hW.eq
    have h1 : H * ((envInsertC P k κ S)ᴴ * Q) = (envInsertC P k κ S)ᴴ * Q :=
      envInsert_conj_sector_push (κ := κ) P baseCfg c.box true isC t a b
    have h2 : Q' * (envInsertP P k κ S * H) = envInsertP P k κ S * H := by
      have h := envInsert_sector_push (κ := κ) P baseCfg c.box false isC t a b
      have ha' : (if isC = false ∧ b = c.box then a + 1 else a) = a' := by simp [a', hdir]
      rwa [ha'] at h
    have hU' : holeSwap P k κ S * H = H * holeSwap P k κ S :=
      (holeSwap_commute_sectorProj (k := k) (κ := κ) P S isC t a T).eq
    have hPf' : holeColorProj P k κ S col true * H = H * holeColorProj P k κ S col true :=
      (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col true isC t a T).eq
    calc Q' * (W * envInsertP P k κ S * holeSwap P k κ S *
            holeColorProj P k κ S col true * (envInsertC P k κ S)ᴴ * Q)
        = W * (Q' * (envInsertP P k κ S * holeSwap P k κ S * holeColorProj P k κ S col true *
            ((envInsertC P k κ S)ᴴ * Q))) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q' W, hW']; simp only [Matrix.mul_assoc]
      _ = W * (Q' * (envInsertP P k κ S * holeSwap P k κ S * holeColorProj P k κ S col true *
            (H * ((envInsertC P k κ S)ᴴ * Q)))) := by rw [h1]
      _ = W * (Q' * (envInsertP P k κ S * holeSwap P k κ S *
            (H * holeColorProj P k κ S col true) * ((envInsertC P k κ S)ᴴ * Q))) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (holeColorProj P k κ S col true) H, hPf']
          simp only [Matrix.mul_assoc]
      _ = W * ((Q' * (envInsertP P k κ S * H)) * holeSwap P k κ S *
            holeColorProj P k κ S col true * ((envInsertC P k κ S)ᴴ * Q)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (holeSwap P k κ S) H, hU']
          simp only [Matrix.mul_assoc]
      _ = W * (envInsertP P k κ S * (H * holeSwap P k κ S *
            holeColorProj P k κ S col true * ((envInsertC P k κ S)ᴴ * Q))) := by
          rw [h2]; simp only [Matrix.mul_assoc]
      _ = W * (envInsertP P k κ S * holeSwap P k κ S *
            (H * holeColorProj P k κ S col true) * ((envInsertC P k κ S)ᴴ * Q)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc H (holeSwap P k κ S), ← hU']
          simp only [Matrix.mul_assoc]
      _ = W * (envInsertP P k κ S * holeSwap P k κ S *
            holeColorProj P k κ S col true * (H * ((envInsertC P k κ S)ᴴ * Q))) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc H (holeColorProj P k κ S col true), ← hPf']
          simp only [Matrix.mul_assoc]
      _ = W * envInsertP P k κ S * holeSwap P k κ S *
            holeColorProj P k κ S col true * (envInsertC P k κ S)ᴴ * Q := by
          rw [h1]; simp only [Matrix.mul_assoc]

private theorem auxTwistSectorProj_mul_coloredStepSum_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (c : Change)
    (t : Bool) (B : FreshBounds) :
    ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ (openSlots P baseCfg false)
        (openSlots P baseCfg true) t (B.bump c)) *
      (coloredStepSum P k κ baseCfg col c *
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ (openSlots P baseCfg false)
          (openSlots P baseCfg true) t B)) =
      coloredStepSum P k κ baseCfg col c *
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ (openSlots P baseCfg false)
          (openSlots P baseCfg true) t B) := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  set Q₁ := (auxFreshSites P k κ true).sectorProj t B.cA SA
  set Q₂ := (auxFreshSites P k κ false).sectorProj t B.pA SA
  set Q₃ := (auxFreshSites P k κ true).sectorProj t B.cB SB
  set Q₄ := (auxFreshSites P k κ false).sectorProj t B.pB SB
  set Q₁' := (auxFreshSites P k κ true).sectorProj t (B.bump c).cA SA
  set Q₂' := (auxFreshSites P k κ false).sectorProj t (B.bump c).pA SA
  set Q₃' := (auxFreshSites P k κ true).sectorProj t (B.bump c).cB SB
  set Q₄' := (auxFreshSites P k κ false).sectorProj t (B.bump c).pB SB
  have hstep : ∀ (isC b : Bool) (a : ℕ) (X : CMatrix (AuxEnv P k κ)),
      (auxFreshSites P k κ isC).sectorProj t a (openSlots P baseCfg b) * X = X →
      (auxFreshSites P k κ isC).sectorProj t (if isC = !c.isFwd ∧ b = c.box then a + 1 else a)
        (openSlots P baseCfg b) * (coloredStepSum P k κ baseCfg col c * X) =
      coloredStepSum P k κ baseCfg col c * X := fun isC b a X hX => by
    rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hstep0 := auxSectorProj_mul_coloredStepSum_eq (κ := κ) P baseCfg col c isC t a b
    rw [Matrix.mul_assoc _ (coloredStepSum P k κ baseCfg col c), hstep0, Matrix.mul_assoc]
  have habs₁ : Q₁' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄)) =
      coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄) := by
    have hq : Q₁ * (Q₁ * Q₂ * Q₃ * Q₄) = Q₁ * Q₂ * Q₃ * Q₄ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ Q₁, (auxFreshSites P k κ true).sectorProj_mul_self]
    have h := hstep true false B.cA _ hq
    have ha : (if true = !c.isFwd ∧ false = c.box then B.cA + 1 else B.cA) = (B.bump c).cA := by
      cases c <;> rfl
    rwa [ha] at h
  have habs₂ : Q₂' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄)) =
      coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄) := by
    have hq : Q₂ * (Q₁ * Q₂ * Q₃ * Q₄) = Q₁ * Q₂ * Q₃ * Q₄ := by
      have hc := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true t t B.pA B.cA false false).eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₂ Q₁, hc]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₂ Q₂, (auxFreshSites P k κ false).sectorProj_mul_self]
    have h := hstep false false B.pA _ hq
    have ha : (if false = !c.isFwd ∧ false = c.box then B.pA + 1 else B.pA) = (B.bump c).pA := by
      cases c <;> rfl
    rwa [ha] at h
  have habs₃ : Q₃' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄)) =
      coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄) := by
    have hq : Q₃ * (Q₁ * Q₂ * Q₃ * Q₄) = Q₁ * Q₂ * Q₃ * Q₄ := by
      have hc1 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj true true t t B.cB B.cA true false).eq
      have hc2 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj true false t t B.cB B.pA true false).eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      calc Q₃ * (Q₁ * Q₂ * Q₃ * Q₄)
          = Q₃ * Q₁ * Q₂ * Q₃ * Q₄ := by simp only [Matrix.mul_assoc]
        _ = Q₁ * (Q₃ * Q₂) * Q₃ * Q₄ := by
            rw [show Q₃ * Q₁ = Q₁ * Q₃ from hc1]; simp only [Matrix.mul_assoc]
        _ = Q₁ * Q₂ * (Q₃ * Q₃) * Q₄ := by
            rw [show Q₃ * Q₂ = Q₂ * Q₃ from hc2]; simp only [Matrix.mul_assoc]
        _ = Q₁ * Q₂ * Q₃ * Q₄ := by rw [(auxFreshSites P k κ true).sectorProj_mul_self]
    have h := hstep true true B.cB _ hq
    have ha : (if true = !c.isFwd ∧ true = c.box then B.cB + 1 else B.cB) = (B.bump c).cB := by
      cases c <;> rfl
    rwa [ha] at h
  have habs₄ : Q₄' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄)) =
      coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄) := by
    have hq : Q₄ * (Q₁ * Q₂ * Q₃ * Q₄) = Q₁ * Q₂ * Q₃ * Q₄ := by
      have hc1 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true t t B.pB B.cA true false).eq
      have hc2 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false false t t B.pB B.pA true false).eq
      have hc3 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true t t B.pB B.cB true true).eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hc3
      calc Q₄ * (Q₁ * Q₂ * Q₃ * Q₄)
          = Q₄ * Q₁ * Q₂ * Q₃ * Q₄ := by simp only [Matrix.mul_assoc]
        _ = Q₁ * (Q₄ * Q₂) * Q₃ * Q₄ := by
            rw [show Q₄ * Q₁ = Q₁ * Q₄ from hc1]; simp only [Matrix.mul_assoc]
        _ = Q₁ * Q₂ * (Q₄ * Q₃) * Q₄ := by
            rw [show Q₄ * Q₂ = Q₂ * Q₄ from hc2]; simp only [Matrix.mul_assoc]
        _ = Q₁ * Q₂ * Q₃ * (Q₄ * Q₄) := by
            rw [show Q₄ * Q₃ = Q₃ * Q₄ from hc3]; simp only [Matrix.mul_assoc]
        _ = Q₁ * Q₂ * Q₃ * Q₄ := by rw [(auxFreshSites P k κ false).sectorProj_mul_self]
    have h := hstep false true B.pB _ hq
    have ha : (if false = !c.isFwd ∧ true = c.box then B.pB + 1 else B.pB) = (B.bump c).pB := by
      cases c <;> rfl
    rwa [ha] at h
  rw [auxTwistSectorProj_eq_prod, auxTwistSectorProj_eq_prod]
  calc Q₁' * Q₂' * Q₃' * Q₄' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄))
      = Q₁' * Q₂' * Q₃' * (Q₄' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄))) := by
        simp only [Matrix.mul_assoc]
    _ = Q₁' * Q₂' * (Q₃' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄))) := by
        rw [habs₄]; simp only [Matrix.mul_assoc]
    _ = Q₁' * (Q₂' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄))) := by
        rw [habs₃]; simp only [Matrix.mul_assoc]
    _ = Q₁' * (coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄)) := by rw [habs₂]
    _ = coloredStepSum P k κ baseCfg col c * (Q₁ * Q₂ * Q₃ * Q₄) := habs₁

end LAppChangeOpsAux

/-- A colored single-change sum maps the row sector `B` into `B.bump c` (`[L6b]`). -/
theorem coloredStepSum_mul_auxRowSectorProj_eq (baseCfg : Fin P.L → SlotInsert k)
    (col : Fin P.L → Bool) (c : Change) (B : FreshBounds) :
    auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) (B.bump c) *
        (coloredStepSum P k κ baseCfg col c *
          auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B) =
      coloredStepSum P k κ baseCfg col c *
        auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B :=
  LAppChangeOpsAux.auxTwistSectorProj_mul_coloredStepSum_eq P baseCfg col c false B

/-- A colored single-change sum maps the two-sided sector `(R, C)` into `(R.bump c, C.bump c)`. -/
theorem coloredStepSum_mul_auxTwoSidedSectorProj_eq (baseCfg : Fin P.L → SlotInsert k)
    (col : Fin P.L → Bool) (c : Change) (R C : FreshBounds) :
    auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          (R.bump c) (C.bump c) *
        (coloredStepSum P k κ baseCfg col c *
          auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C) =
      coloredStepSum P k κ baseCfg col c *
        auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  have hsplit : ∀ R' C' : FreshBounds,
      auxTwoSidedSectorProj P k κ SA SB R' C' =
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false R') *
          ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C') := fun R' C' => by
    simp [auxTwoSidedSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
  have hcomm : ∀ R' C' : FreshBounds,
      Commute ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false R')
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C') := fun R' C' => by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg (fun M => (1 : CMatrix (Aux k)) ⊗ₖ M)
      (twistSectorProj_commute_twist P hdisj false true R' C').eq
  rw [hsplit (R.bump c) (C.bump c), hsplit R C]
  set P_R := (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false R
  set P_C := (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C
  set P_R' := (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false (R.bump c)
  set P_C' := (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true (C.bump c)
  have hR : P_R' * (coloredStepSum P k κ baseCfg col c * P_R) =
      coloredStepSum P k κ baseCfg col c * P_R :=
    LAppChangeOpsAux.auxTwistSectorProj_mul_coloredStepSum_eq (κ := κ) P baseCfg col c false R
  have hC : P_C' * (coloredStepSum P k κ baseCfg col c * P_C) =
      coloredStepSum P k κ baseCfg col c * P_C :=
    LAppChangeOpsAux.auxTwistSectorProj_mul_coloredStepSum_eq (κ := κ) P baseCfg col c true C
  have hRC : P_R * P_C = P_C * P_R := (hcomm R C).eq
  calc P_R' * P_C' * (coloredStepSum P k κ baseCfg col c * (P_R * P_C))
      = P_R' * ((P_C' * (coloredStepSum P k κ baseCfg col c * P_C)) * P_R) := by
        rw [hRC]; simp only [Matrix.mul_assoc]
    _ = (P_R' * (coloredStepSum P k κ baseCfg col c * P_R)) * P_C := by
        rw [hC, Matrix.mul_assoc _ P_C P_R, ← hRC]; simp only [Matrix.mul_assoc]
    _ = coloredStepSum P k κ baseCfg col c * (P_R * P_C) := by
        rw [hR, Matrix.mul_assoc]

/-- A same-box reverse–forward pair with intervening filter `auxFilter D'` maps the two-sided
sector `(R, C)` into `((R.bump rev).bump fwd, (C.bump rev).bump fwd)`. -/
theorem coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_eq (baseCfg : Fin P.L → SlotInsert k)
    (col : Fin P.L → Bool) (b : Bool) (D' : CMatrix (TC.Dat k)) (R C : FreshBounds) :
    auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          ((R.bump (if b then .revB else .revA)).bump (if b then .fwdB else .fwdA))
          ((C.bump (if b then .revB else .revA)).bump (if b then .fwdB else .fwdA)) *
        (coloredStepSum P k κ baseCfg col (if b then .fwdB else .fwdA) * auxFilter P k κ D' *
          coloredStepSum P k κ baseCfg col (if b then .revB else .revA) *
          auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C) =
      coloredStepSum P k κ baseCfg col (if b then .fwdB else .fwdA) * auxFilter P k κ D' *
        coloredStepSum P k κ baseCfg col (if b then .revB else .revA) *
        auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C := by
  set cR := if b then Change.revB else .revA
  set cF := if b then Change.fwdB else .fwdA
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have h1 : auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR) *
        (coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C) =
      coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C :=
    coloredStepSum_mul_auxTwoSidedSectorProj_eq (κ := κ) P baseCfg col cR R C
  have h2 : auxTwoSidedSectorProj P k κ SA SB ((R.bump cR).bump cF) ((C.bump cR).bump cF) *
        (coloredStepSum P k κ baseCfg col cF *
          auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR)) =
      coloredStepSum P k κ baseCfg col cF *
        auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR) :=
    coloredStepSum_mul_auxTwoSidedSectorProj_eq (κ := κ) P baseCfg col cF (R.bump cR) (C.bump cR)
  have hcomm : Commute (auxFilter P k κ D')
      (auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR)) := by
    have h4 : ∀ (t : Bool) (B : FreshBounds),
        Commute (auxFilter P k κ D') ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B) :=
      fun t B => by
        rw [LAppChangeOpsAux.auxTwistSectorProj_eq_prod]
        exact (((auxFilter_commute_sectorProj P D' true t B.cA SA).mul_right
          (auxFilter_commute_sectorProj P D' false t B.pA SA)).mul_right
          (auxFilter_commute_sectorProj P D' true t B.cB SB)).mul_right
          (auxFilter_commute_sectorProj P D' false t B.pB SB)
    have hsp : auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR) =
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false (R.bump cR)) *
          ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true (C.bump cR)) := by
      simp [auxTwoSidedSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
    rw [hsp]
    exact (h4 false (R.bump cR)).mul_right (h4 true (C.bump cR))
  calc auxTwoSidedSectorProj P k κ SA SB ((R.bump cR).bump cF) ((C.bump cR).bump cF) *
          (coloredStepSum P k κ baseCfg col cF * auxFilter P k κ D' *
            coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C)
      = auxTwoSidedSectorProj P k κ SA SB ((R.bump cR).bump cF) ((C.bump cR).bump cF) *
          (coloredStepSum P k κ baseCfg col cF *
            (auxFilter P k κ D' *
              (auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR) *
                (coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C)))) := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = (auxTwoSidedSectorProj P k κ SA SB ((R.bump cR).bump cF) ((C.bump cR).bump cF) *
          (coloredStepSum P k κ baseCfg col cF *
            auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR))) *
          (auxFilter P k κ D' *
            (coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C)) := by
        rw [← Matrix.mul_assoc (auxFilter P k κ D'), hcomm.eq]; simp only [Matrix.mul_assoc]
    _ = coloredStepSum P k κ baseCfg col cF *
          (auxTwoSidedSectorProj P k κ SA SB (R.bump cR) (C.bump cR) *
            auxFilter P k κ D' *
            (coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C)) := by
        rw [h2]; simp only [Matrix.mul_assoc]
    _ = coloredStepSum P k κ baseCfg col cF * auxFilter P k κ D' *
          coloredStepSum P k κ baseCfg col cR * auxTwoSidedSectorProj P k κ SA SB R C := by
        rw [← hcomm.eq]; simp only [Matrix.mul_assoc, h1]

end Propagation

/-! ### L2 operator-norm bounds: steps, reverse–forward pairs, full words and integrands -/

section Norms

open scoped Matrix.Norms.L2Operator

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace LAppChangeOpsAux

open scoped Matrix.Norms.L2Operator in
private theorem norm_le_one_of_hermProj {α : Type*} [Fintype α] [DecidableEq α]
    {Q : CMatrix α} (hH : Q.IsHermitian) (hP : Q * Q = Q) : ‖Q‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h1 : ‖Q.toEuclideanLin x‖ ^ 2 = (inner ℂ x (Q.toEuclideanLin x)).re := by
    have hc : inner ℂ (Q.toEuclideanLin x) (Q.toEuclideanLin x) =
        inner ℂ x (Q.toEuclideanLin x) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      change (Q *ᵥ x.ofLp) ⬝ᵥ star (Q *ᵥ x.ofLp) = (Q *ᵥ x.ofLp) ⬝ᵥ star x.ofLp
      rw [Matrix.star_mulVec, hH.eq, dotProduct_comm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hP, dotProduct_comm]
    have := congrArg Complex.re hc
    rw [inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast this
  have h2 : ‖Q.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖Q.toEuclideanLin x‖ := by
    rw [h1]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change ‖Q.toEuclideanLin x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (Q.toEuclideanLin x), norm_nonneg x]

open scoped Matrix.Norms.L2Operator in
private theorem norm_star_dot_mulVec_le {α : Type*} [Fintype α] [DecidableEq α]
    (M : CMatrix α) (x y : α → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ≤
      ‖M‖ * Real.sqrt (∑ ω, ‖x ω‖ ^ 2) * Real.sqrt (∑ ω, ‖y ω‖ ^ 2) := by
  let ex : EuclideanSpace ℂ α := WithLp.toLp 2 x
  let ey : EuclideanSpace ℂ α := WithLp.toLp 2 y
  have hx : ‖ex‖ = Real.sqrt (∑ ω, ‖x ω‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ex), EuclideanSpace.norm_sq_eq]
  have hy : ‖ey‖ = Real.sqrt (∑ ω, ‖y ω‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ey), EuclideanSpace.norm_sq_eq]
  have heq : star x ⬝ᵥ (M *ᵥ y) = inner ℂ ex (M.toEuclideanLin ey) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [heq, ← hx, ← hy]
  calc ‖inner ℂ ex (M.toEuclideanLin ey)‖
      ≤ ‖ex‖ * ‖M.toEuclideanLin ey‖ := norm_inner_le_norm _ _
    _ ≤ ‖ex‖ * (‖M‖ * ‖ey‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec ey) (norm_nonneg _)
    _ = ‖M‖ * ‖ex‖ * ‖ey‖ := by ring

open scoped Matrix.Norms.L2Operator in
private theorem norm_entry_le_one_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (i j : α) : ‖(U : CMatrix α) i j‖ ≤ 1 := by
  have hu : (U : CMatrix α)ᴴ * (U : CMatrix α) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdiag := congrFun (congrFun hu j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def] at hdiag
  have hsum : ∑ l : α, ‖(U : CMatrix α) l j‖ ^ 2 = 1 := by
    have := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.conj_mul', Complex.one_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] at this
    exact this
  have hle : ‖(U : CMatrix α) i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun l => ‖(U : CMatrix α) l j‖ ^ 2)
      (fun l _ => sq_nonneg ‖(U : CMatrix α) l j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((U : CMatrix α) i j)]

open scoped Matrix.Norms.L2Operator in
private theorem norm_op1_single_le_one {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (g a : V) :
    ‖ℓ.op (Matrix.single g a (1 : ℂ))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hmul : ∀ ω : Ω, (ℓ.op (Matrix.single g a (1 : ℂ)) *ᵥ x.ofLp) ω =
      if ℓ.get ω = some g then x (ℓ.set ω a) else 0 := by
    intro ω
    cases hω : ℓ.get ω with
    | none =>
      simp only [reduceCtorEq, ↓reduceIte]
      have h0 := TC.Lens.op_mul_apply_of_get_eq_none hω (Matrix.single g a (1 : ℂ))
        (Matrix.of fun z (_ : Ω) => x z) ω
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h0
    | some v =>
      have h0 := TC.Lens.op_mul_apply_of_get hℓ hω (Matrix.single g a (1 : ℂ))
        (Matrix.of fun z (_ : Ω) => x z) ω
      have h1 : (ℓ.op (Matrix.single g a (1 : ℂ)) *ᵥ x.ofLp) ω =
          ∑ v' : V, Matrix.single g a (1 : ℂ) v v' * x (ℓ.set ω v') := by
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h0
      rw [h1]
      by_cases hv : v = g
      · subst hv
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp
        · intro v' _ hv'; simp [hv'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Option.some.injEq, hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun v' _ => by simp [Ne.symm hv]
  have hsq : ‖(ℓ.op (Matrix.single g a (1 : ℂ))).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ ω : Ω, ‖(ℓ.op (Matrix.single g a (1 : ℂ)) *ᵥ x.ofLp) ω‖ ^ 2
        = ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ℓ.get ω = some g), ‖x (ℓ.set ω a)‖ ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hmul]; split_ifs <;> simp
      _ = ∑ ω' ∈ (Finset.univ.filter (fun ω : Ω => ℓ.get ω = some g)).image (fun ω => ℓ.set ω a),
            ‖x ω'‖ ^ 2 := by
          symm
          refine Finset.sum_image fun ω₁ h₁ ω₂ h₂ heq => ?_
          have hg1 := (Finset.mem_filter.mp h₁).2
          have hg2 := (Finset.mem_filter.mp h₂).2
          calc ω₁ = ℓ.set ω₁ g := (hℓ.set_get ω₁ g hg1).symm
            _ = ℓ.set (ℓ.set ω₁ a) g := (hℓ.set_set ω₁ a g).symm
            _ = ℓ.set (ℓ.set ω₂ a) g := by rw [heq]
            _ = ℓ.set ω₂ g := hℓ.set_set ω₂ a g
            _ = ω₂ := hℓ.set_get ω₂ g hg2
      _ ≤ ∑ ω' : Ω, ‖x ω'‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun ω' => sq_nonneg _
  change ‖(ℓ.op (Matrix.single g a (1 : ℂ))).toEuclideanLin x‖ ≤ ‖x‖
  nlinarith [norm_nonneg ((ℓ.op (Matrix.single g a (1 : ℂ))).toEuclideanLin x), norm_nonneg x]

private theorem auxRowSectorProj_mul_coloredWordOp_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (w : List Change)
    (Dmat : HiddenMat → CMatrix (TC.Dat k)) (B : FreshBounds) :
    auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          (B.addConst w.length) *
        (coloredWordOp P k κ baseCfg col w Dmat *
          auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B) =
      coloredWordOp P k κ baseCfg col w Dmat *
        auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  induction w using List.reverseRecOn with
  | nil =>
    simpa [FreshBounds.addConst, coloredWordOp_nil, auxRowSectorProj, ← Matrix.mul_kronecker_mul]
      using congrArg (fun M => (1 : CMatrix (Aux k)) ⊗ₖ M)
        (twistSectorProj_mul_self P hdisj false B)
  | append_singleton u c ih =>
    rw [coloredWordOp_concat, List.length_append, List.length_singleton]
    have hcomm : Commute (auxFilter P k κ (Dmat c.inMat))
        (auxRowSectorProj P k κ SA SB (B.addConst u.length)) := by
      rw [auxRowSectorProj, auxTwistSectorProj_eq_prod]
      exact (((auxFilter_commute_sectorProj P _ true false _ SA).mul_right
        (auxFilter_commute_sectorProj P _ false false _ SA)).mul_right
        (auxFilter_commute_sectorProj P _ true false _ SB)).mul_right
        (auxFilter_commute_sectorProj P _ false false _ SB)
    have hbump : auxRowSectorProj P k κ SA SB ((B.addConst u.length).bump c) *
          (coloredStepSum P k κ baseCfg col c *
            auxRowSectorProj P k κ SA SB (B.addConst u.length)) =
        coloredStepSum P k κ baseCfg col c *
          auxRowSectorProj P k κ SA SB (B.addConst u.length) :=
      coloredStepSum_mul_auxRowSectorProj_eq (κ := κ) P baseCfg col c (B.addConst u.length)
    have hmono : auxRowSectorProj P k κ SA SB (B.addConst (u.length + 1)) *
        auxRowSectorProj P k κ SA SB ((B.addConst u.length).bump c) =
        auxRowSectorProj P k κ SA SB ((B.addConst u.length).bump c) := by
      have hle : ((B.addConst u.length).bump c).le (B.addConst (u.length + 1)) := by
        simpa [FreshBounds.addConst_add] using
          (B.addConst u.length).bump_le_addConst_one c
      simp only [auxRowSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        twistSectorProj_mul_of_le P hdisj false hle]
    calc auxRowSectorProj P k κ SA SB (B.addConst (u.length + 1)) *
            (coloredStepSum P k κ baseCfg col c * auxFilter P k κ (Dmat c.inMat) *
              coloredWordOp P k κ baseCfg col u Dmat * auxRowSectorProj P k κ SA SB B)
        = auxRowSectorProj P k κ SA SB (B.addConst (u.length + 1)) *
            (coloredStepSum P k κ baseCfg col c *
              (auxFilter P k κ (Dmat c.inMat) *
                (auxRowSectorProj P k κ SA SB (B.addConst u.length) *
                  (coloredWordOp P k κ baseCfg col u Dmat * auxRowSectorProj P k κ SA SB B)))) := by
          rw [ih]; simp only [Matrix.mul_assoc]
      _ = (auxRowSectorProj P k κ SA SB (B.addConst (u.length + 1)) *
            (coloredStepSum P k κ baseCfg col c *
              auxRowSectorProj P k κ SA SB (B.addConst u.length))) *
            (auxFilter P k κ (Dmat c.inMat) *
              (coloredWordOp P k κ baseCfg col u Dmat * auxRowSectorProj P k κ SA SB B)) := by
          rw [← Matrix.mul_assoc (auxFilter P k κ (Dmat c.inMat)), hcomm.eq]
          simp only [Matrix.mul_assoc]
      _ = (auxRowSectorProj P k κ SA SB (B.addConst (u.length + 1)) *
            auxRowSectorProj P k κ SA SB ((B.addConst u.length).bump c)) *
            (coloredStepSum P k κ baseCfg col c *
              auxRowSectorProj P k κ SA SB (B.addConst u.length)) *
            (auxFilter P k κ (Dmat c.inMat) *
              (coloredWordOp P k κ baseCfg col u Dmat * auxRowSectorProj P k κ SA SB B)) := by
          conv_lhs => rw [← hbump]
          simp only [Matrix.mul_assoc]
      _ = coloredStepSum P k κ baseCfg col c *
            (auxRowSectorProj P k κ SA SB (B.addConst u.length) *
              auxFilter P k κ (Dmat c.inMat) *
              (coloredWordOp P k κ baseCfg col u Dmat * auxRowSectorProj P k κ SA SB B)) := by
          rw [hmono, hbump]; simp only [Matrix.mul_assoc]
      _ = coloredStepSum P k κ baseCfg col c * auxFilter P k κ (Dmat c.inMat) *
            coloredWordOp P k κ baseCfg col u Dmat * auxRowSectorProj P k κ SA SB B := by
          rw [hcomm.symm.eq]; simp only [Matrix.mul_assoc, ih]

private theorem auxTwoSidedSectorProj_mul_coloredWordOp_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (w : List Change)
    (Dmat : HiddenMat → CMatrix (TC.Dat k)) (R C : FreshBounds) :
    auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          (R.addConst w.length) (C.addConst w.length) *
        (coloredWordOp P k κ baseCfg col w Dmat *
          auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C) =
      coloredWordOp P k κ baseCfg col w Dmat *
        auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  induction w using List.reverseRecOn with
  | nil =>
    simpa [FreshBounds.addConst, coloredWordOp_nil, auxTwoSidedSectorProj,
      ← Matrix.mul_kronecker_mul]
      using congrArg (fun M => (1 : CMatrix (Aux k)) ⊗ₖ M)
        (twoSidedSectorProj_mul_self P hdisj R C)
  | append_singleton u c ih =>
    rw [coloredWordOp_concat, List.length_append, List.length_singleton]
    have hcomm : Commute (auxFilter P k κ (Dmat c.inMat))
        (auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length)) := by
      have h4 : ∀ (t : Bool) (B' : FreshBounds),
          Commute (auxFilter P k κ (Dmat c.inMat))
            ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B') := fun t B' => by
        rw [auxTwistSectorProj_eq_prod]
        exact (((auxFilter_commute_sectorProj P _ true t _ SA).mul_right
          (auxFilter_commute_sectorProj P _ false t _ SA)).mul_right
          (auxFilter_commute_sectorProj P _ true t _ SB)).mul_right
          (auxFilter_commute_sectorProj P _ false t _ SB)
      have hsp : auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length) =
          ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false (R.addConst u.length)) *
            ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true (C.addConst u.length)) := by
        simp [auxTwoSidedSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
      rw [hsp]
      exact (h4 false _).mul_right (h4 true _)
    have hbump : auxTwoSidedSectorProj P k κ SA SB ((R.addConst u.length).bump c)
            ((C.addConst u.length).bump c) *
          (coloredStepSum P k κ baseCfg col c *
            auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length)) =
        coloredStepSum P k κ baseCfg col c *
          auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length) :=
      coloredStepSum_mul_auxTwoSidedSectorProj_eq (κ := κ) P baseCfg col c
        (R.addConst u.length) (C.addConst u.length)
    have hmono : auxTwoSidedSectorProj P k κ SA SB (R.addConst (u.length + 1))
          (C.addConst (u.length + 1)) *
        auxTwoSidedSectorProj P k κ SA SB ((R.addConst u.length).bump c)
          ((C.addConst u.length).bump c) =
        auxTwoSidedSectorProj P k κ SA SB ((R.addConst u.length).bump c)
          ((C.addConst u.length).bump c) := by
      have hR : ((R.addConst u.length).bump c).le (R.addConst (u.length + 1)) := by
        simpa [FreshBounds.addConst_add] using (R.addConst u.length).bump_le_addConst_one c
      have hC : ((C.addConst u.length).bump c).le (C.addConst (u.length + 1)) := by
        simpa [FreshBounds.addConst_add] using (C.addConst u.length).bump_le_addConst_one c
      simp only [auxTwoSidedSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        twoSidedSectorProj_mul_of_le P hdisj hR hC]
    calc auxTwoSidedSectorProj P k κ SA SB (R.addConst (u.length + 1)) (C.addConst (u.length + 1)) *
            (coloredStepSum P k κ baseCfg col c * auxFilter P k κ (Dmat c.inMat) *
              coloredWordOp P k κ baseCfg col u Dmat * auxTwoSidedSectorProj P k κ SA SB R C)
        = auxTwoSidedSectorProj P k κ SA SB (R.addConst (u.length + 1)) (C.addConst (u.length + 1)) *
            (coloredStepSum P k κ baseCfg col c *
              (auxFilter P k κ (Dmat c.inMat) *
                (auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length) *
                  (coloredWordOp P k κ baseCfg col u Dmat * auxTwoSidedSectorProj P k κ SA SB R C)))) := by
          rw [ih]; simp only [Matrix.mul_assoc]
      _ = (auxTwoSidedSectorProj P k κ SA SB (R.addConst (u.length + 1)) (C.addConst (u.length + 1)) *
            (coloredStepSum P k κ baseCfg col c *
              auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length))) *
            (auxFilter P k κ (Dmat c.inMat) *
              (coloredWordOp P k κ baseCfg col u Dmat * auxTwoSidedSectorProj P k κ SA SB R C)) := by
          rw [← Matrix.mul_assoc (auxFilter P k κ (Dmat c.inMat)), hcomm.eq]
          simp only [Matrix.mul_assoc]
      _ = (auxTwoSidedSectorProj P k κ SA SB (R.addConst (u.length + 1)) (C.addConst (u.length + 1)) *
            auxTwoSidedSectorProj P k κ SA SB ((R.addConst u.length).bump c)
              ((C.addConst u.length).bump c)) *
            (coloredStepSum P k κ baseCfg col c *
              auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length)) *
            (auxFilter P k κ (Dmat c.inMat) *
              (coloredWordOp P k κ baseCfg col u Dmat * auxTwoSidedSectorProj P k κ SA SB R C)) := by
          conv_lhs => rw [← hbump]
          simp only [Matrix.mul_assoc]
      _ = coloredStepSum P k κ baseCfg col c *
            (auxTwoSidedSectorProj P k κ SA SB (R.addConst u.length) (C.addConst u.length) *
              auxFilter P k κ (Dmat c.inMat) *
              (coloredWordOp P k κ baseCfg col u Dmat * auxTwoSidedSectorProj P k κ SA SB R C)) := by
          rw [hmono, hbump]; simp only [Matrix.mul_assoc]
      _ = coloredStepSum P k κ baseCfg col c * auxFilter P k κ (Dmat c.inMat) *
            coloredWordOp P k κ baseCfg col u Dmat * auxTwoSidedSectorProj P k κ SA SB R C := by
          rw [hcomm.symm.eq]; simp only [Matrix.mul_assoc, ih]

private theorem auxRowSectorProj_absorb_single {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (isC : Bool) (B : FreshBounds) (b : Bool) :
    (auxFreshSites P k κ isC).sectorProj false (if isC then B.cOf b else B.pOf b)
        (if b then SB else SA) * auxRowSectorProj P k κ SA SB B =
      auxRowSectorProj P k κ SA SB B := by
  rw [auxRowSectorProj, auxTwistSectorProj_eq_prod]
  cases b <;> cases isC <;> simp only [FreshBounds.cOf, FreshBounds.pOf, ite_true, ite_false,
    Bool.false_eq_true]
  · have hc := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true false false B.pA B.cA false false).eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((auxFreshSites P k κ false).sectorProj false B.pA SA),
      (auxFreshSites P k κ false).sectorProj_mul_self]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (auxFreshSites P k κ true).sectorProj_mul_self]
  · have hc1 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true false false B.pB B.cA true false).eq
    have hc2 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false false false false B.pB B.pA true false).eq
    have hc3 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true false false B.pB B.cB true true).eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hc3
    calc _ = (auxFreshSites P k κ true).sectorProj false B.cA SA *
              (auxFreshSites P k κ false).sectorProj false B.pA SA *
              (auxFreshSites P k κ true).sectorProj false B.cB SB *
              ((auxFreshSites P k κ false).sectorProj false B.pB SB *
                (auxFreshSites P k κ false).sectorProj false B.pB SB) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((auxFreshSites P k κ false).sectorProj false B.pB SB)
            ((auxFreshSites P k κ false).sectorProj false B.pA SA), hc2]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((auxFreshSites P k κ false).sectorProj false B.pB SB)
            ((auxFreshSites P k κ true).sectorProj false B.cB SB), hc3]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(auxFreshSites P k κ false).sectorProj_mul_self]
  · have hc1 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj true true false false B.cB B.cA true false).eq
    have hc2 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj true false false false B.cB B.pA true false).eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
    calc _ = (auxFreshSites P k κ true).sectorProj false B.cA SA *
              (auxFreshSites P k κ false).sectorProj false B.pA SA *
              ((auxFreshSites P k κ true).sectorProj false B.cB SB *
                (auxFreshSites P k κ true).sectorProj false B.cB SB) *
              (auxFreshSites P k κ false).sectorProj false B.pB SB := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((auxFreshSites P k κ true).sectorProj false B.cB SB)
            ((auxFreshSites P k κ false).sectorProj false B.pA SA), hc2]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(auxFreshSites P k κ true).sectorProj_mul_self]

private theorem auxTwoSided_absorb_factor {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (isC t : Bool) (R C : FreshBounds) (b : Bool) :
    (auxFreshSites P k κ isC).sectorProj t
        (if t then (if isC then C.cOf b else C.pOf b) else (if isC then R.cOf b else R.pOf b))
        (if b then SB else SA) * auxTwoSidedSectorProj P k κ SA SB R C =
      auxTwoSidedSectorProj P k κ SA SB R C := by
  have hsp : auxTwoSidedSectorProj P k κ SA SB R C =
      ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false R) *
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C) := by
    simp [auxTwoSidedSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
  have hcomm : Commute
      ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false R)
      ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg (fun M => (1 : CMatrix (Aux k)) ⊗ₖ M)
      (twistSectorProj_commute_twist P hdisj false true R C).eq
  have habs_t : ∀ (B : FreshBounds),
      (auxFreshSites P k κ isC).sectorProj t (if isC then B.cOf b else B.pOf b)
          (if b then SB else SA) * ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B) =
        (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B := fun B => by
    rw [auxTwistSectorProj_eq_prod]
    cases b <;> cases isC <;> simp only [FreshBounds.cOf, FreshBounds.pOf, ite_true, ite_false,
      Bool.false_eq_true]
    · have hc := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true t t B.pA B.cA false false).eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((auxFreshSites P k κ false).sectorProj t B.pA SA),
        (auxFreshSites P k κ false).sectorProj_mul_self]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (auxFreshSites P k κ true).sectorProj_mul_self]
    · have hc1 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true t t B.pB B.cA true false).eq
      have hc2 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false false t t B.pB B.pA true false).eq
      have hc3 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true t t B.pB B.cB true true).eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hc3
      calc _ = (auxFreshSites P k κ true).sectorProj t B.cA SA *
                (auxFreshSites P k κ false).sectorProj t B.pA SA *
                (auxFreshSites P k κ true).sectorProj t B.cB SB *
                ((auxFreshSites P k κ false).sectorProj t B.pB SB *
                  (auxFreshSites P k κ false).sectorProj t B.pB SB) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((auxFreshSites P k κ false).sectorProj t B.pB SB)
              ((auxFreshSites P k κ false).sectorProj t B.pA SA), hc2]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((auxFreshSites P k κ false).sectorProj t B.pB SB)
              ((auxFreshSites P k κ true).sectorProj t B.cB SB), hc3]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [(auxFreshSites P k κ false).sectorProj_mul_self]
    · have hc1 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj true true t t B.cB B.cA true false).eq
      have hc2 := (auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj true false t t B.cB B.pA true false).eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      calc _ = (auxFreshSites P k κ true).sectorProj t B.cA SA *
                (auxFreshSites P k κ false).sectorProj t B.pA SA *
                ((auxFreshSites P k κ true).sectorProj t B.cB SB *
                  (auxFreshSites P k κ true).sectorProj t B.cB SB) *
                (auxFreshSites P k κ false).sectorProj t B.pB SB := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((auxFreshSites P k κ true).sectorProj t B.cB SB)
              ((auxFreshSites P k κ false).sectorProj t B.pA SA), hc2]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [(auxFreshSites P k κ true).sectorProj_mul_self]
  rw [hsp]
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Matrix.mul_assoc, habs_t R]
  · simp only [↓reduceIte]
    rw [hcomm.eq, ← Matrix.mul_assoc, habs_t C, hcomm.symm.eq]

end LAppChangeOpsAux

theorem norm_auxRowSectorProj_le {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (B : FreshBounds) :
    ‖auxRowSectorProj P k κ SA SB B‖ ≤ 1 :=
  LAppChangeOpsAux.norm_le_one_of_hermProj
    (by rw [auxRowSectorProj, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, (twistSectorProj_isHermitian P hdisj false B).eq])
    (by rw [auxRowSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          twistSectorProj_mul_self P hdisj false B])

theorem norm_auxTwoSidedSectorProj_le {SA SB : Finset (Fin P.L)} (hdisj : Disjoint SA SB)
    (R C : FreshBounds) :
    ‖auxTwoSidedSectorProj P k κ SA SB R C‖ ≤ 1 :=
  LAppChangeOpsAux.norm_le_one_of_hermProj
    (by rw [auxTwoSidedSectorProj, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, (twoSidedSectorProj_isHermitian P hdisj R C).eq])
    (by rw [auxTwoSidedSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          twoSidedSectorProj_mul_self P hdisj R C])

/-- **Colored single-step norm bound on the row sector `B`** (`[L10]`(2), `PortBound`). -/
theorem norm_coloredStepSum_mul_auxRowSectorProj_le (hPB : PortBound)
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (c : Change) (B : FreshBounds) :
    ‖coloredStepSum P k κ baseCfg col c *
        auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B‖ ≤
      boxStepBound k B c.box := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  set S := openSlots P baseCfg c.box
  set Q := auxRowSectorProj P k κ SA SB B
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  have hQC_abs : (auxFreshSites P k κ true).sectorProj false (B.cOf c.box) S * Q = Q := by
    have := LAppChangeOpsAux.auxRowSectorProj_absorb_single (k := k) (κ := κ) P hdisj true B c.box
    cases hb : c.box <;> simpa [hb, SA, SB, S] using this
  have hQP_abs : (auxFreshSites P k κ false).sectorProj false (B.pOf c.box) S * Q = Q := by
    have := LAppChangeOpsAux.auxRowSectorProj_absorb_single (k := k) (κ := κ) P hdisj false B c.box
    cases hb : c.box <;> simpa [hb, SA, SB, S] using this
  have hW : ‖if c.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ‖ ≤ 1 := by
    cases c.box
    · simpa using norm_auxSwap_le P
    · exact LAppChangeOpsAux.norm_le_one_of_hermProj (Q := (1 : CMatrix (AuxEnv P k κ)))
        (by simp) (by simp)
  set QC := (auxFreshSites P k κ true).sectorProj false (B.cOf c.box) S
  set QP := (auxFreshSites P k κ false).sectorProj false (B.pOf c.box) S
  set HC := (holeFreshSites P k κ S true).sectorProj false (B.cOf c.box) S
  set HP := (holeFreshSites P k κ S false).sectorProj false (B.pOf c.box) S
  have hQ_comm : Commute QP QC := by
    have h := LAppChangeOpsAux.auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true false false
      (B.pOf c.box) (B.cOf c.box) c.box c.box
    change Commute ((auxFreshSites P k κ false).sectorProj false (B.pOf c.box) (openSlots P baseCfg c.box))
      ((auxFreshSites P k κ true).sectorProj false (B.cOf c.box) (openSlots P baseCfg c.box))
    cases hb : c.box <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h
  cases hdir : c.isFwd
  · rw [coloredStepSum_eq_rev P baseCfg col hdir]
    have hW_comm : Commute (if c.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ) Q := by
      cases c.box
      · rw [show Q = (1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false B from rfl,
          LAppChangeOpsAux.auxTwistSectorProj_eq_prod]
        exact (((auxSwap_commute_sectorProj P true false B.cA SA).mul_right
          (auxSwap_commute_sectorProj P false false B.pA SA)).mul_right
          (auxSwap_commute_sectorProj P true false B.cB SB)).mul_right
          (auxSwap_commute_sectorProj P false false B.pB SB)
      · exact Commute.one_left _
    have hpush_P : HP * ((envInsertP P k κ S)ᴴ * QP) = (envInsertP P k κ S)ᴴ * QP :=
      LAppChangeOpsAux.envInsert_conj_sector_push P baseCfg c.box false false false (B.pOf c.box) c.box
    have hcomm_C : QC * envInsertP P k κ S = envInsertP P k κ S * HC := by
      have hN : (auxFreshSites P k κ true).Nsym false (B.cOf c.box + 1) S * envInsertP P k κ S =
          envInsertP P k κ S * (holeFreshSites P k κ S true).Nsym false (B.cOf c.box + 1) S := by
        rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun T _ =>
          symProjAt_mul_envInsert_other_tag P S false false T
      exact LAppChangeOpsAux.nullProj_mul_eq_of_mul_eq
        ((auxFreshSites P k κ true).Nsym_isHermitian _ _ _)
        ((holeFreshSites P k κ S true).Nsym_isHermitian _ _ _) hN
    have hcomm_Ch : (envInsertP P k κ S)ᴴ * QC = HC * (envInsertP P k κ S)ᴴ := by
      have h := congrArg Matrix.conjTranspose hcomm_C
      have hQCh : QCᴴ = QC := (auxFreshSites P k κ true).sectorProj_isHermitian false (B.cOf c.box) S
      have hHCh : HCᴴ = HC := (holeFreshSites P k κ S true).sectorProj_isHermitian false (B.cOf c.box) S
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQCh, hHCh] at h
      exact h
    have hU : holeSwap P k κ S * HC = HC * holeSwap P k κ S :=
      (holeSwap_commute_sectorProj (k := k) (κ := κ) P S true false (B.cOf c.box) S).eq
    have hPr : holeColorProj P k κ S col false * HC = HC * holeColorProj P k κ S col false :=
      (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col false true false (B.cOf c.box) S).eq
    have hfac :
        envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
            (envInsertP P k κ S)ᴴ * (if c.box then 1 else auxSwap P k κ) * Q =
        (envInsertC P k κ S * HC) * holeColorProj P k κ S col false * holeSwap P k κ S *
            ((envInsertP P k κ S)ᴴ * QP) * (if c.box then 1 else auxSwap P k κ) * Q := by
      calc envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
              (envInsertP P k κ S)ᴴ * (if c.box then 1 else auxSwap P k κ) * Q
          = envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
              ((envInsertP P k κ S)ᴴ * (QC * (QP * Q))) * (if c.box then 1 else auxSwap P k κ) := by
            rw [hQP_abs, hQC_abs, Matrix.mul_assoc _ _ Q, hW_comm.eq]; simp only [Matrix.mul_assoc]
        _ = envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
              (HC * ((envInsertP P k κ S)ᴴ * QP) * Q) * (if c.box then 1 else auxSwap P k κ) := by
            rw [← Matrix.mul_assoc (envInsertP P k κ S)ᴴ QC (QP * Q), hcomm_Ch]
            simp only [Matrix.mul_assoc]
        _ = envInsertC P k κ S * holeColorProj P k κ S col false * (HC * holeSwap P k κ S) *
              ((envInsertP P k κ S)ᴴ * QP) * Q * (if c.box then 1 else auxSwap P k κ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (holeSwap P k κ S) HC, hU]
            simp only [Matrix.mul_assoc]
        _ = (envInsertC P k κ S * HC) * holeColorProj P k κ S col false * holeSwap P k κ S *
              ((envInsertP P k κ S)ᴴ * QP) * (if c.box then 1 else auxSwap P k κ) * Q := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (holeColorProj P k κ S col false) HC, hPr]
            simp only [Matrix.mul_assoc, hW_comm.symm.eq]
    rw [hfac]
    calc ‖(envInsertC P k κ S * HC) * holeColorProj P k κ S col false * holeSwap P k κ S *
              ((envInsertP P k κ S)ᴴ * QP) * (if c.box then 1 else auxSwap P k κ) * Q‖
        ≤ ‖envInsertC P k κ S * HC‖ * ‖holeColorProj P k κ S col false‖ *
            ‖holeSwap P k κ S‖ * ‖(envInsertP P k κ S)ᴴ * QP‖ *
            ‖if c.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ‖ * ‖Q‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ Real.sqrt (1 + (B.cOf c.box : ℝ) / (2 : ℝ) ^ k) * 1 * 1 *
            Real.sqrt (1 + (B.pOf c.box : ℝ) / (2 : ℝ) ^ k) * 1 * 1 := by
          have h1 : ‖envInsertC P k κ S * HC‖ ≤
              Real.sqrt (1 + (B.cOf c.box : ℝ) / (2 : ℝ) ^ k) :=
            norm_envInsert_mul_sectorProj_le (k := k) (κ := κ) P hPB S true (B.cOf c.box)
          have h2 : ‖holeColorProj P k κ S col false‖ ≤ 1 :=
            norm_holeColorProj_le (k := k) (κ := κ) P S col false
          have h3 : ‖holeSwap P k κ S‖ ≤ 1 :=
            norm_holeSwap_le (k := k) (κ := κ) P S
          have h4 : ‖(envInsertP P k κ S)ᴴ * QP‖ ≤
              Real.sqrt (1 + (B.pOf c.box : ℝ) / (2 : ℝ) ^ k) :=
            norm_envInsert_conjTranspose_mul_sectorProj_le (k := k) (κ := κ) P hPB S false (B.pOf c.box)
          have h5 := hW
          have h6 : ‖Q‖ ≤ 1 := norm_auxRowSectorProj_le (k := k) (κ := κ) P hdisj B
          refine mul_le_mul ?_ h6 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ h5 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ h4 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = boxStepBound k B c.box := by
          rw [boxStepBound, Real.sqrt_mul (by positivity)]; ring
  · rw [coloredStepSum_eq_fwd P baseCfg col hdir]
    have hcomm_P : QP * envInsertC P k κ S = envInsertC P k κ S * HP := by
      have hN : (auxFreshSites P k κ false).Nsym false (B.pOf c.box + 1) S * envInsertC P k κ S =
          envInsertC P k κ S * (holeFreshSites P k κ S false).Nsym false (B.pOf c.box + 1) S := by
        rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun T _ =>
          symProjAt_mul_envInsert_other_tag P S true false T
      exact LAppChangeOpsAux.nullProj_mul_eq_of_mul_eq
        ((auxFreshSites P k κ false).Nsym_isHermitian _ _ _)
        ((holeFreshSites P k κ S false).Nsym_isHermitian _ _ _) hN
    have hcomm_Ph : (envInsertC P k κ S)ᴴ * QP = HP * (envInsertC P k κ S)ᴴ := by
      have h := congrArg Matrix.conjTranspose hcomm_P
      have hQPh : QPᴴ = QP := (auxFreshSites P k κ false).sectorProj_isHermitian false (B.pOf c.box) S
      have hHPh : HPᴴ = HP := (holeFreshSites P k κ S false).sectorProj_isHermitian false (B.pOf c.box) S
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQPh, hHPh] at h
      exact h
    have hU : holeSwap P k κ S * HP = HP * holeSwap P k κ S :=
      (holeSwap_commute_sectorProj (k := k) (κ := κ) P S false false (B.pOf c.box) S).eq
    have hPf : holeColorProj P k κ S col true * HP = HP * holeColorProj P k κ S col true :=
      (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col true false false (B.pOf c.box) S).eq
    have hfac :
        (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
            holeColorProj P k κ S col true * (envInsertC P k κ S)ᴴ * Q =
        (if c.box then 1 else auxSwap P k κ) * (envInsertP P k κ S * HP) * holeSwap P k κ S *
            holeColorProj P k κ S col true * ((envInsertC P k κ S)ᴴ * QC) * Q := by
      calc (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
              holeColorProj P k κ S col true * (envInsertC P k κ S)ᴴ * Q
          = (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
              holeColorProj P k κ S col true * ((envInsertC P k κ S)ᴴ * (QP * (QC * Q))) := by
            rw [hQC_abs, hQP_abs, Matrix.mul_assoc]
        _ = (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
              holeColorProj P k κ S col true *
              (HP * ((envInsertC P k κ S)ᴴ * QC) * Q) := by
            rw [← Matrix.mul_assoc (envInsertC P k κ S)ᴴ QP (QC * Q), hcomm_Ph]
            simp only [Matrix.mul_assoc]
        _ = (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
              (HP * holeColorProj P k κ S col true) * ((envInsertC P k κ S)ᴴ * QC) * Q := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (holeColorProj P k κ S col true) HP, hPf]
            simp only [Matrix.mul_assoc]
        _ = (if c.box then 1 else auxSwap P k κ) * (envInsertP P k κ S * HP) * holeSwap P k κ S *
              holeColorProj P k κ S col true * ((envInsertC P k κ S)ᴴ * QC) * Q := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (holeSwap P k κ S) HP, hU]
            simp only [Matrix.mul_assoc]
    rw [hfac]
    calc ‖(if c.box then 1 else auxSwap P k κ) * (envInsertP P k κ S * HP) * holeSwap P k κ S *
              holeColorProj P k κ S col true * ((envInsertC P k κ S)ᴴ * QC) * Q‖
        ≤ ‖if c.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ‖ *
            ‖envInsertP P k κ S * HP‖ * ‖holeSwap P k κ S‖ *
            ‖holeColorProj P k κ S col true‖ * ‖(envInsertC P k κ S)ᴴ * QC‖ * ‖Q‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * Real.sqrt (1 + (B.pOf c.box : ℝ) / (2 : ℝ) ^ k) * 1 * 1 *
            Real.sqrt (1 + (B.cOf c.box : ℝ) / (2 : ℝ) ^ k) * 1 := by
          have h1 := hW
          have h2 : ‖envInsertP P k κ S * HP‖ ≤
              Real.sqrt (1 + (B.pOf c.box : ℝ) / (2 : ℝ) ^ k) :=
            norm_envInsert_mul_sectorProj_le (k := k) (κ := κ) P hPB S false (B.pOf c.box)
          have h3 : ‖holeSwap P k κ S‖ ≤ 1 :=
            norm_holeSwap_le (k := k) (κ := κ) P S
          have h4 : ‖holeColorProj P k κ S col true‖ ≤ 1 :=
            norm_holeColorProj_le (k := k) (κ := κ) P S col true
          have h5 : ‖(envInsertC P k κ S)ᴴ * QC‖ ≤
              Real.sqrt (1 + (B.cOf c.box : ℝ) / (2 : ℝ) ^ k) :=
            norm_envInsert_conjTranspose_mul_sectorProj_le (k := k) (κ := κ) P hPB S true (B.cOf c.box)
          have h6 : ‖Q‖ ≤ 1 := norm_auxRowSectorProj_le (k := k) (κ := κ) P hdisj B
          refine mul_le_mul ?_ h6 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ h5 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ h4 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = boxStepBound k B c.box := by
          rw [boxStepBound, Real.sqrt_mul (by positivity)]; ring

/-- Colored single-step norm bound on the two-sided sector `(R, C)`. -/
theorem norm_coloredStepSum_mul_auxTwoSidedSectorProj_le (hPB : PortBound)
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (c : Change) (R C : FreshBounds) :
    ‖coloredStepSum P k κ baseCfg col c *
        auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C‖ ≤
      boxStepBound k R c.box := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  have hsp : auxTwoSidedSectorProj P k κ SA SB R C =
      auxRowSectorProj P k κ SA SB R *
        ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C) := by
    simp [auxTwoSidedSectorProj, auxRowSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
  have hC : ‖(1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C‖ ≤ 1 :=
    LAppChangeOpsAux.norm_le_one_of_hermProj
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            (twistSectorProj_isHermitian P hdisj true C).eq])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
            twistSectorProj_mul_self P hdisj true C])
  rw [hsp, ← Matrix.mul_assoc]
  calc ‖coloredStepSum P k κ baseCfg col c * auxRowSectorProj P k κ SA SB R *
          ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C)‖
      ≤ ‖coloredStepSum P k κ baseCfg col c * auxRowSectorProj P k κ SA SB R‖ *
          ‖(1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C‖ := norm_mul_le _ _
    _ ≤ boxStepBound k R c.box * 1 := mul_le_mul
        (norm_coloredStepSum_mul_auxRowSectorProj_le P hPB baseCfg col c R) hC
        (norm_nonneg _) (boxStepBound_nonneg k R c.box)
    _ = boxStepBound k R c.box := mul_one _

/-- **Plan `norm_sum_changeOp_le`** (`[L10]`(2), lower-bound appendix outline §5.3): L2 operator norm of
the uncolored change sum restricted to typical sectors `B`. -/
theorem norm_sum_changeOp_le (hPB : PortBound) (baseCfg : Fin P.L → SlotInsert k)
    (c : Change) (B : FreshBounds) :
    ‖auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) (B.bump c) *
        (∑ s ∈ openSlots P baseCfg c.box, stepOp P k κ c s) *
        auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B‖ ≤
      boxStepBound k B c.box := by
  have hcol : ∑ s ∈ openSlots P baseCfg c.box, stepOp P k κ c s =
      coloredStepSum P k κ baseCfg (fun _ => c.isFwd) c := by
    rw [coloredStepSum, stepSumOn_const]
  rw [hcol, Matrix.mul_assoc,
    coloredStepSum_mul_auxRowSectorProj_eq P baseCfg (fun _ => c.isFwd) c B]
  exact norm_coloredStepSum_mul_auxRowSectorProj_le P hPB baseCfg (fun _ => c.isFwd) c B

/-- Plan `norm_sum_changeOp_le` specialized to `regime1Bounds k mA mB`:
`≤ √((1 + C_r)(1 + C_r * m_box / N))`. -/
theorem norm_sum_changeOp_regime1_le (hPB : PortBound) (baseCfg : Fin P.L → SlotInsert k)
    (c : Change) (mA mB : ℕ) :
    ‖auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          ((regime1Bounds k mA mB).bump c) *
        (∑ s ∈ openSlots P baseCfg c.box, stepOp P k κ c s) *
        auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          (regime1Bounds k mA mB)‖ ≤
      Real.sqrt ((1 + (Cr : ℝ)) *
        (1 + (Cr : ℝ) * ((if c.box then mB else mA : ℕ) : ℝ) / ((2 : ℝ) ^ k) ^ 2)) := by
  refine (norm_sum_changeOp_le P hPB baseCfg c (regime1Bounds k mA mB)).trans ?_
  have h := boxStepBound_regime1Bounds_addConst_le k mA mB 0 c.box
  simpa [FreshBounds.addConst] using h

/-- **Fixed-error middle-factor norm bound (`[X2]`, `locations.tex` lines 263–268):** on the
two-sided sector `(R, C)`, a same-box reverse–forward pair with intervening filter `auxFilter D'`
costs at most `(1 + p_b / n) * (max(c_b, c'_b) / n) * ‖D'ᵀ‖`. -/
theorem norm_coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_le (hPB : PortBound)
    (hPB2 : PortBoundTwoSided) (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (b : Bool) (D' : CMatrix (TC.Dat k)) (R C : FreshBounds) :
    ‖coloredStepSum P k κ baseCfg col (if b then .fwdB else .fwdA) * auxFilter P k κ D' *
        coloredStepSum P k κ baseCfg col (if b then .revB else .revA) *
        auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) R C‖ ≤
      (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) *
        (((max (R.cOf b) (C.cOf b) : ℕ) : ℝ) / (2 : ℝ) ^ k) * ‖D'ᵀ‖ := by
  rw [coloredStepSum_rev_fwd_eq P baseCfg col b D']
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  set S := openSlots P baseCfg b
  set Q := auxTwoSidedSectorProj P k κ SA SB R C
  set VP := envInsertP P k κ S
  set VC := envInsertC P k κ S
  set U := holeSwap P k κ S
  set Pf := holeColorProj P k κ S col true
  set Pr := holeColorProj P k κ S col false
  set Dh := holeAuxOp P k κ S D'ᵀ
  set W := if b then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  have hW_norm : ‖W‖ ≤ 1 := by
    cases b
    · simp [W]; exact norm_auxSwap_le P
    · exact LAppChangeOpsAux.norm_le_one_of_hermProj (Q := (1 : CMatrix (AuxEnv P k κ)))
        (by simp) (by simp)
  have hW_comm : Commute W Q := by
    cases b
    · have h4 : ∀ (t : Bool) (B' : FreshBounds),
          Commute (auxSwap P k κ) ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B') :=
        fun t B' => by
          rw [LAppChangeOpsAux.auxTwistSectorProj_eq_prod]
          exact (((auxSwap_commute_sectorProj P true t B'.cA SA).mul_right
            (auxSwap_commute_sectorProj P false t B'.pA SA)).mul_right
            (auxSwap_commute_sectorProj P true t B'.cB SB)).mul_right
            (auxSwap_commute_sectorProj P false t B'.pB SB)
      have hsp : Q = ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false R) *
          ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true C) := by
        simp [Q, auxTwoSidedSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
      rw [hsp]; exact (h4 false R).mul_right (h4 true C)
    · exact Commute.one_left _
  set QP := (auxFreshSites P k κ false).sectorProj false (R.pOf b) S
  set QC := (auxFreshSites P k κ true).sectorProj false (R.cOf b) S
  set QC' := (auxFreshSites P k κ true).sectorProj true (C.cOf b) S
  set HP := (holeFreshSites P k κ S false).sectorProj false (R.pOf b) S
  set HC := (holeFreshSites P k κ S true).sectorProj false (R.cOf b) S
  set HC' := (holeFreshSites P k κ S true).sectorProj true (C.cOf b) S
  have hQP_abs : QP * Q = Q := by
    have := LAppChangeOpsAux.auxTwoSided_absorb_factor (k := k) (κ := κ) P hdisj false false R C b
    cases b <;> simpa [QP, Q, SA, SB, S] using this
  have hQC_abs : QC * Q = Q := by
    have := LAppChangeOpsAux.auxTwoSided_absorb_factor (k := k) (κ := κ) P hdisj true false R C b
    cases b <;> simpa [QC, Q, SA, SB, S] using this
  have hQC'_abs : QC' * Q = Q := by
    have := LAppChangeOpsAux.auxTwoSided_absorb_factor (k := k) (κ := κ) P hdisj true true R C b
    cases b <;> simpa [QC', Q, SA, SB, S] using this
  have hC_other : ∀ (t : Bool) (a : ℕ),
      (auxFreshSites P k κ true).sectorProj t a S * VP =
        VP * (holeFreshSites P k κ S true).sectorProj t a S := fun t a => by
    have hN : (auxFreshSites P k κ true).Nsym t (a + 1) S * VP =
        VP * (holeFreshSites P k κ S true).Nsym t (a + 1) S := by
      rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun T _ => symProjAt_mul_envInsert_other_tag P S false t T
    exact LAppChangeOpsAux.nullProj_mul_eq_of_mul_eq
      ((auxFreshSites P k κ true).Nsym_isHermitian _ _ _)
      ((holeFreshSites P k κ S true).Nsym_isHermitian _ _ _) hN
  have hCh_other : ∀ (t : Bool) (a : ℕ),
      VPᴴ * (auxFreshSites P k κ true).sectorProj t a S =
        (holeFreshSites P k κ S true).sectorProj t a S * VPᴴ := fun t a => by
    have h := congrArg Matrix.conjTranspose (hC_other t a)
    have h1 : ((auxFreshSites P k κ true).sectorProj t a S)ᴴ =
        (auxFreshSites P k κ true).sectorProj t a S :=
      (auxFreshSites P k κ true).sectorProj_isHermitian t a S
    have h2 : ((holeFreshSites P k κ S true).sectorProj t a S)ᴴ =
        (holeFreshSites P k κ S true).sectorProj t a S :=
      (holeFreshSites P k κ S true).sectorProj_isHermitian t a S
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, h2] at h
    exact h
  have hP_other : QP * VC = VC * HP := by
    have hN : (auxFreshSites P k κ false).Nsym false (R.pOf b + 1) S * VC =
        VC * (holeFreshSites P k κ S false).Nsym false (R.pOf b + 1) S := by
      rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun T _ => symProjAt_mul_envInsert_other_tag P S true false T
    exact LAppChangeOpsAux.nullProj_mul_eq_of_mul_eq
      ((auxFreshSites P k κ false).Nsym_isHermitian _ _ _)
      ((holeFreshSites P k κ S false).Nsym_isHermitian _ _ _) hN
  have hPh_other : VCᴴ * QP = HP * VCᴴ := by
    have h := congrArg Matrix.conjTranspose hP_other
    have hQPh : QPᴴ = QP := (auxFreshSites P k κ false).sectorProj_isHermitian false (R.pOf b) S
    have hHPh : HPᴴ = HP := (holeFreshSites P k κ S false).sectorProj_isHermitian false (R.pOf b) S
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQPh, hHPh] at h
    exact h
  have hHP_gram : Commute HP (VCᴴ * VC - 1) := by
    change HP * (VCᴴ * VC - 1) = (VCᴴ * VC - 1) * HP
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    calc HP * (VCᴴ * VC) = (HP * VCᴴ) * VC := by simp only [Matrix.mul_assoc]
      _ = (VCᴴ * QP) * VC := by rw [hPh_other]
      _ = VCᴴ * (QP * VC) := by simp only [Matrix.mul_assoc]
      _ = VCᴴ * (VC * HP) := by rw [hP_other]
      _ = (VCᴴ * VC) * HP := by simp only [Matrix.mul_assoc]
  have hHP_push : HP * (VPᴴ * QP) = VPᴴ * QP := by
    have h : HP * (VPᴴ * QP) = VPᴴ * QP := by
      have := LAppChangeOpsAux.envInsert_conj_sector_push (k := k) (κ := κ) P baseCfg b false false false (R.pOf b) b
      simpa [S, VP, QP, HP] using this
    exact h
  have hHP_idem : HP * HP = HP := (holeFreshSites P k κ S false).sectorProj_mul_self _ _ _
  have hHC_HC' : Commute HC HC' :=
    (holeFreshSites P k κ S true).sectorProj_commute_nested false true _ _
      (Or.inl Finset.Subset.rfl)
  have hHP_HC : Commute HP HC :=
    (holeFreshSites_sectorProj_commute_other_tag P S false false _ _ S S).symm
  have hHP_HC' : Commute HP HC' :=
    (holeFreshSites_sectorProj_commute_other_tag P S true false _ _ S S).symm
  have hQ_PC : Commute QP QC :=
    (LAppChangeOpsAux.auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true false false
      (R.pOf b) (R.cOf b) b b |> fun h => by cases b <;> simpa [QP, QC, SA, SB, S] using h)
  have hQ_PC' : Commute QP QC' :=
    (LAppChangeOpsAux.auxFreshSites_factor_commute (k := k) (κ := κ) P hdisj false true false true
      (R.pOf b) (C.cOf b) b b |> fun h => by cases b <;> simpa [QP, QC', SA, SB, S] using h)
  have hQ_CC' : Commute QC QC' :=
    (auxFreshSites P k κ true).sectorProj_commute_nested false true _ _ (Or.inl Finset.Subset.rfl)
  have hpull_C : ∀ (t : Bool) (a : ℕ),
      (holeFreshSites P k κ S true).sectorProj t a S * (Dh * U * VPᴴ) =
        Dh * U * VPᴴ * (auxFreshSites P k κ true).sectorProj t a S := fun t a => by
    have hD : Dh * (holeFreshSites P k κ S true).sectorProj t a S =
        (holeFreshSites P k κ S true).sectorProj t a S * Dh :=
      (holeAuxOp_commute_sectorProj (k := k) (κ := κ) P S D'ᵀ true t a S).eq
    have hU : U * (holeFreshSites P k κ S true).sectorProj t a S =
        (holeFreshSites P k κ S true).sectorProj t a S * U :=
      (holeSwap_commute_sectorProj (k := k) (κ := κ) P S true t a S).eq
    calc (holeFreshSites P k κ S true).sectorProj t a S * (Dh * U * VPᴴ)
        = ((holeFreshSites P k κ S true).sectorProj t a S * Dh) * U * VPᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Dh * ((holeFreshSites P k κ S true).sectorProj t a S * U) * VPᴴ := by
          rw [← hD]; simp only [Matrix.mul_assoc]
      _ = Dh * U * ((holeFreshSites P k κ S true).sectorProj t a S * VPᴴ) := by
          rw [← hU]; simp only [Matrix.mul_assoc]
      _ = Dh * U * VPᴴ * (auxFreshSites P k κ true).sectorProj t a S := by
          rw [← hCh_other t a]; simp only [Matrix.mul_assoc]
  have hPr_C : HC * Pr = Pr * HC :=
    (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col false true false
      (R.cOf b) S).symm.eq
  have hPr_C' : HC' * Pr = Pr * HC' :=
    (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col false true true
      (C.cOf b) S).symm.eq
  have hPr_P : HP * Pr = Pr * HP :=
    (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col false false false
      (R.pOf b) S).symm.eq
  have hPf_P : HP * Pf = Pf * HP :=
    (holeColorProj_commute_sectorProj (k := k) (κ := κ) P S col true false false
      (R.pOf b) S).symm.eq
  have hDh_P : HP * Dh = Dh * HP :=
    (holeAuxOp_commute_sectorProj (k := k) (κ := κ) P S D'ᵀ false false
      (R.pOf b) S).symm.eq
  have hU_P : HP * U = U * HP :=
    (holeSwap_commute_sectorProj (k := k) (κ := κ) P S false false (R.pOf b) S).symm.eq
  have hmid :
      (VCᴴ * VC - 1) * Pr * Dh * U * (VPᴴ * Q) =
      ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U * (VPᴴ * QP) * Q := by
    have hQQ : QC * (QC' * (QP * Q)) = Q := by rw [hQP_abs, hQC'_abs, hQC_abs]
    have hpull1 : Dh * U * VPᴴ * QC = HC * (Dh * U * VPᴴ) := (hpull_C false (R.cOf b)).symm
    have hpull2 : Dh * U * VPᴴ * QC' = HC' * (Dh * U * VPᴴ) := (hpull_C true (C.cOf b)).symm
    calc (VCᴴ * VC - 1) * Pr * Dh * U * (VPᴴ * Q)
        = (VCᴴ * VC - 1) * Pr * Dh * U * (VPᴴ * (QC * (QC' * (QP * Q)))) := by rw [hQQ]
      _ = (VCᴴ * VC - 1) * Pr * (Dh * U * VPᴴ * QC) * (QC' * (QP * Q)) := by
          simp only [Matrix.mul_assoc]
      _ = (VCᴴ * VC - 1) * (HC * Pr) * (Dh * U * VPᴴ * QC') * (QP * Q) := by
          rw [hpull1]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Pr HC, ← hPr_C]; simp only [Matrix.mul_assoc]
      _ = (VCᴴ * VC - 1) * HC * (HC' * Pr) * (Dh * U * VPᴴ) * (QP * Q) := by
          rw [hpull2]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Pr HC', ← hPr_C']; simp only [Matrix.mul_assoc]
      _ = ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U * (VPᴴ * QP) * Q := by
          simp only [Matrix.mul_assoc]
  have hfac :
      W * VP * U * (Pf * (VCᴴ * VC - 1) * Pr * Dh) * U * VPᴴ * W * Q =
      W * (VP * HP) * U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U *
        (VPᴴ * QP) * W * Q := by
    calc W * VP * U * (Pf * (VCᴴ * VC - 1) * Pr * Dh) * U * VPᴴ * W * Q
        = W * VP * U * Pf * ((VCᴴ * VC - 1) * Pr * Dh * U * (VPᴴ * Q)) * W := by
          rw [Matrix.mul_assoc _ W Q, hW_comm.eq]; simp only [Matrix.mul_assoc]
      _ = W * VP * U * Pf * (((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U *
            (HP * (VPᴴ * QP)) * Q) * W := by
          rw [hmid]; conv_lhs => rw [← hHP_push]
      _ = W * VP * U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U *
            (HP * (HP * (VPᴴ * QP))) * Q * W := by
          rw [← Matrix.mul_assoc HP HP, hHP_idem]; simp only [Matrix.mul_assoc]
      _ = W * (VP * HP) * U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U *
            (HP * (VPᴴ * QP)) * Q * W := by
          have hmove : HP * (U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U) =
              U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U * HP := by
            calc HP * (U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U)
                = (HP * U) * Pf * (VCᴴ * VC - 1) * HC * HC' * Pr * Dh * U := by
                  simp only [Matrix.mul_assoc]
              _ = U * (HP * Pf) * (VCᴴ * VC - 1) * HC * HC' * Pr * Dh * U := by
                  rw [hU_P]; simp only [Matrix.mul_assoc]
              _ = U * Pf * (HP * (VCᴴ * VC - 1)) * HC * HC' * Pr * Dh * U := by
                  rw [hPf_P]; simp only [Matrix.mul_assoc]
              _ = U * Pf * (VCᴴ * VC - 1) * (HP * HC) * HC' * Pr * Dh * U := by
                  rw [hHP_gram.eq]; simp only [Matrix.mul_assoc]
              _ = U * Pf * (VCᴴ * VC - 1) * HC * (HP * HC') * Pr * Dh * U := by
                  rw [hHP_HC.eq]; simp only [Matrix.mul_assoc]
              _ = U * Pf * (VCᴴ * VC - 1) * HC * HC' * (HP * Pr) * Dh * U := by
                  rw [hHP_HC'.eq]; simp only [Matrix.mul_assoc]
              _ = U * Pf * (VCᴴ * VC - 1) * HC * HC' * Pr * (HP * Dh) * U := by
                  rw [hPr_P]; simp only [Matrix.mul_assoc]
              _ = U * Pf * (VCᴴ * VC - 1) * HC * HC' * Pr * Dh * (HP * U) := by
                  rw [hDh_P]; simp only [Matrix.mul_assoc]
              _ = U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U * HP := by
                  rw [hU_P]; simp only [Matrix.mul_assoc]
          have := congrArg (fun M => W * VP * M * (HP * (VPᴴ * QP)) * Q * W) hmove.symm
          simpa only [Matrix.mul_assoc] using this
      _ = W * (VP * HP) * U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U *
            (VPᴴ * QP) * W * Q := by
          rw [hHP_push]; simp only [Matrix.mul_assoc, hW_comm.symm.eq]
  rw [hfac]
  calc ‖W * (VP * HP) * U * Pf * ((VCᴴ * VC - 1) * (HC * HC')) * Pr * Dh * U *
            (VPᴴ * QP) * W * Q‖
      ≤ ‖W‖ * ‖VP * HP‖ * ‖U‖ * ‖Pf‖ * ‖(VCᴴ * VC - 1) * (HC * HC')‖ *
          ‖Pr‖ * ‖Dh‖ * ‖U‖ * ‖VPᴴ * QP‖ * ‖W‖ * ‖Q‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) * 1 * 1 *
          (((max (R.cOf b) (C.cOf b) : ℕ) : ℝ) / (2 : ℝ) ^ k) *
          1 * ‖D'ᵀ‖ * 1 * Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) * 1 * 1 := by
        have h1 := hW_norm
        have h2 : ‖VP * HP‖ ≤ Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) :=
          norm_envInsert_mul_sectorProj_le (k := k) (κ := κ) P hPB S false (R.pOf b)
        have h3 : ‖U‖ ≤ 1 := norm_holeSwap_le (k := k) (κ := κ) P S
        have h4 : ‖Pf‖ ≤ 1 := norm_holeColorProj_le (k := k) (κ := κ) P S col true
        have h5 : ‖(VCᴴ * VC - 1) * (HC * HC')‖ ≤
            (((max (R.cOf b) (C.cOf b) : ℕ) : ℝ) / (2 : ℝ) ^ k) :=
          norm_envInsert_gram_sub_one_mul_le (k := k) (κ := κ) P hPB2 S true (R.cOf b) (C.cOf b)
        have h6 : ‖Pr‖ ≤ 1 := norm_holeColorProj_le (k := k) (κ := κ) P S col false
        have h7 : ‖Dh‖ ≤ ‖D'ᵀ‖ := norm_holeAuxOp_le (k := k) (κ := κ) P S D'ᵀ
        have h8 : ‖VPᴴ * QP‖ ≤ Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) :=
          norm_envInsert_conjTranspose_mul_sectorProj_le (k := k) (κ := κ) P hPB S false (R.pOf b)
        have h9 : ‖Q‖ ≤ 1 := norm_auxTwoSidedSectorProj_le (k := k) (κ := κ) P hdisj R C
        refine mul_le_mul ?_ h9 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h8 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h7 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h6 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h5 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h4 (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) *
          (((max (R.cOf b) (C.cOf b) : ℕ) : ℝ) / (2 : ℝ) ^ k) * ‖D'ᵀ‖ := by
        have hsq : Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) *
            Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) =
            1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k := Real.mul_self_sqrt (by positivity)
        calc 1 * Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) * 1 * 1 *
                (((max (R.cOf b) (C.cOf b) : ℕ) : ℝ) / (2 : ℝ) ^ k) *
                1 * ‖D'ᵀ‖ * 1 * Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) * 1 * 1
            = (Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k) *
                Real.sqrt (1 + (R.pOf b : ℝ) / (2 : ℝ) ^ k)) *
                (((max (R.cOf b) (C.cOf b) : ℕ) : ℝ) / (2 : ℝ) ^ k) * ‖D'ᵀ‖ := by ring
          _ = _ := by rw [hsq]

private theorem prod_fin_append_singleton {α : Type*} (f : α → ℝ) (l : List α) (x : α) :
    ∏ q : Fin (l ++ [x]).length, f (l ++ [x])[q] =
      (∏ q : Fin l.length, f l[q]) * f x := by
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  have h1 : ∏ q : Fin (l ++ [x]).length, f (l ++ [x])[q] =
      ∏ q : Fin (l.length + 1), f ((l ++ [x])[q.val]'(by omega)) :=
    Fintype.prod_equiv (finCongr hlen) _ _ (fun _ => rfl)
  rw [h1, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun q _ => ?_
    simp [List.getElem_append_left q.isLt]
  · simp [List.getElem_append_right]

set_option maxHeartbeats 400000 in
/-- **Full-word typical-sector norm bound (Regime 1, for `LAppLongTerms`):** via
`coloring_average` and `[L6b]` sector propagation, `wordOpDistinct` restricted to `auxRowSectorProj
B` has norm at most `2^|w| * (∏ ‖D_qᵀ‖) * stepBoundA^{#A} * stepBoundB^{#B}` evaluated at
`B.addConst w.length`. -/
theorem norm_wordOpDistinct_mul_auxRowSectorProj_le (hPB : PortBound)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (D : HiddenMat → CMatrix (TC.Dat k)) (B : FreshBounds) :
    ‖wordOpDistinct P k κ baseCfg w D *
        auxRowSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true) B‖ ≤
      (2 : ℝ) ^ w.length * (∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
        (boxStepBound k (B.addConst w.length) false) ^ boxCount w false *
        (boxStepBound k (B.addConst w.length) true) ^ boxCount w true := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  have hcol : ∀ col : Fin P.L → Bool,
      ‖coloredWordOp P k κ baseCfg col w D * auxRowSectorProj P k κ SA SB B‖ ≤
        (∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
          (boxStepBound k (B.addConst w.length) false) ^ boxCount w false *
          (boxStepBound k (B.addConst w.length) true) ^ boxCount w true := by
    intro col
    induction w using List.reverseRecOn with
    | nil =>
      simp only [coloredWordOp_nil, List.length_nil, pow_zero, one_mul,
        Finset.univ_eq_empty, Finset.prod_empty, boxCount_nil, mul_one]
      exact norm_auxRowSectorProj_le P hdisj B
    | append_singleton u c ih =>
      conv_lhs => rw [coloredWordOp_concat]
      simp only [List.length_append, List.length_singleton]
      have hcomm : Commute (auxFilter P k κ (D c.inMat))
          (auxRowSectorProj P k κ SA SB (B.addConst u.length)) := by
        rw [auxRowSectorProj, LAppChangeOpsAux.auxTwistSectorProj_eq_prod]
        exact (((auxFilter_commute_sectorProj P _ true false _ SA).mul_right
          (auxFilter_commute_sectorProj P _ false false _ SA)).mul_right
          (auxFilter_commute_sectorProj P _ true false _ SB)).mul_right
          (auxFilter_commute_sectorProj P _ false false _ SB)
      have habs : auxRowSectorProj P k κ SA SB (B.addConst u.length) *
            (coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B) =
          coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B :=
        LAppChangeOpsAux.auxRowSectorProj_mul_coloredWordOp_eq (κ := κ) P baseCfg col u D B
      have hfac : coloredStepSum P k κ baseCfg col c * auxFilter P k κ (D c.inMat) *
            coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B =
          (coloredStepSum P k κ baseCfg col c *
              auxRowSectorProj P k κ SA SB (B.addConst u.length)) *
            auxFilter P k κ (D c.inMat) *
            (coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B) := by
        calc _ = coloredStepSum P k κ baseCfg col c *
                  (auxFilter P k κ (D c.inMat) *
                    (auxRowSectorProj P k κ SA SB (B.addConst u.length) *
                      (coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B))) := by
                rw [habs]; simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [← Matrix.mul_assoc (auxFilter P k κ (D c.inMat)), hcomm.eq]
                simp only [Matrix.mul_assoc]
      rw [hfac]
      have hstep := (norm_coloredStepSum_mul_auxRowSectorProj_le (k := k) (κ := κ) P hPB baseCfg col c
        (B.addConst u.length)).trans
        (boxStepBound_mono k (B.addConst_le_addConst (Nat.le_succ u.length)) c.box)
      have hmonoA := boxStepBound_mono k (B.addConst_le_addConst (Nat.le_succ u.length)) false
      have hmonoB := boxStepBound_mono k (B.addConst_le_addConst (Nat.le_succ u.length)) true
      have hih : ‖coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B‖ ≤
          (∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) *
            (boxStepBound k (B.addConst (u.length + 1)) false) ^ boxCount u false *
            (boxStepBound k (B.addConst (u.length + 1)) true) ^ boxCount u true := by
        refine ih.trans ?_
        have hp : 0 ≤ ∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖ :=
          Finset.prod_nonneg fun q _ => norm_nonneg _
        have hA0 := boxStepBound_nonneg k (B.addConst u.length) false
        have hB0 := boxStepBound_nonneg k (B.addConst u.length) true
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hmonoA _) hp)
          (pow_le_pow_left₀ hB0 hmonoB _) (pow_nonneg hB0 _)
          (mul_nonneg hp (pow_nonneg (hA0.trans hmonoA) _))
      have hprod_eq : ∏ q : Fin (u ++ [c]).length, ‖(D (u ++ [c])[q].inMat)ᵀ‖ =
          (∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) * ‖(D c.inMat)ᵀ‖ :=
        prod_fin_append_singleton (fun x : Change => ‖(D x.inMat)ᵀ‖) u c
      calc ‖(coloredStepSum P k κ baseCfg col c *
                auxRowSectorProj P k κ SA SB (B.addConst u.length)) *
              auxFilter P k κ (D c.inMat) *
              (coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B)‖
          ≤ ‖coloredStepSum P k κ baseCfg col c *
                auxRowSectorProj P k κ SA SB (B.addConst u.length)‖ *
              ‖auxFilter P k κ (D c.inMat)‖ *
              ‖coloredWordOp P k κ baseCfg col u D * auxRowSectorProj P k κ SA SB B‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ boxStepBound k (B.addConst (u.length + 1)) c.box * ‖(D c.inMat)ᵀ‖ *
              ((∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) *
                (boxStepBound k (B.addConst (u.length + 1)) false) ^ boxCount u false *
                (boxStepBound k (B.addConst (u.length + 1)) true) ^ boxCount u true) := by
            have hstep' : ‖coloredStepSum P k κ baseCfg col c *
                  auxRowSectorProj P k κ SA SB (B.addConst u.length)‖ ≤
                boxStepBound k (B.addConst (u.length + 1)) c.box := hstep
            have hD := norm_auxFilter_le (k := k) (κ := κ) P (D c.inMat)
            have hnn := boxStepBound_nonneg k (B.addConst (u.length + 1)) c.box
            exact mul_le_mul (mul_le_mul hstep' hD (norm_nonneg _) hnn)
              hih (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))
        _ = (∏ q : Fin (u ++ [c]).length, ‖(D (u ++ [c])[q].inMat)ᵀ‖) *
              (boxStepBound k (B.addConst (u.length + 1)) false) ^ boxCount (u ++ [c]) false *
              (boxStepBound k (B.addConst (u.length + 1)) true) ^ boxCount (u ++ [c]) true := by
            rw [hprod_eq, boxCount_concat, boxCount_concat]
            cases c.box <;> simp [pow_succ] <;> ring
  rw [← coloring_average P baseCfg w D, Matrix.smul_mul, Finset.sum_mul, norm_smul, norm_inv,
    norm_pow, Complex.norm_ofNat]
  calc ((2 : ℝ) ^ P.L)⁻¹ *
          ‖∑ col : Fin P.L → Bool, ((2 : ℂ) ^ w.length • coloredWordOp P k κ baseCfg col w D) *
            auxRowSectorProj P k κ SA SB B‖
      ≤ ((2 : ℝ) ^ P.L)⁻¹ *
          ∑ col : Fin P.L → Bool,
            (2 : ℝ) ^ w.length * ‖coloredWordOp P k κ baseCfg col w D * auxRowSectorProj P k κ SA SB B‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun col _ => ?_))
          (by positivity)
        rw [Matrix.smul_mul, norm_smul, norm_pow, Complex.norm_ofNat]
      _ ≤ ((2 : ℝ) ^ P.L)⁻¹ *
            ∑ _col : Fin P.L → Bool,
              (2 : ℝ) ^ w.length * ((∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
                (boxStepBound k (B.addConst w.length) false) ^ boxCount w false *
                (boxStepBound k (B.addConst w.length) true) ^ boxCount w true) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun col _ =>
            mul_le_mul_of_nonneg_left (hcol col) (by positivity))
          (by positivity)
      _ = (2 : ℝ) ^ w.length * (∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
            (boxStepBound k (B.addConst w.length) false) ^ boxCount w false *
            (boxStepBound k (B.addConst w.length) true) ^ boxCount w true := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hne : ((2 : ℝ) ^ P.L) ≠ 0 := by positivity
        field_simp

set_option maxHeartbeats 400000 in
/-- **Full-word two-sided norm bound (Fixed error `[X2]`, for `LAppFixedMiddle`):** for any valid
word `w` of even length `2l ≥ 2`, grouping the `l - 1` disjoint `(rev, fwd)` same-box transitions
gives `l - 1` factors of `(max a a' + |w|) / n`. -/
theorem norm_wordOpDistinct_mul_auxTwoSidedSectorProj_le (hPB : PortBound)
    (hPB2 : PortBoundTwoSided) (baseCfg : Fin P.L → SlotInsert k)
    {w : List Change} (hw : ValidWord w) (heven : Even w.length) (h2 : 2 ≤ w.length)
    (D : HiddenMat → CMatrix (TC.Dat k)) (a a' : ℕ) :
    ‖wordOpDistinct P k κ baseCfg w D *
        auxTwoSidedSectorProj P k κ (openSlots P baseCfg false) (openSlots P baseCfg true)
          (FreshBounds.uniform a) (FreshBounds.uniform a')‖ ≤
      (2 : ℝ) ^ w.length * (∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
        (1 + ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 + 1) *
        (((max a a' + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 - 1) := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  have hcomm_filter : ∀ (M : CMatrix (TC.Dat k)) (r₁ r₂ : ℕ),
      Commute (auxFilter P k κ M)
        (auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform r₁) (FreshBounds.uniform r₂)) :=
    fun M r₁ r₂ => by
      have h4 : ∀ (t : Bool) (B' : FreshBounds),
          Commute (auxFilter P k κ M) ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB t B') :=
        fun t B' => by
          rw [LAppChangeOpsAux.auxTwistSectorProj_eq_prod]
          exact (((auxFilter_commute_sectorProj P _ true t _ SA).mul_right
            (auxFilter_commute_sectorProj P _ false t _ SA)).mul_right
            (auxFilter_commute_sectorProj P _ true t _ SB)).mul_right
            (auxFilter_commute_sectorProj P _ false t _ SB)
      have hsp : auxTwoSidedSectorProj P k κ SA SB
            (FreshBounds.uniform r₁) (FreshBounds.uniform r₂) =
          ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB false (FreshBounds.uniform r₁)) *
            ((1 : CMatrix (Aux k)) ⊗ₖ twistSectorProj P k κ SA SB true (FreshBounds.uniform r₂)) := by
        simp [auxTwoSidedSectorProj, twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
      rw [hsp]; exact (h4 false _).mul_right (h4 true _)
  have hodd : ∀ (col : Fin P.L → Bool) (m : ℕ) (u : List Change),
      ValidWord u → u.length = 2 * m + 1 →
      ‖coloredWordOp P k κ baseCfg col u D *
          auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ ≤
        (∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) *
          (1 + ((a + u.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1) *
          (((max a a' + u.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ m := by
    intro col m
    induction m with
    | zero =>
      intro u hu hlen
      rcases u with _ | ⟨c₀, _ | _⟩ <;> simp at hlen
      have hword : coloredWordOp P k κ baseCfg col [c₀] D =
          coloredStepSum P k κ baseCfg col c₀ * auxFilter P k κ (D c₀.inMat) := by
        simpa [coloredWordOp_nil] using coloredWordOp_concat P baseCfg col [] c₀ D
      rw [hword, Matrix.mul_assoc, (hcomm_filter (D c₀.inMat) a a').eq, ← Matrix.mul_assoc]
      have hstep := norm_coloredStepSum_mul_auxTwoSidedSectorProj_le (κ := κ) P hPB baseCfg col c₀
        (FreshBounds.uniform a) (FreshBounds.uniform a')
      rw [boxStepBound_uniform] at hstep
      have hmono : 1 + (a : ℝ) / (2 : ℝ) ^ k ≤ 1 + ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        gcongr; exact_mod_cast Nat.le_succ a
      calc ‖coloredStepSum P k κ baseCfg col c₀ *
              auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') *
              auxFilter P k κ (D c₀.inMat)‖
          ≤ ‖coloredStepSum P k κ baseCfg col c₀ *
                auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ *
              ‖auxFilter P k κ (D c₀.inMat)‖ := norm_mul_le _ _
        _ ≤ (1 + ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) * ‖(D c₀.inMat)ᵀ‖ :=
            mul_le_mul (hstep.trans hmono) (norm_auxFilter_le P _) (norm_nonneg _) (by positivity)
        _ = (∏ q : Fin [c₀].length, ‖(D [c₀][q].inMat)ᵀ‖) *
              (1 + ((a + [c₀].length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (0 + 1) *
              (((max a a' + [c₀].length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ 0 := by simp [mul_comm]
    | succ m ih =>
      intro u hu hlen
      have hne1 : u ≠ [] := fun h => by subst h; simp at hlen
      set u1 := u.dropLast
      set c2 := u.getLast hne1
      have hsp1 : u1 ++ [c2] = u := List.dropLast_append_getLast hne1
      have hlen1 : u1.length = 2 * m + 2 := by rw [List.length_dropLast, hlen]; omega
      have hne2 : u1 ≠ [] := fun h => by rw [h] at hlen1; simp at hlen1
      set u0 := u1.dropLast
      set c1 := u1.getLast hne2
      have hsp2 : u0 ++ [c1] = u1 := List.dropLast_append_getLast hne2
      have hlen0 : u0.length = 2 * m + 1 := by rw [List.length_dropLast, hlen1]; omega
      have hsp : u0 ++ [c1, c2] = u := by
        rw [← hsp1, ← hsp2, List.append_assoc]; rfl
      rw [← hsp] at hu ⊢
      have hu1 : ValidWord (u0 ++ [c1]) := by
        have := (validWord_concat_iff (u0 ++ [c1]) c2).mp (by simpa [List.append_assoc] using hu)
        exact this.1
      have hu0 : ValidWord u0 := ((validWord_concat_iff u0 c1).mp hu1).1
      have hrf := validWord_rev_fwd_same_box hu (q := u0.length)
        (by simp) ⟨m, by omega⟩
      have hc1_eq : c1 = if c1.box then .revB else .revA := by
        have h1 : (u0 ++ [c1, c2])[u0.length] = c1 := by simp
        have hf : c1.isFwd = false := by simpa [h1] using hrf.1
        rcases hc1 : c1 with _ | _ | _ | _ <;> simp [hc1, Change.isFwd, Change.box] at hf ⊢
      have hc2_eq : c2 = if c1.box then .fwdB else .fwdA := by
        have h1 : (u0 ++ [c1, c2])[u0.length] = c1 := by simp
        have h2 : (u0 ++ [c1, c2])[u0.length + 1] = c2 := by simp
        have hf : c2.isFwd = true := by simpa [h2] using hrf.2.1
        have hbx : c1.box = c2.box := by simpa [h1, h2] using hrf.2.2
        rcases hc1 : c1 with _ | _ | _ | _ <;> rcases hc2 : c2 with _ | _ | _ | _ <;>
          simp [hc1, hc2, Change.isFwd, Change.box] at hf hbx ⊢
      have hword : coloredWordOp P k κ baseCfg col (u0 ++ [c1, c2]) D =
          (coloredStepSum P k κ baseCfg col c2 * auxFilter P k κ (D c2.inMat) *
            coloredStepSum P k κ baseCfg col c1) * auxFilter P k κ (D c1.inMat) *
            coloredWordOp P k κ baseCfg col u0 D := by
        have heq : u0 ++ [c1, c2] = (u0 ++ [c1]) ++ [c2] := by simp
        rw [heq, coloredWordOp_concat, coloredWordOp_concat]
        simp only [Matrix.mul_assoc]
      set r := u0.length
      have habs : auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform (a + r))
              (FreshBounds.uniform (a' + r)) *
            (coloredWordOp P k κ baseCfg col u0 D *
              auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')) =
          coloredWordOp P k κ baseCfg col u0 D *
            auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') := by
        have h := LAppChangeOpsAux.auxTwoSidedSectorProj_mul_coloredWordOp_eq (κ := κ) P baseCfg col u0 D
          (FreshBounds.uniform a) (FreshBounds.uniform a')
        simp only [FreshBounds.uniform_addConst] at h
        exact h
      have hfac : coloredWordOp P k κ baseCfg col (u0 ++ [c1, c2]) D *
            auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') =
          (coloredStepSum P k κ baseCfg col c2 * auxFilter P k κ (D c2.inMat) *
            coloredStepSum P k κ baseCfg col c1 *
            auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform (a + r))
              (FreshBounds.uniform (a' + r))) *
            auxFilter P k κ (D c1.inMat) *
            (coloredWordOp P k κ baseCfg col u0 D *
              auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')) := by
        rw [hword]
        calc _ = (coloredStepSum P k κ baseCfg col c2 * auxFilter P k κ (D c2.inMat) *
                    coloredStepSum P k κ baseCfg col c1) *
                  (auxFilter P k κ (D c1.inMat) *
                    (auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform (a + r))
                      (FreshBounds.uniform (a' + r)) *
                      (coloredWordOp P k κ baseCfg col u0 D *
                        auxTwoSidedSectorProj P k κ SA SB
                          (FreshBounds.uniform a) (FreshBounds.uniform a')))) := by
                rw [habs]; simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [← Matrix.mul_assoc (auxFilter P k κ (D c1.inMat)),
                  (hcomm_filter (D c1.inMat) (a + r) (a' + r)).eq]
                simp only [Matrix.mul_assoc]
      rw [hfac]
      have hpair := norm_coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_le (k := k) (κ := κ) P hPB hPB2 baseCfg col
        c1.box (D c2.inMat) (FreshBounds.uniform (a + r)) (FreshBounds.uniform (a' + r))
      rw [← hc1_eq, ← hc2_eq] at hpair
      have hpair_bd :
          ‖coloredStepSum P k κ baseCfg col c2 * auxFilter P k κ (D c2.inMat) *
              coloredStepSum P k κ baseCfg col c1 *
              auxTwoSidedSectorProj P k κ SA SB
                (FreshBounds.uniform (a + r)) (FreshBounds.uniform (a' + r))‖ ≤
            (1 + ((a + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) *
              (((max a a' + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) *
              ‖(D c2.inMat)ᵀ‖ := by
        refine hpair.trans ?_
        have hlen_eq : (u0 ++ [c1, c2]).length = r + 2 := by simp [r]
        have hp_eq : (FreshBounds.uniform (a + r)).pOf c1.box = a + r := by
          cases c1.box <;> rfl
        have hc_eq : (FreshBounds.uniform (a + r)).cOf c1.box = a + r := by
          cases c1.box <;> rfl
        have hc'_eq : (FreshBounds.uniform (a' + r)).cOf c1.box = a' + r := by
          cases c1.box <;> rfl
        rw [hp_eq, hc_eq, hc'_eq, hlen_eq]
        have hmax : max (a + r) (a' + r) = max a a' + r := by omega
        rw [hmax]
        have h1 : (a + r : ℕ) ≤ a + (r + 2) := by omega
        have h2 : max a a' + r ≤ max a a' + (r + 2) := by omega
        gcongr
      have hih : ‖coloredWordOp P k κ baseCfg col u0 D *
            auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ ≤
          (∏ q : Fin u0.length, ‖(D u0[q].inMat)ᵀ‖) *
            (1 + ((a + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1) *
            (((max a a' + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ m := by
        refine (ih u0 hu0 hlen0).trans ?_
        have h1 : u0.length ≤ (u0 ++ [c1, c2]).length := by simp
        have hprod_nn : 0 ≤ ∏ q : Fin u0.length, ‖(D u0[q].inMat)ᵀ‖ :=
          Finset.prod_nonneg fun q _ => norm_nonneg _
        gcongr
      have hprod_eq : ∏ q : Fin (u0 ++ [c1, c2]).length, ‖(D (u0 ++ [c1, c2])[q].inMat)ᵀ‖ =
          (∏ q : Fin u0.length, ‖(D u0[q].inMat)ᵀ‖) * ‖(D c1.inMat)ᵀ‖ * ‖(D c2.inMat)ᵀ‖ := by
        have heq : (∏ q : Fin (u0 ++ [c1, c2]).length, ‖(D (u0 ++ [c1, c2])[q].inMat)ᵀ‖) =
            ∏ q : Fin ((u0 ++ [c1]) ++ [c2]).length, ‖(D ((u0 ++ [c1]) ++ [c2])[q].inMat)ᵀ‖ :=
          Fintype.prod_equiv (finCongr (by simp)) _ _ (fun q => by simp [List.append_assoc])
        rw [heq, prod_fin_append_singleton (fun x : Change => ‖(D x.inMat)ᵀ‖),
          prod_fin_append_singleton (fun x : Change => ‖(D x.inMat)ᵀ‖)]
      calc ‖(coloredStepSum P k κ baseCfg col c2 * auxFilter P k κ (D c2.inMat) *
                coloredStepSum P k κ baseCfg col c1 *
                auxTwoSidedSectorProj P k κ SA SB
                  (FreshBounds.uniform (a + r)) (FreshBounds.uniform (a' + r))) *
              auxFilter P k κ (D c1.inMat) *
              (coloredWordOp P k κ baseCfg col u0 D *
                auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a'))‖
          ≤ ‖coloredStepSum P k κ baseCfg col c2 * auxFilter P k κ (D c2.inMat) *
                coloredStepSum P k κ baseCfg col c1 *
                auxTwoSidedSectorProj P k κ SA SB
                  (FreshBounds.uniform (a + r)) (FreshBounds.uniform (a' + r))‖ *
              ‖auxFilter P k κ (D c1.inMat)‖ *
              ‖coloredWordOp P k κ baseCfg col u0 D *
                auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ((1 + ((a + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) *
                (((max a a' + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) *
                ‖(D c2.inMat)ᵀ‖) *
              ‖(D c1.inMat)ᵀ‖ *
              ((∏ q : Fin u0.length, ‖(D u0[q].inMat)ᵀ‖) *
                (1 + ((a + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1) *
                (((max a a' + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ m) := by
            have hD1 := norm_auxFilter_le (k := k) (κ := κ) P (D c1.inMat)
            exact mul_le_mul (mul_le_mul hpair_bd hD1 (norm_nonneg _) (by positivity))
              hih (norm_nonneg _) (by positivity)
        _ = (∏ q : Fin (u0 ++ [c1, c2]).length, ‖(D (u0 ++ [c1, c2])[q].inMat)ᵀ‖) *
              (1 + ((a + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1 + 1) *
              (((max a a' + (u0 ++ [c1, c2]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1) := by
            rw [hprod_eq, pow_succ, pow_succ]; ring
  have hcol : ∀ col : Fin P.L → Bool,
      ‖coloredWordOp P k κ baseCfg col w D *
          auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ ≤
        (∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
          (1 + ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 + 1) *
          (((max a a' + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 - 1) := by
    intro col
    have hne : w ≠ [] := fun h => by subst h; simp at h2
    set u := w.dropLast
    set c_last := w.getLast hne
    have hsp : u ++ [c_last] = w := List.dropLast_append_getLast hne
    rcases heven with ⟨l, hl⟩
    set m := l - 1
    have hulen : u.length = 2 * m + 1 := by rw [List.length_dropLast]; omega
    have hu : ValidWord u := ((validWord_concat_iff u c_last).mp (hsp ▸ hw)).1
    rw [← hsp, coloredWordOp_concat]
    have habs : auxTwoSidedSectorProj P k κ SA SB
          (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length)) *
        (coloredWordOp P k κ baseCfg col u D *
          auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')) =
      coloredWordOp P k κ baseCfg col u D *
        auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') := by
      have h := LAppChangeOpsAux.auxTwoSidedSectorProj_mul_coloredWordOp_eq (k := k) (κ := κ) P
        baseCfg col u D (FreshBounds.uniform a) (FreshBounds.uniform a')
      simp only [FreshBounds.uniform_addConst] at h
      exact h
    have hfac : coloredStepSum P k κ baseCfg col c_last * auxFilter P k κ (D c_last.inMat) *
          coloredWordOp P k κ baseCfg col u D *
          auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') =
        (coloredStepSum P k κ baseCfg col c_last *
            auxTwoSidedSectorProj P k κ SA SB
              (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length))) *
          auxFilter P k κ (D c_last.inMat) *
          (coloredWordOp P k κ baseCfg col u D *
            auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')) := by
      calc _ = coloredStepSum P k κ baseCfg col c_last *
                (auxFilter P k κ (D c_last.inMat) *
                  (auxTwoSidedSectorProj P k κ SA SB
                    (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length)) *
                    (coloredWordOp P k κ baseCfg col u D *
                      auxTwoSidedSectorProj P k κ SA SB
                        (FreshBounds.uniform a) (FreshBounds.uniform a')))) := by
              rw [habs]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [← Matrix.mul_assoc (auxFilter P k κ (D c_last.inMat)),
                (hcomm_filter (D c_last.inMat) _ _).eq]
              simp only [Matrix.mul_assoc]
    rw [hfac]
    have hstep : ‖coloredStepSum P k κ baseCfg col c_last *
          auxTwoSidedSectorProj P k κ SA SB
            (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length))‖ ≤
        1 + ((a + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      refine (norm_coloredStepSum_mul_auxTwoSidedSectorProj_le (k := k) (κ := κ) P hPB baseCfg col
        c_last (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length))).trans ?_
      rw [boxStepBound_uniform]
      have : a + u.length ≤ a + (u ++ [c_last]).length := by simp
      gcongr
    have hih : ‖coloredWordOp P k κ baseCfg col u D *
          auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ ≤
        (∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) *
          (1 + ((a + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1) *
          (((max a a' + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ m := by
      refine (hodd col m u hu hulen).trans ?_
      have : u.length ≤ (u ++ [c_last]).length := by simp
      have hprod_nn : 0 ≤ ∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖ :=
        Finset.prod_nonneg fun q _ => norm_nonneg _
      gcongr
    have hprod_eq : ∏ q : Fin (u ++ [c_last]).length, ‖(D (u ++ [c_last])[q].inMat)ᵀ‖ =
        (∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) * ‖(D c_last.inMat)ᵀ‖ :=
      prod_fin_append_singleton (fun x : Change => ‖(D x.inMat)ᵀ‖) u c_last
    have hexp1 : (u ++ [c_last]).length / 2 + 1 = m + 1 + 1 := by simp [hulen]; omega
    have hexp2 : (u ++ [c_last]).length / 2 - 1 = m := by simp [hulen]; omega
    calc ‖(coloredStepSum P k κ baseCfg col c_last *
              auxTwoSidedSectorProj P k κ SA SB
                (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length))) *
            auxFilter P k κ (D c_last.inMat) *
            (coloredWordOp P k κ baseCfg col u D *
              auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a'))‖
        ≤ ‖coloredStepSum P k κ baseCfg col c_last *
              auxTwoSidedSectorProj P k κ SA SB
                (FreshBounds.uniform (a + u.length)) (FreshBounds.uniform (a' + u.length))‖ *
            ‖auxFilter P k κ (D c_last.inMat)‖ *
            ‖coloredWordOp P k κ baseCfg col u D *
              auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 + ((a + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) * ‖(D c_last.inMat)ᵀ‖ *
            ((∏ q : Fin u.length, ‖(D u[q].inMat)ᵀ‖) *
              (1 + ((a + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (m + 1) *
              (((max a a' + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ m) := by
          have hD := norm_auxFilter_le (k := k) (κ := κ) P (D c_last.inMat)
          exact mul_le_mul (mul_le_mul hstep hD (norm_nonneg _) (by positivity))
            hih (norm_nonneg _) (by positivity)
      _ = (∏ q : Fin (u ++ [c_last]).length, ‖(D (u ++ [c_last])[q].inMat)ᵀ‖) *
            (1 + ((a + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ ((u ++ [c_last]).length / 2 + 1) *
            (((max a a' + (u ++ [c_last]).length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ ((u ++ [c_last]).length / 2 - 1) := by
          rw [hprod_eq, hexp1, hexp2, pow_succ]; ring
  rw [← coloring_average P baseCfg w D, Matrix.smul_mul, Finset.sum_mul, norm_smul, norm_inv,
    norm_pow, Complex.norm_ofNat]
  calc ((2 : ℝ) ^ P.L)⁻¹ *
          ‖∑ col : Fin P.L → Bool, ((2 : ℂ) ^ w.length • coloredWordOp P k κ baseCfg col w D) *
            auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖
      ≤ ((2 : ℝ) ^ P.L)⁻¹ *
          ∑ col : Fin P.L → Bool,
            (2 : ℝ) ^ w.length * ‖coloredWordOp P k κ baseCfg col w D *
              auxTwoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a')‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun col _ => ?_))
          (by positivity)
        rw [Matrix.smul_mul, norm_smul, norm_pow, Complex.norm_ofNat]
      _ ≤ ((2 : ℝ) ^ P.L)⁻¹ *
            ∑ _col : Fin P.L → Bool,
              (2 : ℝ) ^ w.length * ((∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
                (1 + ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 + 1) *
                (((max a a' + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 - 1)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun col _ =>
            mul_le_mul_of_nonneg_left (hcol col) (by positivity))
          (by positivity)
      _ = (2 : ℝ) ^ w.length * (∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖) *
            (1 + ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 + 1) *
            (((max a a' + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (w.length / 2 - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hne : ((2 : ℝ) ^ P.L) ≠ 0 := by positivity
        field_simp

/-- **Pointwise splitting bound for `closedTermIntegrand`** (shared by `LAppLongTerms` and
`LAppFixedMiddle`): splitting `v₂ = liftEnv G *ᵥ v₂ + (1 - liftEnv G) *ᵥ v₂` bounds the closed
integrand by the typical-sector norm plus the crude norm against the atypical component. -/
theorem norm_closedTermIntegrand_le (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (θ : LC.Theta1 k κ) (θ_row : HiddenMat × κ → ℝ) (G : CMatrix (LowEnv P k κ)) :
    ‖closedTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row‖ ≤
      (2 : ℝ) ^ k * 2 *
        (‖wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row) *
            ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
          Real.sqrt (∑ ω, ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ω‖ ^ 2) *
          Real.sqrt (∑ ω, ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ) ω‖ ^ 2) +
        ‖wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row)‖ *
          Real.sqrt (∑ ω, ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ω‖ ^ 2) *
          Real.sqrt (∑ ω, ‖((1 - liftEnv P k κ G) *ᵥ
            (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)) ω‖ ^ 2)) := by
  set v₁ := basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ
  set v₂ := basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ
  set W := wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row)
  set FY := auxFilter P k κ (rowFiltersOf θ.1 θ_row .Y)
  have hsplit : v₂ = liftEnv P k κ G *ᵥ v₂ + (1 - liftEnv P k κ G) *ᵥ v₂ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  unfold closedTermIntegrand
  change ‖star v₁ ⬝ᵥ (liftFREnv P k κ (rearrange (FY * W)) *ᵥ v₂)‖ ≤ _
  conv_lhs => rw [hsplit, Matrix.mulVec_add, dotProduct_add]
  have htyp_eq : liftFREnv P k κ (rearrange (FY * W)) *ᵥ (liftEnv P k κ G *ᵥ v₂) =
      liftFREnv P k κ (rearrange (FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)))) *ᵥ v₂ := by
    rw [Matrix.mulVec_mulVec, ← liftFREnv_one_kron P G, ← liftFREnv_mul,
      ← rearrange_mul_one_kron, Matrix.mul_assoc]
  rw [htyp_eq]
  have h1 : ‖liftFREnv P k κ (rearrange (FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G))))‖ ≤
      (2 : ℝ) ^ k * 2 * ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ := by
    calc ‖liftFREnv P k κ (rearrange (FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G))))‖
        ≤ ‖rearrange (FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)))‖ := norm_liftFREnv_le P _
      _ ≤ (2 : ℝ) ^ k * ‖FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G))‖ := norm_rearranged_le _
      _ ≤ (2 : ℝ) ^ k * (‖FY‖ * ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ k * (2 * ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖) := by
          have := norm_auxFilter_rowFiltersOf_le P θ.1 θ_row .Y
          gcongr
      _ = (2 : ℝ) ^ k * 2 * ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ := by ring
  have h2 : ‖liftFREnv P k κ (rearrange (FY * W))‖ ≤ (2 : ℝ) ^ k * 2 * ‖W‖ := by
    calc ‖liftFREnv P k κ (rearrange (FY * W))‖
        ≤ ‖rearrange (FY * W)‖ := norm_liftFREnv_le P _
      _ ≤ (2 : ℝ) ^ k * ‖FY * W‖ := norm_rearranged_le _
      _ ≤ (2 : ℝ) ^ k * (‖FY‖ * ‖W‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ k * (2 * ‖W‖) := by
          have := norm_auxFilter_rowFiltersOf_le P θ.1 θ_row .Y
          gcongr
      _ = (2 : ℝ) ^ k * 2 * ‖W‖ := by ring
  calc ‖star v₁ ⬝ᵥ (liftFREnv P k κ (rearrange (FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)))) *ᵥ v₂) +
          star v₁ ⬝ᵥ (liftFREnv P k κ (rearrange (FY * W)) *ᵥ ((1 - liftEnv P k κ G) *ᵥ v₂))‖
      ≤ ‖star v₁ ⬝ᵥ (liftFREnv P k κ (rearrange (FY * (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)))) *ᵥ v₂)‖ +
          ‖star v₁ ⬝ᵥ (liftFREnv P k κ (rearrange (FY * W)) *ᵥ ((1 - liftEnv P k κ G) *ᵥ v₂))‖ :=
        norm_add_le _ _
    _ ≤ (2 : ℝ) ^ k * 2 * ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
          Real.sqrt (∑ ω, ‖v₁ ω‖ ^ 2) * Real.sqrt (∑ ω, ‖v₂ ω‖ ^ 2) +
        (2 : ℝ) ^ k * 2 * ‖W‖ *
          Real.sqrt (∑ ω, ‖v₁ ω‖ ^ 2) * Real.sqrt (∑ ω, ‖((1 - liftEnv P k κ G) *ᵥ v₂) ω‖ ^ 2) :=
        add_le_add
          ((LAppChangeOpsAux.norm_star_dot_mulVec_le _ v₁ v₂).trans (by gcongr))
          ((LAppChangeOpsAux.norm_star_dot_mulVec_le _ v₁ _).trans (by gcongr))
    _ = _ := by ring

/-- **Pointwise splitting bound for `openTermIntegrand`** (shared by `LAppLongTerms` and
`LAppFixedMiddle`): summing the six free indices costs `(2^k)^6 = n^6` times the typical-sector
norm plus the crude norm against the atypical component. -/
theorem norm_openTermIntegrand_le (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (θ : LC.Theta1 k κ) (θ_row : HiddenMat × κ → ℝ) (G : CMatrix (LowEnv P k κ)) :
    ‖openTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row‖ ≤
      ((2 : ℝ) ^ k) ^ 6 *
        (‖wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row) *
            ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
          Real.sqrt (∑ ω, ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ω‖ ^ 2) *
          Real.sqrt (∑ ω, ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ) ω‖ ^ 2) +
        ‖wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row)‖ *
          Real.sqrt (∑ ω, ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ω‖ ^ 2) *
          Real.sqrt (∑ ω, ‖((1 - liftEnv P k κ G) *ᵥ
            (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)) ω‖ ^ 2)) := by
  set v₁ := basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ
  set v₂ := basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ
  set W := wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row)
  set B := ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
      Real.sqrt (∑ ω, ‖v₁ ω‖ ^ 2) * Real.sqrt (∑ ω, ‖v₂ ω‖ ^ 2) +
    ‖W‖ * Real.sqrt (∑ ω, ‖v₁ ω‖ ^ 2) *
      Real.sqrt (∑ ω, ‖((1 - liftEnv P k κ G) *ᵥ v₂) ω‖ ^ 2)
  have hterm : ∀ a i g j p₁ p₂ : TC.Dat k,
      ‖star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂) * θ.Y g i *
        (star v₁ ⬝ᵥ (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          liftEnv P k κ (auxBlock W (p₁, p₂) (a, j))) *ᵥ v₂))‖ ≤ B := by
    intro a i g j p₁ p₂
    have hb : ‖star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂)‖ ≤ 1 := by
      rw [norm_star]
      exact LAppChangeOpsAux.norm_entry_le_one_of_unitary (hiddenMatOf θ.1 (pendingMat w))
        (.inl p₁) (.inl p₂)
    have hY : ‖θ.Y g i‖ ≤ 1 := by
      simpa [LC.Theta1.Y, LC.Theta1.Yh, TC.block] using
        LAppChangeOpsAux.norm_entry_le_one_of_unitary θ.Yh (.inl g) (.inl i)
    have hout : ‖(psiRegs P k κ).op1 .out (Matrix.single g a 1)‖ ≤ 1 :=
      LAppChangeOpsAux.norm_op1_single_le_one ((psiRegs P k κ).lawful .out) g a
    have href : ‖(psiRegs P k κ).op1 .ref (Matrix.single j i 1)‖ ≤ 1 :=
      LAppChangeOpsAux.norm_op1_single_le_one ((psiRegs P k κ).lawful .ref) j i
    have hsplit : v₂ = liftEnv P k κ G *ᵥ v₂ + (1 - liftEnv P k κ G) *ᵥ v₂ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have hdot : ‖star v₁ ⬝ᵥ (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        liftEnv P k κ (auxBlock W (p₁, p₂) (a, j))) *ᵥ v₂)‖ ≤ B := by
      conv_lhs => rw [hsplit, Matrix.mulVec_add, dotProduct_add]
      have htyp : ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ (auxBlock W (p₁, p₂) (a, j))) *ᵥ (liftEnv P k κ G *ᵥ v₂) =
          ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ (auxBlock (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) (p₁, p₂) (a, j))) *ᵥ v₂ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← liftEnv_mul, ← auxBlock_mul_one_kron]
      rw [htyp]
      have h1 : ‖(psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ (auxBlock (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) (p₁, p₂) (a, j))‖ ≤
          ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ := by
        calc _ ≤ ‖(psiRegs P k κ).op1 .out (Matrix.single g a 1)‖ *
                ‖(psiRegs P k κ).op1 .ref (Matrix.single j i 1)‖ *
                ‖liftEnv P k κ (auxBlock (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) (p₁, p₂) (a, j))‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * 1 * ‖auxBlock (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) (p₁, p₂) (a, j)‖ := by
              have := norm_liftEnv_le P (auxBlock (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) (p₁, p₂) (a, j))
              gcongr
          _ ≤ ‖W * ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ := by
              simpa using norm_auxBlock_le _ (p₁, p₂) (a, j)
      have h2 : ‖(psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ (auxBlock W (p₁, p₂) (a, j))‖ ≤ ‖W‖ := by
        calc _ ≤ ‖(psiRegs P k κ).op1 .out (Matrix.single g a 1)‖ *
                ‖(psiRegs P k κ).op1 .ref (Matrix.single j i 1)‖ *
                ‖liftEnv P k κ (auxBlock W (p₁, p₂) (a, j))‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * 1 * ‖auxBlock W (p₁, p₂) (a, j)‖ := by
              have := norm_liftEnv_le P (auxBlock W (p₁, p₂) (a, j))
              gcongr
          _ ≤ ‖W‖ := by simpa using norm_auxBlock_le _ (p₁, p₂) (a, j)
      exact (norm_add_le _ _).trans (add_le_add
        ((LAppChangeOpsAux.norm_star_dot_mulVec_le _ v₁ v₂).trans (by gcongr))
        ((LAppChangeOpsAux.norm_star_dot_mulVec_le _ v₁ _).trans (by gcongr)))
    rw [norm_mul, norm_mul]
    calc ‖star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂)‖ * ‖θ.Y g i‖ *
            ‖star v₁ ⬝ᵥ _‖
        ≤ 1 * 1 * B := by gcongr
      _ = B := by ring
  unfold openTermIntegrand
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  calc ‖∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, _‖
      ≤ ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ _ =>
                    hterm a i g j p₁ p₂))))))
    _ = ((2 : ℝ) ^ k) ^ 6 * B := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

end Norms

/-! ### Box freshness and exceptional-mass bridges (`LAppExceptional`) -/

section ExceptionalBridge

open scoped ComplexOrder MatrixOrder

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace LAppChangeOpsAux

private theorem pathProj_le_one {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path) :
    S.pathProj x ≤ (1 : CMatrix (Fin D)) := by
  rw [Matrix.le_iff]
  have heq : (1 : CMatrix (Fin D)) - S.pathProj x =
      Matrix.diagonal fun i : Fin D => if S.path i = some x then (0 : ℂ) else 1 := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, S.pathProj_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hp : S.path i = some x <;> simp [hp]
    · simp [h]
  rw [heq]
  exact Matrix.PosSemidef.diagonal fun i => by split_ifs <;> simp

private theorem scaled_pathProj_le_one {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) : ℂ) • S.pathProj x ≤ ((b : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
  have h1 : ((a : ℝ) : ℂ) • S.pathProj x ≤ ((a : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
    rw [Matrix.le_iff, ← smul_sub]
    have hpsd := Matrix.le_iff.mp (pathProj_le_one S x)
    exact hpsd.smul (Complex.zero_le_real.mpr ha)
  have h2 : ((a : ℝ) : ℂ) • (1 : CMatrix (Fin D)) ≤ ((b : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hab))
  exact h1.trans h2

private theorem isFresh_mono {D : ℕ} {Lab W : Type*} [Fintype Lab] [Fintype W] [DecidableEq Lab]
    {K : Lab → CMatrix (Fin D)} {f : TC.Lens Lab W} {w₁ w₂ : ℝ} (hle : w₁ ≤ w₂)
    (h : IsFresh K f w₁) : IsFresh K f w₂ := by
  obtain ⟨M, hM, hE⟩ := h
  refine ⟨M, hM.trans ?_, hE⟩
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hle))

private theorem path0RotLow_mul_conjTranspose {k D : ℕ} (S : TC.Sectors k D)
    (T : LC.Pair (TC.Dat k)) :
    path0RotLow S T * (path0RotLow S T)ᴴ = 1 := by
  have h1 : (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (T.get h : CMatrix (TC.Dat k))) *
      (∑ h' : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
      (T.get h' : CMatrix (TC.Dat k)))ᴴ = S.pathProj .zero := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    calc ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            (T.get h : CMatrix (TC.Dat k)) *
          ∑ h' : Fin 2, (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
            (T.get h' : CMatrix (TC.Dat k)))ᴴ
        = ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single h]
          · rw [S.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
              star_one, S.coreOp_mul_coreOp, Matrix.single_mul_single_same,
              Matrix.single_mul_single_same, mul_one]
            have hu : (T.get h : CMatrix (TC.Dat k)) * (T.get h : CMatrix (TC.Dat k))ᴴ = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (T.get h).2
            rw [hu]
          · intro h' _ hh'
            rw [S.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
              star_one, S.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne (h := hh'.symm),
              S.coreOp_zero_mid]
          · intro hh; exact absurd (Finset.mem_univ h) hh
      _ = S.pathProj .zero := by
          have hsum_mid : ∀ (s : Finset (Fin 2)) (f : Fin 2 → CMatrix (Fin 2)),
              ∑ h ∈ s, S.coreOp (Matrix.single .zero .zero 1) (f h) 1 =
                S.coreOp (Matrix.single .zero .zero 1) (∑ h ∈ s, f h) 1 := fun s f =>
            (map_sum (AddMonoidHom.mk' (fun Q => S.coreOp (Matrix.single .zero .zero 1) Q 1)
              (fun Q Q' => S.coreOp_add_mid _ Q Q' 1)) f s).symm
          rw [hsum_mid, Matrix.sum_single_one]; rfl
  have horth1 : (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (T.get h : CMatrix (TC.Dat k))) * (1 - S.pathProj .zero) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Matrix.mul_sub, Matrix.mul_one, TC.Sectors.pathProj, S.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, mul_one, mul_one, mul_one, sub_self]
  have horth2 : (1 - S.pathProj .zero) *
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (T.get h : CMatrix (TC.Dat k)))ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose horth1
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      S.conjTranspose_pathProj, Matrix.conjTranspose_zero] using this
  have h1p_h : (1 - S.pathProj .zero)ᴴ = 1 - S.pathProj .zero := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, S.conjTranspose_pathProj]
  have hpp : (1 - S.pathProj .zero) * (1 - S.pathProj .zero)ᴴ = 1 - S.pathProj .zero := by
    rw [h1p_h, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, S.pathProj_mul_pathProj_self]
    abel
  unfold path0RotLow
  rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    h1, hpp, horth2, h1p_h, horth1, add_zero, zero_add, add_sub_cancel]

private theorem corrLow_mul_conjTranspose {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) :
    corrLow S π θ * (corrLow S π θ)ᴴ = 1 := by
  set c := LC.orderCtrl π
  set A : CMatrix (Fin 2) := Matrix.single c c 1
  set R : CMatrix (Fin D) := path0RotLow S (retPairLow π θ)
  have hAh : Aᴴ = A := by simp [A, Matrix.conjTranspose_single]
  have hAA : A * A = A := by simp [A, Matrix.single_mul_single_same]
  have h1A_h : (1 - A)ᴴ = 1 - A := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hAh]
  have h1A_sq : (1 - A) * (1 - A) = 1 - A := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hAA]; abel
  have hA1A : A * (1 - A) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hAA, sub_self]
  have h1AA : (1 - A) * A = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hAA, sub_self]
  unfold corrLow
  change ((A ⊗ₖ R + (1 - A) ⊗ₖ 1) ⊗ₖ 1) * ((A ⊗ₖ R + (1 - A) ⊗ₖ 1) ⊗ₖ 1)ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, hAh, h1A_h, Matrix.conjTranspose_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hAA, h1A_sq, hA1A, h1AA, path0RotLow_mul_conjTranspose, Matrix.mul_one,
    Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero, zero_add,
    Matrix.mul_one, ← Matrix.add_kronecker, add_sub_cancel,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private theorem outRefOp_commute_lift_one_kron {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (G : CMatrix (LowEnv P k κ)) :
    LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O *
        LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ G) =
      LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ G) *
        LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O := by
  ext ⟨⟨o', z'⟩, r', e'⟩ ⟨⟨o, z⟩, r, e⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((o, z), r, e')]
  · rw [Finset.sum_eq_single ((o', z'), r', e)]
    · simp only [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ↓reduceIte, one_mul]
      split_ifs <;> ring
    · intro ⟨⟨o1, z1⟩, r1, e1⟩ _ hne
      simp only [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      split_ifs with h1 h2 h3
      · exact absurd (Prod.ext h1.symm (Prod.ext h2.symm h3.2)) hne
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ⟨⟨o1, z1⟩, r1, e1⟩ _ hne
    simp only [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs with h1 h2 h3
    · exact absurd (Prod.ext h2 (Prod.ext h3 h1.2.symm)) hne
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem finalExp_one_sub_prod4_le {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) {G₁ G₂ G₃ G₄ : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (h1h : G₁.IsHermitian) (h1p : G₁ * G₁ = G₁)
    (h2h : G₂.IsHermitian) (h2p : G₂ * G₂ = G₂)
    (h3h : G₃.IsHermitian) (h3p : G₃ * G₃ = G₃)
    (h4h : G₄.IsHermitian) (h4p : G₄ * G₄ = G₄)
    (h12 : Commute G₁ G₂) (h13 : Commute G₁ G₃) (h14 : Commute G₁ G₄)
    (h23 : Commute G₂ G₃) (h24 : Commute G₂ G₄) (h34 : Commute G₃ G₄) :
    finalExp P VA VB ψ (1 - G₁ * G₂ * G₃ * G₄) ≤
      finalExp P VA VB ψ (1 - G₁) + finalExp P VA VB ψ (1 - G₂) +
      finalExp P VA VB ψ (1 - G₃) + finalExp P VA VB ψ (1 - G₄) := by
  have h12h : (G₁ * G₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h2h.eq, h1h.eq, h12.symm.eq]
  have h12p : (G₁ * G₂) * (G₁ * G₂) = G₁ * G₂ := by
    calc G₁ * G₂ * (G₁ * G₂) = G₁ * (G₂ * G₁) * G₂ := by simp only [Matrix.mul_assoc]
      _ = (G₁ * G₁) * (G₂ * G₂) := by rw [h12.symm.eq]; simp only [Matrix.mul_assoc]
      _ = G₁ * G₂ := by rw [h1p, h2p]
  have h123h : (G₁ * G₂ * G₃).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h3h.eq, h12h.eq,
      (h13.mul_left h23).symm.eq]
  have h123p : (G₁ * G₂ * G₃) * (G₁ * G₂ * G₃) = G₁ * G₂ * G₃ := by
    calc (G₁ * G₂) * G₃ * ((G₁ * G₂) * G₃)
        = (G₁ * G₂) * (G₃ * (G₁ * G₂)) * G₃ := by simp only [Matrix.mul_assoc]
      _ = ((G₁ * G₂) * (G₁ * G₂)) * (G₃ * G₃) := by
          rw [(h13.mul_left h23).symm.eq]; simp only [Matrix.mul_assoc]
      _ = G₁ * G₂ * G₃ := by rw [h12p, h3p]
  have s1 := finalExp_one_sub_mul_le P VA VB ψ h123h h123p h4h h4p
    ((h14.mul_left h24).mul_left h34)
  have s2 := finalExp_one_sub_mul_le P VA VB ψ h12h h12p h3h h3p (h13.mul_left h23)
  have s3 := finalExp_one_sub_mul_le P VA VB ψ h1h h1p h2h h2p h12
  linarith

end LAppChangeOpsAux

/-- Box `A` of `LCFamily1` has fresh `C`-output halves with weight `pA / 2^k` (`[L7]`). -/
theorem boxA1_tagCOut_isFresh (S : TC.Sectors k D) {pA ηA : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) :
    IsFresh (TC.krausOf (LC.boxA1 S pA ηA θ).iso) tagCOutLens (pA / (2 : ℝ) ^ k) := by
  refine ⟨((((1 - ηA) * 1 * pA / (2 ^ k : ℝ) : ℝ) : ℂ) • S.pathProj .one), ?_, fun E => ?_⟩
  · refine LAppChangeOpsAux.scaled_pathProj_le_one S .one (by
      have := hpA.1; have := hηA.2; positivity) ?_
    have h1 : 1 - ηA ≤ 1 := by linarith [hηA.1]
    have hp : 0 ≤ pA := hpA.1
    have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith) hn.le
  · rw [TC.EnvBox.krausOf_iso, labelEffect]
    exact box1_tagCOut_effect S hpA.1 hηA.2 zero_le_one θ.Xh θ.Zh θ.UA E

/-- Box `A` of `LCFamily1` has fresh `P`-output halves with weight `1 / 2^k` (`[L7]`). -/
theorem boxA1_tagPOut_isFresh (S : TC.Sectors k D) (pA : ℝ) {ηA : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) :
    IsFresh (TC.krausOf (LC.boxA1 S pA ηA θ).iso) tagPOutLens (1 / (2 : ℝ) ^ k) := by
  refine ⟨((((1 - ηA) * 1 / (2 ^ k : ℝ) : ℝ) : ℂ) • S.pathProj .zero), ?_, fun E => ?_⟩
  · refine LAppChangeOpsAux.scaled_pathProj_le_one S .zero (by
      have := hηA.2; positivity) ?_
    have h1 : 1 - ηA ≤ 1 := by linarith [hηA.1]
    have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  · rw [TC.EnvBox.krausOf_iso, labelEffect]
    exact box1_tagPOut_effect S pA hηA.2 zero_le_one θ.Xh θ.Zh θ.UA E

/-- Box `B` of `LCFamily1` has fresh `C`-output halves with weight `(r * pB) / 2^k` (`[L7]`). -/
theorem boxB1_tagCOut_isFresh (S : TC.Sectors k D) {pB ηB r : ℝ}
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) :
    IsFresh (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) tagCOutLens (r * pB / (2 : ℝ) ^ k) := by
  refine ⟨((((1 - ηB) * r * pB / (2 ^ k : ℝ) : ℝ) : ℂ) • S.pathProj .one), ?_, fun E => ?_⟩
  · refine LAppChangeOpsAux.scaled_pathProj_le_one S .one (by
      have := hpB.1; have := hηB.2; have := hr.1; positivity) ?_
    have h1 : 1 - ηB ≤ 1 := by linarith [hηB.1]
    have hrb : 0 ≤ r * pB := mul_nonneg hr.1 hpB.1
    have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith) hn.le
  · rw [TC.EnvBox.krausOf_iso, labelEffect]
    exact box1_tagCOut_effect S hpB.1 hηB.2 hr.1 θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB E

/-- Box `B` of `LCFamily1` has fresh `P`-output halves with weight `r / 2^k` (`[L7]`). -/
theorem boxB1_tagPOut_isFresh (S : TC.Sectors k D) (pB : ℝ) {ηB r : ℝ}
    (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) :
    IsFresh (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) tagPOutLens (r / (2 : ℝ) ^ k) := by
  refine ⟨((((1 - ηB) * r / (2 ^ k : ℝ) : ℝ) : ℂ) • S.pathProj .zero), ?_, fun E => ?_⟩
  · refine LAppChangeOpsAux.scaled_pathProj_le_one S .zero (by
      have := hηB.2; have := hr.1; positivity) ?_
    have h1 : 1 - ηB ≤ 1 := by linarith [hηB.1]
    have hr0 : 0 ≤ r := hr.1
    have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith) hn.le
  · rw [TC.EnvBox.krausOf_iso, labelEffect]
    exact box1_tagPOut_effect S pB hηB.2 hr.1 θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB E

/-- Weighted version of `LAppExceptional.rowP_tail`: for any fresh list with `|sites| * z ≤ M`
and `n² ≤ M` (covering box `B`'s `P`-list with activation weight `z = r` and `M = ⌈c N⌉`), the
first row (column) exceeds `Cr * M / n` on mass at most `(1/2)^(Cr * n + 1)`. -/
theorem weighted_row_tail {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W] [DecidableEq W]
    (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {n M : ℕ}
    (hn : Fintype.card W = n) {z : ℝ} (hz : 0 ≤ z) (sites : Finset (Fin P.L))
    (hfresh : ∀ s ∈ sites,
      IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (z / n))
    (hmz : (sites.card : ℝ) * z ≤ (M : ℝ)) (hnm : n ^ 2 ≤ M) (t : Bool) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - (slotFamily R g hg).sectorProj t (Cr * M / n) sites) ≤
      (1 / 2 : ℝ) ^ (Cr * n + 1) * ∑ x, ‖ψ x‖ ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    haveI : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    have hN0 : (slotFamily R g hg).Nsym t (Cr * M / 0 + 1) sites = 0 := by
      rw [SiteFamily.Nsym_def]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hcard : T.card = 1 := by simpa using (Finset.mem_powersetCard.mp hT).2
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      ext q' q
      have hnone : ((slotFamily R g hg).lensOn T).get q = none :=
        ((slotFamily R g hg).lensOn_get_eq_none_iff).mpr ⟨s, hs, by
          cases h : ((slotFamily R g hg).lens s).get q with
          | none => rfl
          | some w => exact isEmptyElim w⟩
      rw [SiteFamily.symProjAt, TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hnone]; rfl
    have hP1 : (slotFamily R g hg).sectorProj t (Cr * M / 0) sites = 1 := by
      rw [SiteFamily.sectorProj_def, hN0]
      exact LAppChangeOpsAux.nullProj_eq_of_isHermitian_idem Matrix.isHermitian_zero
        Matrix.isHermitian_one (Matrix.mul_one _) (fun v => by simp)
    rw [hP1, sub_self, finalExp]
    simp only [show LC.lift P (0 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 0 by
      ext ω ω'; simp [LC.lift_apply], Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
    positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set A : ℕ := Cr * M / n + 1
    have hCr_n_le : Cr * n + 1 ≤ A := by
      apply Nat.succ_le_succ
      rw [Nat.le_div_iff_mul_le hn_pos]
      calc Cr * n * n = Cr * n ^ 2 := by ring
        _ ≤ Cr * M := Nat.mul_le_mul_left Cr hnm
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have hCrM_lt : (Cr : ℝ) * (M : ℝ) < (n : ℝ) * (A : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ (Cr * M) hn_pos)
    have hCrn_lt : (Cr : ℝ) * (n : ℝ) < (A : ℝ) := by
      have : Cr * n < A := by omega
      exact_mod_cast this
    have hratio : Real.exp 2 * (sites.card : ℝ) * z * ((n : ℝ) + (A : ℝ)) /
        ((n : ℝ) * (A : ℝ) ^ 2) ≤ 1 / 2 := by
      have hCr_val : (Cr : ℝ) = 32 := by norm_num [Cr]
      have h1 : (sites.card : ℝ) * z / ((n : ℝ) * (A : ℝ)) ≤ 1 / (Cr : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by rw [hCr_val]; norm_num)]
        nlinarith [hmz, hCrM_lt]
      have h2 : ((n : ℝ) + (A : ℝ)) / (A : ℝ) ≤ 1 / (Cr : ℝ) + 1 := by
        rw [add_div, div_self hA_pos.ne']
        have : (n : ℝ) / (A : ℝ) ≤ 1 / (Cr : ℝ) := by
          rw [div_le_div_iff₀ hA_pos (by rw [hCr_val]; norm_num)]
          linarith
        linarith
      have he2 : Real.exp 2 < 7.4 := by
        have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by norm_num)
        have he1 : Real.exp 1 < 2.72 := by
          have : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / m.factorial) +
              (1 : ℝ) ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ).factorial * (4 : ℕ)) < 2.72 := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          linarith
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]
        nlinarith [Real.exp_pos 1]
      have hprod_eq : Real.exp 2 * (sites.card : ℝ) * z * ((n : ℝ) + (A : ℝ)) /
            ((n : ℝ) * (A : ℝ) ^ 2) =
          Real.exp 2 * ((sites.card : ℝ) * z / ((n : ℝ) * (A : ℝ))) *
            (((n : ℝ) + (A : ℝ)) / (A : ℝ)) := by field_simp
      rw [hprod_eq]
      calc Real.exp 2 * ((sites.card : ℝ) * z / ((n : ℝ) * (A : ℝ))) *
              (((n : ℝ) + (A : ℝ)) / (A : ℝ))
          ≤ Real.exp 2 * (1 / (Cr : ℝ)) * (1 / (Cr : ℝ) + 1) := by
            have hh1 : 0 ≤ (sites.card : ℝ) * z / ((n : ℝ) * (A : ℝ)) := by positivity
            have hh2 : 0 ≤ ((n : ℝ) + (A : ℝ)) / (A : ℝ) := by positivity
            have hh3 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
            gcongr
        _ ≤ 1 / 2 := by rw [hCr_val]; nlinarith
    have hpow : (Real.exp 2 * (sites.card : ℝ) * z * ((n : ℝ) + (A : ℝ)) /
          ((n : ℝ) * (A : ℝ) ^ 2)) ^ A ≤ (1 / 2 : ℝ) ^ (Cr * n + 1) := by
      calc _ ≤ (1 / 2 : ℝ) ^ A := pow_le_pow_left₀ (by positivity) hratio A
        _ ≤ (1 / 2 : ℝ) ^ (Cr * n + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hCr_n_le
    calc finalExp P VA VB ψ (1 - (slotFamily R g hg).sectorProj t (Cr * M / n) sites)
        ≤ finalExp P VA VB ψ (1 - nullProj ((slotFamily R g hg).Nsym t A sites)) :=
          finalExp_mono P VA VB ψ le_rfl
      _ ≤ (Real.exp 2 * (sites.card : ℝ) * z * ((n : ℝ) + (A : ℝ)) /
            ((n : ℝ) * (A : ℝ) ^ 2)) ^ A * ∑ x, ‖ψ x‖ ^ 2 :=
          exceptional_mass_le P VA VB hA hB g hg hn hz sites hfresh t A ψ
      _ ≤ (1 / 2 : ℝ) ^ (Cr * n + 1) * ∑ x, ‖ψ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun x _ => sq_nonneg _)

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- Bridge between `LAppExceptionalA.slotFamily` (on `Ref × LowEnv`) and `envFreshSites` (on
`LowEnv`): the reference register `LC.Ref k` is an inert spectator `1 ⊗ₖ G`. -/
theorem slotFamily_fresh_sectorProj_eq (isC t : Bool) (a : ℕ) (sites : Finset (Fin P.L)) :
    (slotFamily (LC.Ref k)
        (slotTagLens P (if isC then tagCOutLens else tagPOutLens))
        (fun s => slotTagLens_lawful P (by cases isC; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s)).sectorProj
      t a sites =
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ isC).sectorProj t a sites := by
  set F := slotFamily (LC.Ref k)
    (slotTagLens P (if isC then tagCOutLens else tagPOutLens))
    (fun s => slotTagLens_lawful P (by cases isC; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s)
  have hN : F.Nsym t (a + 1) sites =
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ isC).Nsym t (a + 1) sites := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def]
    have hsum : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        (1 : CMatrix (LC.Ref k)) ⊗ₖ ∑ x ∈ S', f x = ∑ x ∈ S', (1 : CMatrix (LC.Ref k)) ⊗ₖ f x := by
      intro S' f
      ext ⟨r', e'⟩ ⟨r, e⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hsum]
    refine Finset.sum_congr rfl fun T' _ => ?_
    exact LAppChangeOpsAux.isFieldMap_snd (α := LC.Ref k) (envFreshSites P k κ isC) t T'
  rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def, hN,
    LAppChangeOpsAux.nullProj_one_kron ((envFreshSites P k κ isC).Nsym_isHermitian t (a + 1) sites)]

/-- **Generic bridge from `PsiCfg` to `LAppExceptional.finalExp`**: for any pure-environment
projection `G` commuting with `baseEnvMask`, the mass of `(1 - liftEnv G)` on `basePsiMask *ᵥ ψ`
is bounded by `finalExp` of `1 - (1 ⊗ₖ G)` before output restriction and terminal correction. -/
theorem normSq_one_sub_liftEnv_mulVec_ψ_le (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (π : Bool) (θ : LC.Theta1 k κ) {baseCfg : Fin P.L → SlotInsert k}
    (hBase : ValidBaseCfg P baseCfg) {G : CMatrix (LowEnv P k κ)}
    (hGh : G.IsHermitian) (hGp : G * G = G)
    (hGcomm : Commute G (baseEnvMask P κ baseCfg)) :
    ∑ ω : PsiCfg P k κ,
        ‖((1 - liftEnv P k κ G) *ᵥ
          (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r π θ)) ω‖ ^ 2 ≤
      finalExp P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
        (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) := by
  set Q : CMatrix (LowEnv P k κ) := 1 - G
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hGh.eq]
  have hQp : Q * Q = Q := by
    change (1 - G) * (1 - G) = 1 - G
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hGp]; abel
  have hliftQ : (1 : CMatrix (PsiCfg P k κ)) - liftEnv P k κ G = liftEnv P k κ Q := by
    ext ω' ω
    simp only [Matrix.sub_apply, Matrix.one_apply, liftEnv, Matrix.of_apply, Q]
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · rcases h with ⟨h1, h2⟩
      have heq : (ω' = ω) ↔ (ω'.2.2 = ω.2.2) := by
        constructor
        · intro he; rw [he]
        · intro he; exact Prod.ext h1 (Prod.ext h2 he)
      simp [h1, h2, heq]
    · have hne : ω' ≠ ω := fun he => h ⟨by rw [he], by rw [he]⟩
      simp [h, hne]
  have hmask_h : (basePsiMask P κ baseCfg).IsHermitian := by
    have hdiag : ∀ (s : Fin P.L) (l' l : LC.Lab1 k κ),
        ((baseCfg s).toLabOp κ) l' l = star (((baseCfg s).toLabOp κ) l l') := by
      intro s l' l
      rcases hBase s with h | h | h <;> rw [h]
      · simp [SlotInsert.toLabOp, Matrix.one_apply, eq_comm]
      · by_cases h1 : l' = LC.Lab1.idle <;> by_cases h2 : l = LC.Lab1.idle <;>
          simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj,
            Matrix.one_apply, h1, h2, eq_comm]
      · by_cases h1 : l' = LC.Lab1.idle <;> by_cases h2 : l = LC.Lab1.idle <;>
          simp [SlotInsert.toLabOp, LC.idleProj, h1, h2, eq_comm]
    ext ω' ω
    simp only [Matrix.conjTranspose_apply, basePsiMask, envProdOp, Matrix.of_apply]
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h, Complex.star_def, map_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      cases h1 : ω'.2.2 s <;> cases h2 : ω.2.2 s
      · cases P.pattern s <;> simp
      · cases P.pattern s <;> simp
      · rename_i x; cases P.pattern s <;> cases x <;> simp
      · rename_i x y
        cases P.pattern s <;> cases x <;> cases y <;> try simp
        · exact (hdiag s _ _).symm
        · exact (hdiag s _ _).symm
    · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp [h, h']
  have hmask_p : basePsiMask P κ baseCfg * basePsiMask P κ baseCfg = basePsiMask P κ baseCfg := by
    have hsq : ∀ s : Fin P.L, (baseCfg s).toLabOp κ * (baseCfg s).toLabOp κ =
        (baseCfg s).toLabOp κ := fun s => by
      rcases hBase s with h | h | h <;> rw [h]
      · simp [SlotInsert.toLabOp]
      · simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.single_mul_single_same]
      · simp [SlotInsert.toLabOp, LC.idleProj, Matrix.single_mul_single_same]
    rw [← liftEnv_baseEnvMask, ← liftEnv_mul]
    congr 1
    ext e' e
    rw [Matrix.mul_apply, baseEnvMask, envMaskOp, Matrix.of_apply]
    have hdiag : ∀ (s : Fin P.L) (l' l : LC.Lab1 k κ),
        ((baseCfg s).toLabOp κ) l' l = if l' = l then ((baseCfg s).toLabOp κ) l l else 0 := by
      intro s l' l
      rcases hBase s with h | h | h <;> rw [h]
      · simp [SlotInsert.toLabOp, Matrix.one_apply]
      · by_cases he : l' = l
        · subst he; simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj]
        · simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj, Matrix.single_apply, he]
          intro h1 h2; exact he (h1.symm.trans h2)
      · by_cases he : l' = l
        · subst he; simp [SlotInsert.toLabOp, LC.idleProj]
        · simp [SlotInsert.toLabOp, LC.idleProj, Matrix.single_apply, he]
          intro h1 h2; exact he (h1.symm.trans h2)
    rw [Finset.sum_eq_single e]
    · simp only [Matrix.of_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      cases h1 : e' s <;> cases h2 : e s
      · cases P.pattern s <;> simp
      · cases P.pattern s <;> simp
      · rename_i x; cases P.pattern s <;> cases x <;> simp
      · rename_i x y
        cases P.pattern s <;> cases x <;> cases y <;> try simp
        · rename_i l' l
          have h := congrFun (congrFun (hsq s) l') l
          rw [Matrix.mul_apply, Finset.sum_eq_single l] at h
          · exact h
          · intro x _ hx; rw [hdiag s x l, if_neg hx, mul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rename_i l' l
          have h := congrFun (congrFun (hsq s) l') l
          rw [Matrix.mul_apply, Finset.sum_eq_single l] at h
          · exact h
          · intro x _ hx; rw [hdiag s x l, if_neg hx, mul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro e'' _ he''
      have hex : ∃ s : Fin P.L, e'' s ≠ e s := by
        by_contra hall; push Not at hall; exact he'' (funext hall)
      obtain ⟨s, hs⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) ?_)
      cases h1 : e'' s <;> cases h2 : e s
      · exact absurd (h1.trans h2.symm) hs
      · cases P.pattern s <;> rfl
      · rename_i x; cases P.pattern s <;> cases x <;> rfl
      · rename_i x y
        have hxy : x ≠ y := fun hxy => hs (by rw [h1, h2, hxy])
        cases P.pattern s <;> cases x <;> cases y <;> try rfl
        · dsimp only; rw [hdiag]; exact if_neg (fun h => hxy (congrArg Sum.inl h))
        · dsimp only; rw [hdiag]; exact if_neg (fun h => hxy (congrArg Sum.inr h))
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hQcomm : Commute (liftEnv P k κ Q) (basePsiMask P κ baseCfg) := by
    rw [← liftEnv_baseEnvMask]
    change liftEnv P k κ Q * liftEnv P k κ _ = liftEnv P k κ _ * liftEnv P k κ Q
    rw [← liftEnv_mul, ← liftEnv_mul]
    congr 1
    exact (Commute.sub_left (Commute.one_left _) hGcomm).eq
  set vψ := ψ P S pA ηA pB ηB r π θ
  set w := wLow P S pA ηA pB ηB r π θ
  set fin := LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
  have hdrop_mask : ∑ ω : PsiCfg P k κ,
        ‖((1 - liftEnv P k κ G) *ᵥ (basePsiMask P κ baseCfg *ᵥ vψ)) ω‖ ^ 2 ≤
      ∑ ω : PsiCfg P k κ, ‖(liftEnv P k κ Q *ᵥ vψ) ω‖ ^ 2 := by
    rw [hliftQ, Matrix.mulVec_mulVec, hQcomm.eq, ← Matrix.mulVec_mulVec]
    let x : EuclideanSpace ℂ (PsiCfg P k κ) := WithLp.toLp 2 (liftEnv P k κ Q *ᵥ vψ)
    let y : EuclideanSpace ℂ (PsiCfg P k κ) := (basePsiMask P κ baseCfg).toEuclideanLin x
    have h1 : ‖y‖ ^ 2 = (inner ℂ x y).re := by
      have hc : inner ℂ y y = inner ℂ x y := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct]
        change (basePsiMask P κ baseCfg *ᵥ x.ofLp) ⬝ᵥ star (basePsiMask P κ baseCfg *ᵥ x.ofLp) =
          (basePsiMask P κ baseCfg *ᵥ x.ofLp) ⬝ᵥ star x.ofLp
        rw [Matrix.star_mulVec, hmask_h.eq, dotProduct_comm, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hmask_p, dotProduct_comm]
      have := congrArg Complex.re hc
      rw [inner_self_eq_norm_sq_to_K] at this
      exact_mod_cast this
    have h2 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
      rw [h1]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hle : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg x]
    simpa only [x, y, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hle
  have hlift_eq : (1 : CMatrix (LC.Ref k × LowEnv P k κ)) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G =
      (1 : CMatrix (LC.Ref k)) ⊗ₖ Q := by
    ext ⟨r', e'⟩ ⟨r, e⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Q, Prod.mk.injEq]
    by_cases hr : r' = r <;> by_cases he : e' = e <;> simp [hr, he]
  have hdrop_restrict : ∑ ω : PsiCfg P k κ, ‖(liftEnv P k κ Q *ᵥ vψ) ω‖ ^ 2 ≤
      ∑ ω : LowOmegaOut P k κ, ‖(LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) ω‖ ^ 2 := by
    have hact : ∀ (d : TC.Dat k) (h : Fin 2) (z : P.Junk) (ref : LC.Ref k) (env : LowEnv P k κ),
        (liftEnv P k κ Q *ᵥ vψ) (((d, h), z), ref, env) =
          (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w)
            (((LC.orderCtrl π, S.lvl .zero h d), z), ref, env) := by
      intro d h z ref env
      simp only [Matrix.mulVec, dotProduct, liftEnv, LC.lift_apply, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((d, h), z)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref]
        · symm
          rw [Fintype.sum_prod_type, Finset.sum_eq_single ((LC.orderCtrl π, S.lvl .zero h d), z)]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref]
            · refine Finset.sum_congr rfl fun e _ => ?_
              simp [vψ, ψ, w, wLow, restrictPath0Control]
            · intro r' _ hr'; refine Finset.sum_eq_zero fun e _ => by simp [hr'.symm]
            · intro hh; exact absurd (Finset.mem_univ _) hh
          · intro oz' _ hoz'; rw [Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e _ => by
              simp [hoz'.symm]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · intro r' _ hr'; refine Finset.sum_eq_zero fun e _ => by simp [hr'.symm]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · intro dz' _ hdz'; rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e _ => by
          simp [hdz'.symm]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    let emb : PsiCfg P k κ → LowOmegaOut P k κ :=
      fun (((d, h), z), ref, env) => (((LC.orderCtrl π, S.lvl .zero h d), z), ref, env)
    have hemb : Function.Injective emb := by
      rintro ⟨⟨⟨d₁, h₁⟩, z₁⟩, r₁, e₁⟩ ⟨⟨⟨d₂, h₂⟩, z₂⟩, r₂, e₂⟩ h
      simp only [emb, Prod.mk.injEq, TC.Sectors.lvl_inj, true_and] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩; rfl
    calc ∑ ω : PsiCfg P k κ, ‖(liftEnv P k κ Q *ᵥ vψ) ω‖ ^ 2
        = ∑ ω : PsiCfg P k κ, ‖(LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) (emb ω)‖ ^ 2 :=
          Finset.sum_congr rfl fun ⟨⟨⟨d, h⟩, z⟩, ref, env⟩ _ => by rw [hact]
      _ = ∑ ω' ∈ Finset.univ.image emb,
            ‖(LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) ω'‖ ^ 2 := by
          symm; exact Finset.sum_image fun _ _ _ _ h => hemb h
      _ ≤ ∑ ω' : LowOmegaOut P k κ,
            ‖(LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) ω'‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have huncorr : ∑ ω : LowOmegaOut P k κ, ‖(LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) ω‖ ^ 2 =
      finalExp P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
        (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) := by
    have hcomm := LAppChangeOpsAux.outRefOp_commute_lift_one_kron P (corrLow S π θ)ᴴ Q
    have hcomm' : LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ))ᴴ =
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ))ᴴ *
        LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) := by
      simpa only [LC.outRefOp_conjTranspose] using hcomm.symm
    have hU : LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ) *
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ))ᴴ = 1 := by
      have hone : LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ)
          (1 : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) = 1 := by
        ext ⟨⟨o', z'⟩, r', e'⟩ ⟨⟨o, z⟩, r, e⟩
        simp only [LC.outRefOp_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : z' = z ∧ e' = e <;> by_cases h2 : o' = o <;> by_cases h3 : r' = r <;>
          simp [h1, h2, h3]
      rw [LC.outRefOp_conjTranspose, LC.outRefOp_mul,
        LAppChangeOpsAux.corrLow_mul_conjTranspose, hone]
    have hLq_h : (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q))ᴴ =
        LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) := by
      rw [LC.lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh.eq]
    have hLq_p : LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *
        LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) =
        LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) := by
      rw [← LC.lift_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQp]
    have hnorm_eq : ∑ ω, ‖(LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) ω‖ ^ 2 =
        (star (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ fin) ⬝ᵥ
          (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ fin)).re := by
      have hc : (star (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w) ⬝ᵥ
            (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ w)) =
          star (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ fin) ⬝ᵥ
            (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ fin) := by
        show star (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ
            ((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ))ᴴ *ᵥ fin)) ⬝ᵥ
          (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ
            ((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ))ᴴ *ᵥ fin)) = _
        rw [Matrix.mulVec_mulVec, hcomm', ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
      have hre : ∀ v : LowOmegaOut P k κ → ℂ, (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hre, hc]
    rw [hnorm_eq, hlift_eq, finalExp]
    congr 1
    rw [Matrix.star_mulVec, hLq_h, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hLq_p, ← Matrix.dotProduct_mulVec]
  exact (hdrop_mask.trans hdrop_restrict).trans_eq huncorr

/-- **Regime-1 four-list exceptional-mass bound** (`[L8]`, for `LAppLongTerms`, covering both full
masks and activation-string slices): off mass at most `4 * (1/2)^(Cr * n + 1)`, all four fresh
lists satisfy `regime1Bounds k mA mB`. -/
theorem normSq_exceptional_regime1_le (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : LC.Theta1 k κ)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {mA mB : ℕ}
    (hCA : ((openSlots P baseCfg false).card : ℝ) * pA ≤ ((2 : ℝ) ^ k) ^ 2)
    (hPA : (openSlots P baseCfg false).card ≤ mA) (hnmA : (2 ^ k) ^ 2 ≤ mA)
    (hCB : ((openSlots P baseCfg true).card : ℝ) * (r * pB) ≤ ((2 : ℝ) ^ k) ^ 2)
    (hPB : ((openSlots P baseCfg true).card : ℝ) * r ≤ (mB : ℝ)) (hnmB : (2 ^ k) ^ 2 ≤ mB) :
    ∑ ω : PsiCfg P k κ,
        ‖((1 - liftEnv P k κ (rowSectorProj P k κ (openSlots P baseCfg false)
            (openSlots P baseCfg true) (regime1Bounds k mA mB))) *ᵥ
          (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r π θ)) ω‖ ^ 2 ≤
      4 * (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  set VA := (LC.boxA1 S pA ηA θ).iso
  set VB := (LC.boxB1 S pB ηB r θ).iso
  have hA : VAᴴ * VA = 1 := LC.boxA1_iso S hpA hηA θ
  have hB : VBᴴ * VB = 1 := LC.boxB1_iso S hpB hηB hr θ
  set φ := LC.basisInput S π
  have hφ : ∑ x, ‖φ x‖ ^ 2 = 1 := LC.basisInput_norm S π
  have hcard : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
  let gC : Fin P.L → TC.Lens (LC.Lab1 k κ ⊕ LC.Lab1 k κ) (TC.Dat k) := slotTagLens P tagCOutLens
  let gP : Fin P.L → TC.Lens (LC.Lab1 k κ ⊕ LC.Lab1 k κ) (TC.Dat k) := slotTagLens P tagPOutLens
  have hgC : ∀ s, (gC s).Lawful := fun s => slotTagLens_lawful P tagCOutLens_lawful s
  have hgP : ∀ s, (gP s).Lawful := fun s => slotTagLens_lawful P tagPOutLens_lawful s
  set G₁ := (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ true).sectorProj false (Cr * 2 ^ k) SA
  set G₂ := (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ false).sectorProj false (Cr * mA / 2 ^ k) SA
  set G₃ := (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ true).sectorProj false (Cr * 2 ^ k) SB
  set G₄ := (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ false).sectorProj false (Cr * mB / 2 ^ k) SB
  have hprod : (1 : CMatrix (LC.Ref k)) ⊗ₖ rowSectorProj P k κ SA SB (regime1Bounds k mA mB) =
      G₁ * G₂ * G₃ * G₄ := by
    simp [G₁, G₂, G₃, G₄, rowSectorProj, twistSectorProj, regime1Bounds, ← Matrix.mul_kronecker_mul]
  have h1k_comm : ∀ {X Y : CMatrix (LowEnv P k κ)}, Commute X Y →
      Commute ((1 : CMatrix (LC.Ref k)) ⊗ₖ X) ((1 : CMatrix (LC.Ref k)) ⊗ₖ Y) := fun h => by
    change _ * _ = _ * _; simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, h.eq]
  have h1k_h : ∀ {X : CMatrix (LowEnv P k κ)}, X.IsHermitian →
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ X).IsHermitian := fun h => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h.eq]
  have h1k_p : ∀ {X : CMatrix (LowEnv P k κ)}, X * X = X →
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ X) * ((1 : CMatrix (LC.Ref k)) ⊗ₖ X) =
        (1 : CMatrix (LC.Ref k)) ⊗ₖ X := fun h => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h]
  have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S pA ηA pB ηB r π θ hBase
    (twistSectorProj_isHermitian P hdisj false (regime1Bounds k mA mB))
    (twistSectorProj_mul_self P hdisj false (regime1Bounds k mA mB))
    (twistSectorProj_commute_baseEnvMask P SA SB false (regime1Bounds k mA mB) hBase)
  rw [hprod] at hbridge
  have hunion := LAppChangeOpsAux.finalExp_one_sub_prod4_le P VA VB φ
    (G₁ := G₁) (G₂ := G₂) (G₃ := G₃) (G₄ := G₄)
    (h1k_h ((envFreshSites P k κ true).sectorProj_isHermitian _ _ _))
    (h1k_p ((envFreshSites P k κ true).sectorProj_mul_self _ _ _))
    (h1k_h ((envFreshSites P k κ false).sectorProj_isHermitian _ _ _))
    (h1k_p ((envFreshSites P k κ false).sectorProj_mul_self _ _ _))
    (h1k_h ((envFreshSites P k κ true).sectorProj_isHermitian _ _ _))
    (h1k_p ((envFreshSites P k κ true).sectorProj_mul_self _ _ _))
    (h1k_h ((envFreshSites P k κ false).sectorProj_isHermitian _ _ _))
    (h1k_p ((envFreshSites P k κ false).sectorProj_mul_self _ _ _))
    (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false false false _ _ false false))
    (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true true false false _ _ false true))
    (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false false false _ _ false true))
    (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true false false _ _ false true))
    (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false false false false _ _ false true))
    (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false false false _ _ true true))
  have hf_CA : ∀ s ∈ SA, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (gC s)
      (pA / (2 ^ k : ℕ)) := fun s hs => by
    have hpat : P.pattern s = false := (mem_slotSet.mp (Finset.mem_filter.mp hs).1)
    have hslot : gC s = tagCOutLens.sum TC.Lens.empty := by simp [gC, slotTagLens, hpat]
    rw [hslot]
    exact IsFresh.slot_of_false hpat (by simpa [Nat.cast_pow] using boxA1_tagCOut_isFresh S hpA hηA θ)
  have hf_PA : ∀ s ∈ SA, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (gP s)
      (1 / (2 ^ k : ℕ)) := fun s hs => by
    have hpat : P.pattern s = false := (mem_slotSet.mp (Finset.mem_filter.mp hs).1)
    have hslot : gP s = tagPOutLens.sum TC.Lens.empty := by simp [gP, slotTagLens, hpat]
    rw [hslot]
    exact IsFresh.slot_of_false hpat (by simpa [Nat.cast_pow] using boxA1_tagPOut_isFresh S pA hηA θ)
  have hf_CB : ∀ s ∈ SB, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (gC s)
      ((r * pB) / (2 ^ k : ℕ)) := fun s hs => by
    have hpat : P.pattern s = true := (mem_slotSet.mp (Finset.mem_filter.mp hs).1)
    have hslot : gC s = TC.Lens.empty.sum tagCOutLens := by simp [gC, slotTagLens, hpat]
    rw [hslot]
    exact IsFresh.slot_of_true hpat (by simpa [Nat.cast_pow] using boxB1_tagCOut_isFresh S hpB hηB hr θ)
  have hf_PB : ∀ s ∈ SB, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (gP s)
      (r / (2 ^ k : ℕ)) := fun s hs => by
    have hpat : P.pattern s = true := (mem_slotSet.mp (Finset.mem_filter.mp hs).1)
    have hslot : gP s = TC.Lens.empty.sum tagPOutLens := by simp [gP, slotTagLens, hpat]
    rw [hslot]
    exact IsFresh.slot_of_true hpat (by simpa [Nat.cast_pow] using boxB1_tagPOut_isFresh S pB hηB hr θ)
  have ht1 : finalExp P VA VB φ (1 - G₁) ≤ (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
    have h := rowC_tail P VA VB hA hB gC hgC hcard hpA.1 SA hf_CA (by simpa using hCA) false φ
    have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := κ) P true false (Cr * 2 ^ k) SA
    simp only [↓reduceIte] at hsf
    rw [hφ, mul_one, hsf] at h
    exact h
  have ht2 : finalExp P VA VB φ (1 - G₂) ≤ (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
    have h := weighted_row_tail P VA VB hA hB gP hgP hcard zero_le_one SA hf_PA
      (by simp; exact_mod_cast hPA) hnmA false φ
    have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := κ) P false false (Cr * mA / 2 ^ k) SA
    simp only [Bool.false_eq_true, ↓reduceIte] at hsf
    rw [hφ, mul_one, hsf] at h
    exact h
  have ht3 : finalExp P VA VB φ (1 - G₃) ≤ (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
    have h := rowC_tail P VA VB hA hB gC hgC hcard (mul_nonneg hr.1 hpB.1) SB hf_CB
      (by simpa using hCB) false φ
    have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := κ) P true false (Cr * 2 ^ k) SB
    simp only [↓reduceIte] at hsf
    rw [hφ, mul_one, hsf] at h
    exact h
  have ht4 : finalExp P VA VB φ (1 - G₄) ≤ (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
    have h := weighted_row_tail P VA VB hA hB gP hgP hcard hr.1 SB hf_PB hPB hnmB false φ
    have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := κ) P false false (Cr * mB / 2 ^ k) SB
    simp only [Bool.false_eq_true, ↓reduceIte] at hsf
    rw [hφ, mul_one, hsf] at h
    exact h
  linarith

/-- **Fixed-error eight-list two-sided exceptional-mass bound** (`[L8]`, `[X2]`, for
`LAppFixedMiddle`): for at most `q` open slots per box, the mass outside the two-sided sector
`(uniform a, uniform a')` is bounded by `4 * tail(a) + 4 * tail(a')` from `eq:rows`. -/
theorem normSq_exceptional_twoSided_le (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : LC.Theta1 k κ)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {q : ℕ}
    (hqA : (openSlots P baseCfg false).card ≤ q) (hqB : (openSlots P baseCfg true).card ≤ q)
    (a a' : ℕ) :
    ∑ ω : PsiCfg P k κ,
        ‖((1 - liftEnv P k κ (twoSidedSectorProj P k κ (openSlots P baseCfg false)
            (openSlots P baseCfg true) (FreshBounds.uniform a) (FreshBounds.uniform a'))) *ᵥ
          (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r π θ)) ω‖ ^ 2 ≤
      4 * (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (a + 1 : ℕ)) /
            ((2 : ℝ) ^ k * ((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) +
      4 * (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (a' + 1 : ℕ)) /
            ((2 : ℝ) ^ k * ((a' + 1 : ℕ) : ℝ) ^ 2)) ^ (a' + 1) := by
  set SA := openSlots P baseCfg false
  set SB := openSlots P baseCfg true
  have hdisj : Disjoint SA SB := disjoint_openSlots P baseCfg
  set VA := (LC.boxA1 S pA ηA θ).iso
  set VB := (LC.boxB1 S pB ηB r θ).iso
  have hA : VAᴴ * VA = 1 := LC.boxA1_iso S hpA hηA θ
  have hB : VBᴴ * VB = 1 := LC.boxB1_iso S hpB hηB hr θ
  set φ := LC.basisInput S π
  have hφ : ∑ x, ‖φ x‖ ^ 2 = 1 := LC.basisInput_norm S π
  have hcard : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
  have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S pA ηA pB ηB r π θ hBase
    (twoSidedSectorProj_isHermitian P hdisj (FreshBounds.uniform a) (FreshBounds.uniform a'))
    (twoSidedSectorProj_mul_self P hdisj (FreshBounds.uniform a) (FreshBounds.uniform a'))
    (twoSidedSectorProj_commute_baseEnvMask P SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') hBase)
  have h1k_comm : ∀ {X Y : CMatrix (LowEnv P k κ)}, Commute X Y →
      Commute ((1 : CMatrix (LC.Ref k)) ⊗ₖ X) ((1 : CMatrix (LC.Ref k)) ⊗ₖ Y) := fun h => by
    change _ * _ = _ * _; simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, h.eq]
  have h1k_h : ∀ {X : CMatrix (LowEnv P k κ)}, X.IsHermitian →
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ X).IsHermitian := fun h => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h.eq]
  have h1k_p : ∀ {X : CMatrix (LowEnv P k κ)}, X * X = X →
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ X) * ((1 : CMatrix (LC.Ref k)) ⊗ₖ X) =
        (1 : CMatrix (LC.Ref k)) ⊗ₖ X := fun h => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h]
  have htw : ∀ (t : Bool) (c : ℕ),
      finalExp P VA VB φ
          (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ twistSectorProj P k κ SA SB t (FreshBounds.uniform c)) ≤
        4 * (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (c + 1 : ℕ)) /
              ((2 : ℝ) ^ k * ((c + 1 : ℕ) : ℝ) ^ 2)) ^ (c + 1) := by
    intro t c
    let gC : Fin P.L → TC.Lens (LC.Lab1 k κ ⊕ LC.Lab1 k κ) (TC.Dat k) := slotTagLens P tagCOutLens
    let gP : Fin P.L → TC.Lens (LC.Lab1 k κ ⊕ LC.Lab1 k κ) (TC.Dat k) := slotTagLens P tagPOutLens
    have hgC : ∀ s, (gC s).Lawful := fun s => slotTagLens_lawful P tagCOutLens_lawful s
    have hgP : ∀ s, (gP s).Lawful := fun s => slotTagLens_lawful P tagPOutLens_lawful s
    have h1 : ∀ (isC b : Bool),
        let sites := if b then SB else SA
        finalExp P VA VB φ (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
            (envFreshSites P k κ isC).sectorProj t c sites) ≤
          (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (c + 1 : ℕ)) /
            ((2 : ℝ) ^ k * ((c + 1 : ℕ) : ℝ) ^ 2)) ^ (c + 1) := by
      intro isC b sites
      have hcard_le : (sites.card : ℝ) ≤ (q : ℝ) := by
        cases b
        · exact_mod_cast hqA
        · exact_mod_cast hqB
      cases isC
      · have hfresh : ∀ s ∈ sites, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s)
            (gP s) (1 / (2 ^ k : ℕ)) := fun s hs => by
          cases b
          · have hpat : P.pattern s = false := mem_slotSet.mp (Finset.mem_filter.mp hs).1
            simp only [show gP s = tagPOutLens.sum TC.Lens.empty by simp [gP, slotTagLens, hpat]]
            exact IsFresh.slot_of_false hpat (by simpa [Nat.cast_pow] using boxA1_tagPOut_isFresh S pA hηA θ)
          · have hpat : P.pattern s = true := mem_slotSet.mp (Finset.mem_filter.mp hs).1
            simp only [show gP s = TC.Lens.empty.sum tagPOutLens by simp [gP, slotTagLens, hpat]]
            exact IsFresh.slot_of_true hpat (LAppChangeOpsAux.isFresh_mono
              (div_le_div_of_nonneg_right hr.2 (by positivity))
              (by simpa [Nat.cast_pow] using boxB1_tagPOut_isFresh S pB hηB hr θ))
        have hexc := exceptional_mass_le P VA VB hA hB gP hgP hcard zero_le_one sites hfresh t (c + 1) φ
        rw [hφ, mul_one] at hexc
        have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := κ) P false t c sites
        simp only [Bool.false_eq_true, ↓reduceIte] at hsf
        rw [SiteFamily.sectorProj_def] at hsf
        rw [hsf] at hexc
        refine hexc.trans (pow_le_pow_left₀
          (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 2).le
            (Nat.cast_nonneg _)) zero_le_one) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) ?_ (c + 1))
        push_cast; rw [mul_one]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (Real.exp_pos 2).le)
            (add_nonneg (by positivity) (by positivity)))
          (mul_nonneg (by positivity) (sq_nonneg _))
      · have hfresh : ∀ s ∈ sites, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s)
            (gC s) (1 / (2 ^ k : ℕ)) := fun s hs => by
          cases b
          · have hpat : P.pattern s = false := mem_slotSet.mp (Finset.mem_filter.mp hs).1
            simp only [show gC s = tagCOutLens.sum TC.Lens.empty by simp [gC, slotTagLens, hpat]]
            exact IsFresh.slot_of_false hpat (LAppChangeOpsAux.isFresh_mono
              (div_le_div_of_nonneg_right hpA.2 (by positivity))
              (by simpa [Nat.cast_pow] using boxA1_tagCOut_isFresh S hpA hηA θ))
          · have hpat : P.pattern s = true := mem_slotSet.mp (Finset.mem_filter.mp hs).1
            simp only [show gC s = TC.Lens.empty.sum tagCOutLens by simp [gC, slotTagLens, hpat]]
            exact IsFresh.slot_of_true hpat (LAppChangeOpsAux.isFresh_mono
              (div_le_div_of_nonneg_right (mul_le_one₀ hr.2 hpB.1 hpB.2) (by positivity))
              (by simpa [Nat.cast_pow] using boxB1_tagCOut_isFresh S hpB hηB hr θ))
        have hexc := exceptional_mass_le P VA VB hA hB gC hgC hcard zero_le_one sites hfresh t (c + 1) φ
        rw [hφ, mul_one] at hexc
        have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := κ) P true t c sites
        simp only [↓reduceIte] at hsf
        rw [SiteFamily.sectorProj_def] at hsf
        rw [hsf] at hexc
        refine hexc.trans (pow_le_pow_left₀
          (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 2).le
            (Nat.cast_nonneg _)) zero_le_one) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) ?_ (c + 1))
        push_cast; rw [mul_one]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (Real.exp_pos 2).le)
            (add_nonneg (by positivity) (by positivity)))
          (mul_nonneg (by positivity) (sq_nonneg _))
    let G₁ : CMatrix (LC.Ref k × LowEnv P k κ) :=
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ true).sectorProj t c SA
    let G₂ : CMatrix (LC.Ref k × LowEnv P k κ) :=
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ false).sectorProj t c SA
    let G₃ : CMatrix (LC.Ref k × LowEnv P k κ) :=
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ true).sectorProj t c SB
    let G₄ : CMatrix (LC.Ref k × LowEnv P k κ) :=
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envFreshSites P k κ false).sectorProj t c SB
    have hprod : (1 : CMatrix (LC.Ref k)) ⊗ₖ twistSectorProj P k κ SA SB t (FreshBounds.uniform c) =
        G₁ * G₂ * G₃ * G₄ := by
      simp [G₁, G₂, G₃, G₄, twistSectorProj, FreshBounds.uniform, ← Matrix.mul_kronecker_mul]
    rw [hprod]
    have hu := LAppChangeOpsAux.finalExp_one_sub_prod4_le P VA VB φ
      (G₁ := G₁) (G₂ := G₂) (G₃ := G₃) (G₄ := G₄)
      (h1k_h ((envFreshSites P k κ true).sectorProj_isHermitian _ _ _))
      (h1k_p ((envFreshSites P k κ true).sectorProj_mul_self _ _ _))
      (h1k_h ((envFreshSites P k κ false).sectorProj_isHermitian _ _ _))
      (h1k_p ((envFreshSites P k κ false).sectorProj_mul_self _ _ _))
      (h1k_h ((envFreshSites P k κ true).sectorProj_isHermitian _ _ _))
      (h1k_p ((envFreshSites P k κ true).sectorProj_mul_self _ _ _))
      (h1k_h ((envFreshSites P k κ false).sectorProj_isHermitian _ _ _))
      (h1k_p ((envFreshSites P k κ false).sectorProj_mul_self _ _ _))
      (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t _ _ false false))
      (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true true t t _ _ false true))
      (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t _ _ false true))
      (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false true t t _ _ false true))
      (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj false false t t _ _ false true))
      (h1k_comm (LAppChangeOpsAux.envFreshSites_factor_commute P hdisj true false t t _ _ true true))
    have ht1 : finalExp P VA VB φ (1 - G₁) ≤
        (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (c + 1 : ℕ)) /
          ((2 : ℝ) ^ k * ((c + 1 : ℕ) : ℝ) ^ 2)) ^ (c + 1) := by
      simpa only [G₁, Bool.false_eq_true, ↓reduceIte] using h1 true false
    have ht2 : finalExp P VA VB φ (1 - G₂) ≤
        (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (c + 1 : ℕ)) /
          ((2 : ℝ) ^ k * ((c + 1 : ℕ) : ℝ) ^ 2)) ^ (c + 1) := by
      simpa only [G₂, Bool.false_eq_true, ↓reduceIte] using h1 false false
    have ht3 : finalExp P VA VB φ (1 - G₃) ≤
        (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (c + 1 : ℕ)) /
          ((2 : ℝ) ^ k * ((c + 1 : ℕ) : ℝ) ^ 2)) ^ (c + 1) := by
      simpa only [G₃, ↓reduceIte] using h1 true true
    have ht4 : finalExp P VA VB φ (1 - G₄) ≤
        (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + (c + 1 : ℕ)) /
          ((2 : ℝ) ^ k * ((c + 1 : ℕ) : ℝ) ^ 2)) ^ (c + 1) := by
      simpa only [G₄, ↓reduceIte] using h1 false true
    linarith [hu, ht1, ht2, ht3, ht4]
  have hsp : (1 : CMatrix (LC.Ref k)) ⊗ₖ
        twoSidedSectorProj P k κ SA SB (FreshBounds.uniform a) (FreshBounds.uniform a') =
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ twistSectorProj P k κ SA SB false (FreshBounds.uniform a)) *
        ((1 : CMatrix (LC.Ref k)) ⊗ₖ twistSectorProj P k κ SA SB true (FreshBounds.uniform a')) := by
    simp [twoSidedSectorProj, ← Matrix.mul_kronecker_mul]
  rw [hsp] at hbridge
  have hu := finalExp_one_sub_mul_le P VA VB φ
    (h1k_h (twistSectorProj_isHermitian P hdisj false (FreshBounds.uniform a)))
    (h1k_p (twistSectorProj_mul_self P hdisj false (FreshBounds.uniform a)))
    (h1k_h (twistSectorProj_isHermitian P hdisj true (FreshBounds.uniform a')))
    (h1k_p (twistSectorProj_mul_self P hdisj true (FreshBounds.uniform a')))
    (h1k_comm (twistSectorProj_commute_twist P hdisj false true (FreshBounds.uniform a) (FreshBounds.uniform a')))
  linarith [htw false a, htw true a']

end ExceptionalBridge

end

end Indefinite.LApp
