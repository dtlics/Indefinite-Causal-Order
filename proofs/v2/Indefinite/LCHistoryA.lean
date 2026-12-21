import Indefinite.LCPurified

/-!
# Lower core: supports, lifts and centered operators (`LCHistoryA`)

The first part of `LCHistory`, split at the boundary between the operator algebra and the runs
(later modules import `LCHistory`).  It fixes the operator language of the cancellations in the
purified model (LC D5, D10): tests on the reference and the environment registers and their
supports (`SuppLT`, `SuppLE`), the lifts of tests to the run space and to the output space
(`liftRun`, `lift`), blank registers of vectors (`BlankFrom`), insertions that keep the later
registers blank (`KeepsBlank`), and centered tests and insertions (`CenteredTest`,
`CenteredIns`).

**Paper.**  Section 3 (`lower.tex`, `sec:causal`): the operator `B_{Ht}` acts only on the
references and on the environments through `t`, and it is centered if `T_t† B_{Ht} T_t = 0`.
Appendix B (`force.tex`, `app:variation`): an insertion `E` replacing an isometry `T` is centered
if `T†E = 0`.  Appendix D (`weights.tex`, `app:derivlow`, `eq:prefix`): the operator `D_t` acts
only on references and environments through `t`.

**Plan.**  Tier C outline Part 5.2 (row `LCHistory`), 3.2 (module size), 3.3
(`slotOp`, `blankProj`, `SuppLE`, `runWith` stay in `LCPurified`/`LCHistory`) and R11.  Source:
lower-bound outline D5 (supports), D10 (centered tests and insertions) and §5.3 entry
`LCHistory` (`SuppLE`, `SuppLT`, `lift`, `CenteredTest`, `CenteredIns`);
lower-bound appendix outline `LAppCancel` (its `ActsUpTo` is `SuppLT`/`SuppLE`, its `Centered` is
`CenteredIns`).

## Contents

* `cutEnv t κ`: the environment `κ` with the registers `j ≥ t` blanked.
* `SuppLT t X`: the test `X` on `R × Env` acts as `1` on the registers `j ≥ t`;
  `SuppLE t X := SuppLT (t + 1) X` (as `1` on the registers `j > t`).  Closure under `0`, `1`,
  sums, scalars, products, adjoints, monotonicity in `t`, and every test is `SuppLT t` for
  `t ≥ L`.
* `liftRun P X = 1_{Fin D × Mem} ⊗ X` on `Omega` (the plan's `lift'`) and
  `lift P X = 1_{Out × Junk} ⊗ X` on `OmegaOut` (the plan's `lift`), their algebra, and the
  intertwinings `midOp_mul_liftRun`, `postOp_mul_liftRun`,
  `conjTranspose_midOp_mul_liftRun_mul_midOp`, `conjTranspose_postOp_mul_lift_mul_postOp`;
  for `SuppLT t X` and slots `j ≥ t`: `liftRun_mul_slotOp`, `slotOp_conjTranspose_mul_liftRun`,
  `liftRun_mul_blankProj`.  Also `slotOp_mul_blankProj_of_ne`, `midOp_mul_blankProj`.
* `BlankFrom P τ x`: the registers `j ≥ τ` of `x` are blank (`history_blankFrom`), with closure
  lemmas (`BlankFrom.add`, `.smul`, `.sum`, `.mono`, `.midOp_mulVec`, `.liftRun_mulVec`).
* `KeepsBlank P j E`: `E` maps vectors blank from `j` to vectors blank from `j + 1`
  (`keepsBlank_slotOp` for any boxes, closure lemmas).
* `CenteredTest P VA VB j X` (D10: `S_jᴴ (1 ⊗ X) S_j = 0`) and `CenteredIns P VA VB j E`
  (D10: `S_jᴴ E = 0`), with closure lemmas; `CenteredTest.centeredIns` (`(1 ⊗ X) S_j` is a
  centered insertion) and `CenteredIns.adj_mulVec` (vector form).
* `LCHistoryAAux.sum_normSq_mulVec_of_isometry`: isometries preserve sums of squares.

## Conventions

* Tests are matrices `X : CMatrix (R × TC.Env P.L (LA ⊕ LB))` on the reference and the
  environment registers (the second factor of `midOp` and `postOp`).
* Supports are entrywise: `SuppLT t X` says
  `X (r, κ) (r', κ') = [κ j = κ' j for all j ≥ t] · X (r, cutEnv t κ) (r', cutEnv t κ')`, i.e.
  `X = X_{<t} ⊗ 1_{≥t}`.  For `t ≥ L` every test is `SuppLT t` (`suppLT_of_length_le`);
  `SuppLT 0 X` means that `X` acts on the reference only.
* Time indices are `t : ℕ`, slots are `j : Fin P.L`; slot `j` acts between the times `j` and
  `j + 1`.  "Blank from `τ`" refers to the registers `j ≥ τ` (blank at time `τ` in a run).
* Vectors are functions `Ω → ℂ`, inner products `star v ⬝ᵥ w`, squared norms
  `∑ ω, ‖v ω‖ ^ 2` (as in `LCPurified`).

## Deviations from the plans

* `CenteredTest` is the operator identity `S_jᴴ * liftRun X * S_j = 0`, without the plan's
  unused clause `∀ x, blank j x →` (as `S_j = S_j * blankProj j`, vanishing on blank vectors is
  the same identity).  The plan's `lift'` is `liftRun`.
* Added: `cutEnv`, `BlankFrom`, `KeepsBlank` (an insertion at slot `j` must leave the registers
  `j' > j` blank; otherwise the later slot operators are not isometric on its image and H2, C24
  fail), the intertwining lemmas and the closure lemmas.

## Use by later modules

* `LCHistory`: everything.
* `LCInsertions`: `CenteredIns`, `KeepsBlank`, `CenteredTest.centeredIns`, closure lemmas.
* `LCMarks` (C37): `liftRun_mul_slotOp`, `midOp_mul_liftRun`, `liftRun_mul_blankProj`,
  `SuppLT.mul`, `SuppLT.mono`.
* `LAppExceptional`, `LAppNormLow`, `LAppMarkW`, `LAppSupply`: `SuppLT`, `SuppLE`, `liftRun`,
  `lift`, `CenteredTest` and the closure lemmas.

## Proof route

* `cutEnv_cutEnv`: `funext`, `cutEnv_apply`, `split_ifs`, `omega`.
* `suppLT_one`: `Matrix.one_apply`, `Prod.ext_iff`; environments that agree on the registers
  `j ≥ t` and whose cuts agree are equal (`funext`, `cutEnv_apply`, case `j < t`).
* `SuppLT.mul`: entrywise (`Matrix.mul_apply`, `Fintype.sum_prod_type`).  Both sides are sums
  over the middle environment `κ''` restricted to `κ''` agreeing with `κ` (left side) resp. blank
  (right side) on the registers `j ≥ t`; the map `κ'' ↦ cutEnv t κ''` is a bijection between
  the two index sets (inverse: splice with `κ` on `j ≥ t`), `Finset.sum_bij'` or
  `Fintype.sum_equiv` after `Finset.sum_filter`.
* `SuppLT.conjTranspose`: `Matrix.conjTranspose_apply`, `hX` at the swapped arguments, `eq_comm`
  in the condition.
* `SuppLT.mono`: `cutEnv_cutEnv`; the condition for `t` splits into `j ≥ t'` and `t ≤ j < t'`.
* `liftRun_mulVec_apply`: `Matrix.mulVec`, `dotProduct`, `Fintype.sum_prod_type`,
  `liftRun_apply`, `Finset.sum_ite_eq`.
* `liftRun_mul_slotOp`: entrywise via `Matrix.mul_apply`, `liftRun_apply`, `slotOp_apply`,
  `Fintype.sum_prod_type`; both sides are
  `[m = m'] [κ j = none] (κ'' j).elim 0 (K · x'' x) · X (r'', cutEnv t κ'') (r, cutEnv t κ)` times
  `[κ'', κ agree on the registers ≥ t other than j]`, using
  `cutEnv t (Function.update κ j l) = cutEnv t κ` for `t ≤ j`.
* `liftRun_mul_blankProj`, `slotOp_mul_blankProj_of_ne`, `midOp_mul_blankProj`: entrywise;
  `blankProj` is diagonal (`Matrix.mul_diagonal`, `Matrix.diagonal_mul`), `hX` forces
  `κ j = κ' j` for `j ≥ t`; `slotOp_apply` with `Function.update_of_ne`.
* `keepsBlank_slotOp`: `slotOp_mul_blankProj_of_ne` for `k ≠ j`.
* `CenteredTest.mul_left`, `.mul_right`: `liftRun_mul`, `slotOp_conjTranspose_mul_liftRun`
  resp. `liftRun_mul_slotOp` at `t = j`, `Matrix.mul_assoc`.  `CenteredTest.conjTranspose`:
  `Matrix.conjTranspose_mul`, `liftRun_conjTranspose`, `Matrix.conjTranspose_conjTranspose`,
  `Matrix.conjTranspose_zero`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

namespace LCHistoryAAux

/-- An isometry preserves the sum of squares of a vector. -/
theorem sum_normSq_mulVec_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (v : n → ℂ) :
    ∑ i, ‖(V *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have key : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV,
      Matrix.vecMul_one]
  rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at key
  exact_mod_cast key

end LCHistoryAAux

/-! ### Cutting environments -/

section Cut

variable {L : ℕ} {Lab : Type}

/-- The environment `κ` with the registers `j ≥ t` blanked. -/
def cutEnv (t : ℕ) (κ : TC.Env L Lab) : TC.Env L Lab :=
  fun j => if (j : ℕ) < t then κ j else none

theorem cutEnv_apply (t : ℕ) (κ : TC.Env L Lab) (j : Fin L) :
    cutEnv t κ j = if (j : ℕ) < t then κ j else none :=
  rfl

theorem cutEnv_of_le (κ : TC.Env L Lab) {t : ℕ} (ht : L ≤ t) : cutEnv t κ = κ :=
  funext fun j => if_pos (lt_of_lt_of_le j.isLt ht)

theorem cutEnv_zero (κ : TC.Env L Lab) : cutEnv 0 κ = TC.Env.blank :=
  funext fun _ => if_neg (Nat.not_lt_zero _)

theorem cutEnv_cutEnv (κ : TC.Env L Lab) {t t' : ℕ} (h : t ≤ t') :
    cutEnv t (cutEnv t' κ) = cutEnv t κ := by
  funext j
  simp only [cutEnv_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · rfl

end Cut

/-! ### Supports of tests (LC D5) -/

section Supports

variable {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab]

/-- **Supported before `t`** (LC D5): the test `X` on the reference and the environment acts as
`1` on the environment registers `j ≥ t`, i.e. `X = X_{<t} ⊗ 1_{≥t}`. -/
def SuppLT (t : ℕ) (X : CMatrix (R × TC.Env L Lab)) : Prop :=
  ∀ (r r' : R) (κ κ' : TC.Env L Lab), X (r, κ) (r', κ') =
    if ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j then X (r, cutEnv t κ) (r', cutEnv t κ') else 0

/-- **Supported up to `t`** (LC D5): `X` acts as `1` on the environment registers `j > t`. -/
def SuppLE (t : ℕ) (X : CMatrix (R × TC.Env L Lab)) : Prop :=
  SuppLT (t + 1) X

theorem suppLE_iff {t : ℕ} {X : CMatrix (R × TC.Env L Lab)} : SuppLE t X ↔ SuppLT (t + 1) X :=
  Iff.rfl

theorem suppLT_zero (t : ℕ) : SuppLT t (0 : CMatrix (R × TC.Env L Lab)) :=
  fun _ _ _ _ => by simp

theorem suppLT_one [DecidableEq R] (t : ℕ) : SuppLT t (1 : CMatrix (R × TC.Env L Lab)) := by
  intro r r' κ κ'
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h]
    have heq : κ = κ' ↔ cutEnv t κ = cutEnv t κ' := by
      constructor
      · rintro rfl; rfl
      · intro hc
        funext j
        by_cases hj : (j : ℕ) < t
        · have := congrFun hc j
          simpa only [cutEnv_apply, if_pos hj] using this
        · exact h j (not_lt.mp hj)
    simp only [heq]
  · rw [if_neg h, if_neg]
    rintro ⟨_, rfl⟩
    exact h fun _ _ => rfl

theorem SuppLT.add {t : ℕ} {X Y : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X)
    (hY : SuppLT t Y) : SuppLT t (X + Y) := by
  intro r r' κ κ'
  rw [Matrix.add_apply, Matrix.add_apply, hX r r' κ κ', hY r r' κ κ']
  split_ifs <;> simp

theorem SuppLT.smul {t : ℕ} {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X) (c : ℂ) :
    SuppLT t (c • X) := by
  intro r r' κ κ'
  rw [Matrix.smul_apply, Matrix.smul_apply, hX r r' κ κ']
  split_ifs <;> simp

theorem SuppLT.neg {t : ℕ} {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X) :
    SuppLT t (-X) := by
  intro r r' κ κ'
  rw [Matrix.neg_apply, Matrix.neg_apply, hX r r' κ κ']
  split_ifs <;> simp

theorem SuppLT.sub {t : ℕ} {X Y : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X)
    (hY : SuppLT t Y) : SuppLT t (X - Y) := by
  intro r r' κ κ'
  rw [Matrix.sub_apply, Matrix.sub_apply, hX r r' κ κ', hY r r' κ κ']
  split_ifs <;> simp

theorem SuppLT.sum {ι : Type*} {t : ℕ} (s : Finset ι) {X : ι → CMatrix (R × TC.Env L Lab)}
    (hX : ∀ i ∈ s, SuppLT t (X i)) : SuppLT t (∑ i ∈ s, X i) :=
  Finset.sum_induction X (SuppLT t) (fun _ _ => SuppLT.add) (suppLT_zero t) hX

theorem SuppLT.mul [Fintype R] [Fintype Lab] {t : ℕ} {X Y : CMatrix (R × TC.Env L Lab)}
    (hX : SuppLT t X) (hY : SuppLT t Y) : SuppLT t (X * Y) := by
  intro r r' κ κ'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun r'' _ => ?_
    have hL : ∀ κ'' : TC.Env L Lab, X (r, κ) (r'', κ'') * Y (r'', κ'') (r', κ') =
        if ∀ j : Fin L, t ≤ (j : ℕ) → κ'' j = κ j then
          X (r, cutEnv t κ) (r'', cutEnv t κ'') * Y (r'', cutEnv t κ'') (r', cutEnv t κ')
        else 0 := by
      intro κ''
      rw [hX r r'' κ κ'', hY r'' r' κ'' κ']
      by_cases hκ : ∀ j : Fin L, t ≤ (j : ℕ) → κ'' j = κ j
      · rw [if_pos hκ, if_pos (fun j hj => (hκ j hj).symm),
          if_pos (fun j hj => (hκ j hj).trans (h j hj))]
      · rw [if_neg hκ, if_neg (fun h' => hκ fun j hj => (h' j hj).symm), zero_mul]
    have hR : ∀ κ₀ : TC.Env L Lab,
        X (r, cutEnv t κ) (r'', κ₀) * Y (r'', κ₀) (r', cutEnv t κ') =
        if ∀ j : Fin L, t ≤ (j : ℕ) → κ₀ j = none then
          X (r, cutEnv t κ) (r'', cutEnv t κ₀) * Y (r'', cutEnv t κ₀) (r', cutEnv t κ')
        else 0 := by
      intro κ₀
      rw [hX r r'' (cutEnv t κ) κ₀, hY r'' r' κ₀ (cutEnv t κ'),
        cutEnv_cutEnv κ le_rfl, cutEnv_cutEnv κ' le_rfl]
      by_cases hκ : ∀ j : Fin L, t ≤ (j : ℕ) → κ₀ j = none
      · have h1 : ∀ j : Fin L, t ≤ (j : ℕ) → cutEnv t κ j = κ₀ j := fun j hj => by
          rw [cutEnv_apply, if_neg (not_lt.mpr hj), hκ j hj]
        have h2 : ∀ j : Fin L, t ≤ (j : ℕ) → κ₀ j = cutEnv t κ' j := fun j hj => by
          rw [cutEnv_apply, if_neg (not_lt.mpr hj), hκ j hj]
        rw [if_pos hκ, if_pos h1, if_pos h2]
      · have h1 : ¬ ∀ j : Fin L, t ≤ (j : ℕ) → cutEnv t κ j = κ₀ j := fun h' =>
          hκ fun j hj => by
            have := h' j hj
            rw [cutEnv_apply, if_neg (not_lt.mpr hj)] at this
            exact this.symm
        rw [if_neg hκ, if_neg h1, zero_mul]
    rw [Finset.sum_congr rfl (fun κ'' _ => hL κ''), Finset.sum_congr rfl (fun κ₀ _ => hR κ₀),
      ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun κ'' _ => cutEnv t κ'') ?_ ?_ ?_ ?_
    · intro κ'' _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      rw [cutEnv_apply, if_neg (not_lt.mpr hj)]
    · intro κ₁ h₁ κ₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext j
      by_cases hj : (j : ℕ) < t
      · have := congrFun heq j
        simpa only [cutEnv_apply, if_pos hj] using this
      · exact (h₁ j (not_lt.mp hj)).trans (h₂ j (not_lt.mp hj)).symm
    · intro κ₀ h₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀
      refine ⟨fun j => if (j : ℕ) < t then κ₀ j else κ j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        exact if_neg (not_lt.mpr hj)
      · funext j
        simp only [cutEnv_apply]
        split_ifs with hj
        · rfl
        · exact (h₀ j (not_lt.mp hj)).symm
    · intro κ'' _
      rw [cutEnv_cutEnv κ'' le_rfl]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
    rw [hX r r'' κ κ'', hY r'' r' κ'' κ']
    by_cases h1 : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ'' j
    · rw [if_pos h1, if_neg (fun h2 => h fun j hj => (h1 j hj).trans (h2 j hj)), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem SuppLT.conjTranspose {t : ℕ} {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X) :
    SuppLT t Xᴴ := by
  intro r r' κ κ'
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hX r' r κ' κ]
  have hiff : (∀ j : Fin L, t ≤ (j : ℕ) → κ' j = κ j) ↔
      (∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j) :=
    forall₂_congr fun _ _ => eq_comm
  by_cases h : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

theorem SuppLT.mono {t t' : ℕ} {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X)
    (h : t ≤ t') : SuppLT t' X := by
  intro r r' κ κ'
  rw [hX r r' κ κ', hX r r' (cutEnv t' κ) (cutEnv t' κ'), cutEnv_cutEnv κ h, cutEnv_cutEnv κ' h]
  by_cases h1 : ∀ j : Fin L, t' ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h1]
    have hiff : (∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j) ↔
        (∀ j : Fin L, t ≤ (j : ℕ) → cutEnv t' κ j = cutEnv t' κ' j) := by
      constructor
      · intro h2 j hj
        simp only [cutEnv_apply]
        split_ifs
        · exact h2 j hj
        · rfl
      · intro h2 j hj
        by_cases hjt' : (j : ℕ) < t'
        · simpa only [cutEnv_apply, if_pos hjt'] using h2 j hj
        · exact h1 j (not_lt.mp hjt')
    by_cases h2 : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos h2, if_pos (hiff.mp h2)]
    · rw [if_neg h2, if_neg (mt hiff.mpr h2)]
  · rw [if_neg h1, if_neg]
    intro h2
    exact h1 fun j hj => h2 j (le_trans h hj)

/-- Every test is supported before `t ≥ L`. -/
theorem suppLT_of_length_le {t : ℕ} (ht : L ≤ t) (X : CMatrix (R × TC.Env L Lab)) :
    SuppLT t X := by
  intro r r' κ κ'
  have h : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j :=
    fun j hj => absurd (lt_of_lt_of_le j.isLt ht) (not_lt.mpr hj)
  rw [if_pos h, cutEnv_of_le κ ht, cutEnv_of_le κ' ht]

theorem SuppLE.suppLT {t : ℕ} {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLE t X) :
    SuppLT (t + 1) X :=
  hX

theorem SuppLT.suppLE {t : ℕ} {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLT t X) :
    SuppLE t X :=
  hX.mono (Nat.le_succ t)

end Supports

/-! ### Lifts of tests and intertwinings -/

section Lifts

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} {LA LB : Type}

/-- The test `X` on the run space: `1_{Fin D × Mem} ⊗ X` (the plan's `lift'`). -/
def liftRun (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : CMatrix (Omega P R LA LB) :=
  (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ X

/-- The test `X` on the output space: `1_{Out × Junk} ⊗ X` (LC §5.3 `lift`). -/
def lift (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : CMatrix (OmegaOut P R LA LB) :=
  (1 : CMatrix (Out × P.Junk)) ⊗ₖ X

theorem liftRun_apply (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (ω ω' : Omega P R LA LB) :
    liftRun P X ω ω' = if ω.1 = ω'.1 then X ω.2 ω'.2 else 0 := by
  simp only [liftRun, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

theorem lift_apply (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (ω ω' : OmegaOut P R LA LB) :
    lift P X ω ω' = if ω.1 = ω'.1 then X ω.2 ω'.2 else 0 := by
  simp only [lift, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

theorem liftRun_mulVec_apply [Fintype R] [Fintype LA] [Fintype LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB)))
    (v : Omega P R LA LB → ℂ) (x : Fin D × P.Mem) (q : R × TC.Env P.L (LA ⊕ LB)) :
    (liftRun P X *ᵥ v) (x, q) = ∑ q', X q q' * v (x, q') := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [liftRun_apply]
  · intro y _ hy
    exact Finset.sum_eq_zero fun q' _ => by simp [liftRun_apply, hy.symm]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem liftRun_one [DecidableEq R] [DecidableEq LA] [DecidableEq LB] :
    liftRun P (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 1 :=
  Matrix.one_kronecker_one

theorem liftRun_zero : liftRun P (0 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 0 :=
  Matrix.kronecker_zero _

theorem liftRun_add (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun P (X + Y) = liftRun P X + liftRun P Y :=
  Matrix.kronecker_add _ _ _

theorem liftRun_smul (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun P (c • X) = c • liftRun P X :=
  Matrix.kronecker_smul _ _ _

theorem liftRun_mul [Fintype R] [Fintype LA] [Fintype LB]
    (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun P (X * Y) = liftRun P X * liftRun P Y := by
  simp only [liftRun]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem liftRun_conjTranspose (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (liftRun P X)ᴴ = liftRun P Xᴴ := by
  simp only [liftRun]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem lift_one [DecidableEq R] [DecidableEq LA] [DecidableEq LB] :
    lift P (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 1 :=
  Matrix.one_kronecker_one

theorem lift_add (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (X + Y) = lift P X + lift P Y :=
  Matrix.kronecker_add _ _ _

theorem lift_smul (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (c • X) = c • lift P X :=
  Matrix.kronecker_smul _ _ _

theorem lift_mul [Fintype R] [Fintype LA] [Fintype LB]
    (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (X * Y) = lift P X * lift P Y := by
  simp only [lift]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem lift_conjTranspose (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (lift P X)ᴴ = lift P Xᴴ := by
  simp only [lift]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

end Lifts

section Intertwinings

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-- Tests commute with the unitaries between the calls. -/
theorem midOp_mul_liftRun (j : Fin P.L) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    midOp P R LA LB j * liftRun P X = liftRun P X * midOp P R LA LB j := by
  rw [midOp, liftRun, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- Tests intertwine with the decoding isometry: `post (1 ⊗ X) = (1 ⊗ X) post`. -/
theorem postOp_mul_liftRun (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    postOp P R LA LB * liftRun P X = lift P X * postOp P R LA LB := by
  rw [postOp, liftRun, lift, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem conjTranspose_midOp_mul_liftRun_mul_midOp (j : Fin P.L)
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (midOp P R LA LB j)ᴴ * liftRun P X * midOp P R LA LB j = liftRun P X := by
  rw [Matrix.mul_assoc, ← midOp_mul_liftRun, ← Matrix.mul_assoc, midOp_isometry, Matrix.one_mul]

/-- The base case of the suffix cancellation: `postᴴ (1 ⊗ X) post = 1 ⊗ X`. -/
theorem conjTranspose_postOp_mul_lift_mul_postOp (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (postOp P R LA LB)ᴴ * lift P X * postOp P R LA LB = liftRun P X := by
  rw [Matrix.mul_assoc, ← postOp_mul_liftRun, ← Matrix.mul_assoc, postOp_isometry,
    Matrix.one_mul]

private theorem cutEnv_update_of_le {L : ℕ} {Lab : Type} {t : ℕ} {j : Fin L}
    (hj : t ≤ (j : ℕ)) (κ : TC.Env L Lab) (v : Option Lab) :
    cutEnv t (Function.update κ j v) = cutEnv t κ := by
  funext k
  simp only [cutEnv_apply]
  split_ifs with hk
  · have hkj : k ≠ j := fun h => absurd (h ▸ hk) (not_lt.mpr hj)
    rw [Function.update_of_ne hkj]
  · rfl

omit [Fintype R] [DecidableEq R] [Fintype LA] [Fintype LB] in
private theorem suppLT_apply_update {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : SuppLT t X) {j : Fin P.L} (hj : t ≤ (j : ℕ)) (r r' : R)
    (κ κ' : TC.Env P.L (LA ⊕ LB)) (hκ : κ j = none) (v : Option (LA ⊕ LB)) :
    X (r', κ') (r, Function.update κ j v) =
      if κ' j = v then X (r', Function.update κ' j none) (r, κ) else 0 := by
  rw [hX r' r κ' (Function.update κ j v), hX r' r (Function.update κ' j none) κ,
    cutEnv_update_of_le hj κ v, cutEnv_update_of_le hj κ' none]
  by_cases hv : κ' j = v
  · rw [if_pos hv]
    have hiff : (∀ k : Fin P.L, t ≤ (k : ℕ) → κ' k = Function.update κ j v k) ↔
        (∀ k : Fin P.L, t ≤ (k : ℕ) → Function.update κ' j none k = κ k) := by
      constructor
      · intro h k hk
        by_cases hkj : k = j
        · subst hkj; simp [hκ]
        · simpa only [Function.update_of_ne hkj] using h k hk
      · intro h k hk
        by_cases hkj : k = j
        · subst hkj; simp [hv]
        · simpa only [Function.update_of_ne hkj] using h k hk
    by_cases h : ∀ k : Fin P.L, t ≤ (k : ℕ) → Function.update κ' j none k = κ k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  · rw [if_neg hv, if_neg]
    intro h
    have := h j hj
    rw [Function.update_self] at this
    exact hv this

/-- A test supported before `t` commutes with the slot operators of the slots `j ≥ t` (any
boxes). -/
theorem liftRun_mul_slotOp {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT t X)
    {j : Fin P.L} (hj : t ≤ (j : ℕ)) :
    liftRun P X * slotOp P R VA VB j = slotOp P R VA VB j * liftRun P X := by
  ext ⟨⟨x', m'⟩, r', κ'⟩ ⟨⟨x, m⟩, r, κ⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftRun_apply, slotOp_apply]
  have hLHS : ∑ a, ∑ b, ∑ r'', ∑ κ'',
      (if (x', m') = (a, b) then X (r', κ') (r'', κ'') else 0) *
      (if b = m ∧ r'' = r ∧ Function.update κ'' j none = κ then
        (κ'' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l a x
       else 0) =
      if m' = m then
        ∑ κ'', if Function.update κ'' j none = κ then
          X (r', κ') (r, κ'') *
            (κ'' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x
        else 0
      else 0 := by
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single r]
        · by_cases hm : m' = m
          · rw [if_pos hm]
            refine Finset.sum_congr rfl fun κ'' _ => ?_
            simp only [true_and, hm]
            split_ifs <;> simp
          · rw [if_neg hm]
            exact Finset.sum_eq_zero fun κ'' _ => by simp [hm]
        · intro r'' _ hr''
          exact Finset.sum_eq_zero fun κ'' _ => by simp [hr'']
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro b _ hb
        exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by simp [hb.symm]
      · intro hm'; exact absurd (Finset.mem_univ m') hm'
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r'' _ =>
        Finset.sum_eq_zero fun κ'' _ => by simp [ha.symm]
    · intro hx'; exact absurd (Finset.mem_univ x') hx'
  have hRHS : ∑ a, ∑ b, ∑ r'', ∑ κ'',
      (if m' = b ∧ r' = r'' ∧ Function.update κ' j none = κ'' then
        (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' a
       else 0) *
      (if (a, b) = (x, m) then X (r'', κ'') (r, κ) else 0) =
      if m' = m then
        (κ' j).elim 0 fun l =>
          P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x *
            X (r', Function.update κ' j none) (r, κ)
      else 0 := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single r']
        · rw [Finset.sum_eq_single (Function.update κ' j none)]
          · by_cases hm : m' = m
            · rw [if_pos hm, if_pos ⟨hm, rfl, rfl⟩, if_pos rfl]
              cases κ' j <;> simp
            · simp [hm]
          · intro κ'' _ hκ''
            simp [hκ''.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro r'' _ hr''
          exact Finset.sum_eq_zero fun κ'' _ => by simp [hr''.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro b _ hb
        exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r'' _ =>
        Finset.sum_eq_zero fun κ'' _ => by simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hLHS, hRHS]
  by_cases hm : m' = m
  · rw [if_pos hm, if_pos hm]
    by_cases hκ : κ j = none
    · cases hκ' : κ' j with
      | none =>
        simp only [Option.elim_none]
        refine Finset.sum_eq_zero fun κ'' _ => ?_
        split_ifs with hupd
        · cases hκ'' : κ'' j with
          | none => simp
          | some l =>
            have hκ''eq : κ'' = Function.update κ j (some l) := by
              funext k
              by_cases hkj : k = j
              · subst hkj; simp [hκ'']
              · have := congrFun hupd k
                simpa only [Function.update_of_ne hkj] using this
            simp [hκ''eq, suppLT_apply_update P hX hj r r' κ κ' hκ (some l), hκ']
        · rfl
      | some l₀ =>
        simp only [Option.elim_some]
        rw [Finset.sum_eq_single (Function.update κ j (some l₀))]
        · have hupd : Function.update (Function.update κ j (some l₀)) j none = κ := by
            rw [Function.update_idem]
            exact Function.update_eq_self_iff.mpr hκ.symm
          rw [if_pos hupd, Function.update_self, Option.elim_some,
            suppLT_apply_update P hX hj r r' κ κ' hκ (some l₀), if_pos hκ', mul_comm]
        · intro κ'' _ hne
          split_ifs with hupd
          · cases hκ'' : κ'' j with
            | none => simp
            | some l =>
              have hκ''eq : κ'' = Function.update κ j (some l) := by
                funext k
                by_cases hkj : k = j
                · subst hkj; simp [hκ'']
                · have := congrFun hupd k
                  simpa only [Function.update_of_ne hkj] using this
              have hl : l₀ ≠ l := fun hl => hne (by subst hl; exact hκ''eq)
              simp [hκ''eq, suppLT_apply_update P hX hj r r' κ κ' hκ (some l), hκ', hl]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hlhs : ∑ κ'', (if Function.update κ'' j none = κ then
          X (r', κ') (r, κ'') *
            (κ'' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x
        else 0) = 0 :=
        Finset.sum_eq_zero fun κ'' _ => by
          rw [if_neg]
          intro hupd
          have := congrFun hupd j
          rw [Function.update_self] at this
          exact hκ this.symm
      rw [hlhs]
      have hX0 : X (r', Function.update κ' j none) (r, κ) = 0 := by
        rw [hX r' r (Function.update κ' j none) κ, if_neg]
        intro hall
        have := hall j hj
        rw [Function.update_self] at this
        exact hκ this.symm
      rw [hX0]
      cases κ' j <;> simp
  · rw [if_neg hm, if_neg hm]

theorem slotOp_conjTranspose_mul_liftRun {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : SuppLT t X) {j : Fin P.L} (hj : t ≤ (j : ℕ)) :
    (slotOp P R VA VB j)ᴴ * liftRun P X = liftRun P X * (slotOp P R VA VB j)ᴴ := by
  have h := congrArg Matrix.conjTranspose (liftRun_mul_slotOp P VA VB hX.conjTranspose hj)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, liftRun_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h

/-- A test supported before `t` commutes with the blank projectors of the registers `j ≥ t`. -/
theorem liftRun_mul_blankProj {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : SuppLT t X) {j : Fin P.L} (hj : t ≤ (j : ℕ)) :
    liftRun P X * blankProj P R LA LB j = blankProj P R LA LB j * liftRun P X := by
  ext ω' ω
  simp only [blankProj, Matrix.mul_diagonal, Matrix.diagonal_mul, liftRun_apply]
  by_cases h : ω'.2.2 j = ω.2.2 j
  · rw [h]
    split_ifs <;> simp
  · have hX0 : X ω'.2 ω.2 = 0 := by
      rw [hX ω'.2.1 ω.2.1 ω'.2.2 ω.2.2, if_neg]
      intro hall
      exact h (hall j hj)
    simp [hX0]

/-- The slot operator of slot `j` commutes with the blank projector of another register. -/
theorem slotOp_mul_blankProj_of_ne {j k : Fin P.L} (hkj : k ≠ j) :
    slotOp P R VA VB j * blankProj P R LA LB k = blankProj P R LA LB k * slotOp P R VA VB j := by
  ext ω' ω
  simp only [blankProj, Matrix.mul_diagonal, Matrix.diagonal_mul, slotOp_apply]
  by_cases h : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2
  · have hk : ω.2.2 k = ω'.2.2 k := by
      have := congrFun h.2.2 k
      simpa only [Function.update_of_ne hkj] using this.symm
    rw [if_pos h, hk]
    split_ifs <;> simp
  · rw [if_neg h]
    simp

theorem midOp_mul_blankProj (j k : Fin P.L) :
    midOp P R LA LB j * blankProj P R LA LB k = blankProj P R LA LB k * midOp P R LA LB j := by
  ext ω' ω
  simp only [blankProj, Matrix.mul_diagonal, Matrix.diagonal_mul, midOp, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  by_cases h : ω'.2 = ω.2
  · rw [if_pos h, h]
    split_ifs <;> simp
  · rw [if_neg h]
    simp

/-! ### Blank registers, local insertions, centered tests and insertions -/

/-- The vector `x` is **blank from `τ`**: its environment registers `j ≥ τ` are blank. -/
def BlankFrom (τ : ℕ) (x : Omega P R LA LB → ℂ) : Prop :=
  ∀ j : Fin P.L, τ ≤ (j : ℕ) → blankProj P R LA LB j *ᵥ x = x

/-- The operator `E` (an insertion at slot `j`) **keeps the later registers blank**: it maps
vectors blank from `j` to vectors blank from `j + 1`. -/
def KeepsBlank (j : Fin P.L) (E : CMatrix (Omega P R LA LB)) : Prop :=
  ∀ x : Omega P R LA LB → ℂ, BlankFrom P j x → BlankFrom P ((j : ℕ) + 1) (E *ᵥ x)

/-- **A centered test** (LC D10): `S_jᴴ (1 ⊗ X) S_j = 0` for the slot operator `S_j` of the
boxes `VA`, `VB` (used with `SuppLE j X`). -/
def CenteredTest (j : Fin P.L) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : Prop :=
  (slotOp P R VA VB j)ᴴ * liftRun P X * slotOp P R VA VB j = 0

/-- **A centered insertion** (LC D10): the operator `E` replacing `S_j` satisfies
`S_jᴴ E = 0`. -/
def CenteredIns (j : Fin P.L) (E : CMatrix (Omega P R LA LB)) : Prop :=
  (slotOp P R VA VB j)ᴴ * E = 0

/-- The registers `j ≥ t` of the history `v(t)` are blank. -/
theorem history_blankFrom (ψ : In × R → ℂ) (t : ℕ) : BlankFrom P t (history P VA VB ψ t) :=
  fun _ hj => blankProj_mulVec_history P VA VB ψ hj

/-- Slot operators (of any boxes) keep the later registers blank. -/
theorem keepsBlank_slotOp (j : Fin P.L) : KeepsBlank P j (slotOp P R VA VB j) := fun x hx k hk => by
  have hkj : k ≠ j := fun h => by subst h; exact absurd hk (Nat.not_succ_le_self _)
  rw [Matrix.mulVec_mulVec, ← slotOp_mul_blankProj_of_ne P VA VB hkj, ← Matrix.mulVec_mulVec,
    hx k (Nat.le_of_succ_le hk)]

end Intertwinings

/-! ### Closure lemmas -/

section Closure

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  {P : TC.Protocol D In Out} {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}

theorem blankFrom_zero {τ : ℕ} : BlankFrom P τ (0 : Omega P R LA LB → ℂ) :=
  fun _ _ => Matrix.mulVec_zero _

theorem BlankFrom.add {τ : ℕ} {x y : Omega P R LA LB → ℂ} (hx : BlankFrom P τ x)
    (hy : BlankFrom P τ y) : BlankFrom P τ (x + y) := fun j hj => by
  rw [Matrix.mulVec_add, hx j hj, hy j hj]

theorem BlankFrom.smul {τ : ℕ} {x : Omega P R LA LB → ℂ} (hx : BlankFrom P τ x) (c : ℂ) :
    BlankFrom P τ (c • x) := fun j hj => by
  rw [Matrix.mulVec_smul, hx j hj]

theorem BlankFrom.sum {ι : Type*} {τ : ℕ} (s : Finset ι) {x : ι → Omega P R LA LB → ℂ}
    (hx : ∀ i ∈ s, BlankFrom P τ (x i)) : BlankFrom P τ (∑ i ∈ s, x i) :=
  Finset.sum_induction x (BlankFrom P τ) (fun _ _ => BlankFrom.add) blankFrom_zero hx

theorem BlankFrom.mono {τ τ' : ℕ} {x : Omega P R LA LB → ℂ} (hx : BlankFrom P τ x)
    (h : τ ≤ τ') : BlankFrom P τ' x :=
  fun j hj => hx j (le_trans h hj)

theorem blankFrom_of_length_le {τ : ℕ} (h : P.L ≤ τ) (x : Omega P R LA LB → ℂ) :
    BlankFrom P τ x :=
  fun j hj => absurd (lt_of_lt_of_le j.isLt h) (not_lt.mpr hj)

theorem BlankFrom.midOp_mulVec {τ : ℕ} {x : Omega P R LA LB → ℂ} (hx : BlankFrom P τ x)
    (j : Fin P.L) : BlankFrom P τ (midOp P R LA LB j *ᵥ x) := fun k hk => by
  rw [Matrix.mulVec_mulVec, ← midOp_mul_blankProj, ← Matrix.mulVec_mulVec, hx k hk]

theorem BlankFrom.liftRun_mulVec {τ : ℕ} {x : Omega P R LA LB → ℂ} (hx : BlankFrom P τ x)
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT τ X) :
    BlankFrom P τ (liftRun P X *ᵥ x) := fun k hk => by
  rw [Matrix.mulVec_mulVec, ← liftRun_mul_blankProj P hX hk, ← Matrix.mulVec_mulVec, hx k hk]

theorem KeepsBlank.add {j : Fin P.L} {E F : CMatrix (Omega P R LA LB)} (hE : KeepsBlank P j E)
    (hF : KeepsBlank P j F) : KeepsBlank P j (E + F) := fun x hx => by
  rw [Matrix.add_mulVec]
  exact (hE x hx).add (hF x hx)

theorem KeepsBlank.smul {j : Fin P.L} {E : CMatrix (Omega P R LA LB)} (hE : KeepsBlank P j E)
    (c : ℂ) : KeepsBlank P j (c • E) := fun x hx => by
  rw [Matrix.smul_mulVec]
  exact (hE x hx).smul c

theorem keepsBlank_zero (j : Fin P.L) : KeepsBlank P j (0 : CMatrix (Omega P R LA LB)) :=
  fun x _ => by
    rw [Matrix.zero_mulVec]
    exact blankFrom_zero

theorem KeepsBlank.liftRun_mul {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : KeepsBlank P j E) {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : SuppLT ((j : ℕ) + 1) X) : KeepsBlank P j (liftRun P X * E) := fun x hx => by
  rw [← Matrix.mulVec_mulVec]
  exact (hE x hx).liftRun_mulVec hX

theorem KeepsBlank.mul_liftRun {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : KeepsBlank P j E) {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT (j : ℕ) X) :
    KeepsBlank P j (E * liftRun P X) := fun x hx => by
  rw [← Matrix.mulVec_mulVec]
  exact hE _ (hx.liftRun_mulVec hX)

theorem KeepsBlank.midOp_mul {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : KeepsBlank P j E) (k : Fin P.L) : KeepsBlank P j (midOp P R LA LB k * E) :=
  fun x hx => by
    rw [← Matrix.mulVec_mulVec]
    exact (hE x hx).midOp_mulVec k

theorem CenteredTest.add {j : Fin P.L} {X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : CenteredTest P VA VB j X) (hY : CenteredTest P VA VB j Y) :
    CenteredTest P VA VB j (X + Y) := by
  unfold CenteredTest at hX hY ⊢
  rw [liftRun_add, Matrix.mul_add, Matrix.add_mul, hX, hY, add_zero]

theorem CenteredTest.smul {j : Fin P.L} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : CenteredTest P VA VB j X) (c : ℂ) : CenteredTest P VA VB j (c • X) := by
  unfold CenteredTest at hX ⊢
  rw [liftRun_smul, Matrix.mul_smul, Matrix.smul_mul, hX, smul_zero]

theorem centeredTest_zero (j : Fin P.L) :
    CenteredTest P VA VB j (0 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) := by
  unfold CenteredTest
  rw [liftRun_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- A centered test stays centered after multiplying by a test supported before `j` on the
left. -/
theorem CenteredTest.mul_left {j : Fin P.L} {X Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : CenteredTest P VA VB j X) (hZ : SuppLT (j : ℕ) Z) :
    CenteredTest P VA VB j (Z * X) := by
  unfold CenteredTest at hX ⊢
  rw [liftRun_mul, ← Matrix.mul_assoc, slotOp_conjTranspose_mul_liftRun P VA VB hZ le_rfl,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (slotOp P R VA VB j)ᴴ, hX,
    Matrix.mul_zero]

theorem CenteredTest.mul_right {j : Fin P.L} {X Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : CenteredTest P VA VB j X) (hZ : SuppLT (j : ℕ) Z) :
    CenteredTest P VA VB j (X * Z) := by
  unfold CenteredTest at hX ⊢
  rw [liftRun_mul, Matrix.mul_assoc, Matrix.mul_assoc, liftRun_mul_slotOp P VA VB hZ le_rfl,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, Matrix.zero_mul]

theorem CenteredTest.conjTranspose {j : Fin P.L} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : CenteredTest P VA VB j X) : CenteredTest P VA VB j Xᴴ := by
  unfold CenteredTest at hX ⊢
  have h := congrArg Matrix.conjTranspose hX
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, liftRun_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h
  exact h

/-- `(1 ⊗ X) S_j` is a centered insertion for a centered test `X`. -/
theorem CenteredTest.centeredIns {j : Fin P.L} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : CenteredTest P VA VB j X) :
    CenteredIns P VA VB j (liftRun P X * slotOp P R VA VB j) := by
  unfold CenteredIns
  rw [← Matrix.mul_assoc]
  exact hX

theorem CenteredIns.add {j : Fin P.L} {E F : CMatrix (Omega P R LA LB)}
    (hE : CenteredIns P VA VB j E) (hF : CenteredIns P VA VB j F) :
    CenteredIns P VA VB j (E + F) := by
  unfold CenteredIns at hE hF ⊢
  rw [Matrix.mul_add, hE, hF, add_zero]

theorem CenteredIns.smul {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : CenteredIns P VA VB j E) (c : ℂ) : CenteredIns P VA VB j (c • E) := by
  unfold CenteredIns at hE ⊢
  rw [Matrix.mul_smul, hE, smul_zero]

theorem centeredIns_zero (j : Fin P.L) : CenteredIns P VA VB j (0 : CMatrix (Omega P R LA LB)) :=
  Matrix.mul_zero _

theorem CenteredIns.mul_right {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : CenteredIns P VA VB j E) (F : CMatrix (Omega P R LA LB)) :
    CenteredIns P VA VB j (E * F) := by
  unfold CenteredIns at hE ⊢
  rw [← Matrix.mul_assoc, hE, Matrix.zero_mul]

/-- A centered insertion stays centered after a test supported before `j` on the left. -/
theorem CenteredIns.liftRun_mul {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : CenteredIns P VA VB j E) {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (j : ℕ) Z) : CenteredIns P VA VB j (liftRun P Z * E) := by
  unfold CenteredIns at hE ⊢
  rw [← Matrix.mul_assoc, slotOp_conjTranspose_mul_liftRun P VA VB hZ le_rfl, Matrix.mul_assoc,
    hE, Matrix.mul_zero]

/-- The vector form of centering: `S_jᴴ (E y) = 0`. -/
theorem CenteredIns.adj_mulVec {j : Fin P.L} {E : CMatrix (Omega P R LA LB)}
    (hE : CenteredIns P VA VB j E) (y : Omega P R LA LB → ℂ) :
    (slotOp P R VA VB j)ᴴ *ᵥ (E *ᵥ y) = 0 := by
  unfold CenteredIns at hE
  rw [Matrix.mulVec_mulVec, hE, Matrix.zero_mulVec]

end Closure

end

end Indefinite.LC
