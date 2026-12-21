import Indefinite.LCHistoryA

/-!
# Lower core: runs with insertions and the cancellations (`LCHistory`)

Runs of the purified model in which some slots use given operators instead of the slot operators
(insertions, LC D5), the suffix cancellation (H2), the vanishing of the cross terms at the last
position (C24), the prefix inequality (H5 = LApp [L22]) and the norm bound for sums over chains of
centered contractions (LApp `norm_sum_chains_le`).  The operator language (supports `SuppLT`,
`SuppLE`, lifts `liftRun`, `lift`, `BlankFrom`, `KeepsBlank`, `CenteredTest`, `CenteredIns`) is
in `LCHistoryA`, which this file imports; later modules import this file.

**Paper.**  Section 3 (`lower.tex`, `sec:causal`): in each cross term the operations after the
later call cancel ("cancel backwards"), and a centered test at the last position makes the term
vanish.  Appendix B (`force.tex`, `app:variation`): all operations after the last insertion
cancel; a centered last insertion makes the term zero and makes summands with different last
positions orthogonal.  Appendix D (`weights.tex`, `app:derivlow`, `eq:prefix`):
`‖D_t z(t)‖² ≤ ‖D_t z(end)‖²` for a vector propagated by the circuit with centered increments, if
`D_t` acts only on references and environments through `t`.  Appendix A (`bit.tex`,
`sec:bitprecision`): contractions with `T†J = 0` inserted at increasing positions; grouping by the
last position and induction bound the norm of the sum.

**Plan.**  Tier C outline Part 5.2 (row `LCHistory`: deps `LCPurified`; adds
`norm_sum_chains_le` and LApp's `prefix_ineq` (= H5)), R11 (both go to `LCHistory`), 3.2 and 3.3.
Source: lower-bound outline D5 (runs with insertions), D10, H2, H5, C24 and §5.3 entry
`LCHistory` (`runWith`, `suffix_cancel`, `test_last`, `insertion_last`, `orthogonal_last`,
`prefix_le`); lower-bound appendix outline `LAppCancel` ([F8] `cancel_backwards`,
`centered_last_vanishes` = `insertion_last`, `orthogonal_distinct_last` = `orthogonal_last`,
[L22] `prefix_ineq`, `norm_sum_chains_le`).

## Contents

* Insertions: `insOps P VA VB ins j` (`E` if `ins j = some E`, else `S_j`),
  `runHist P VA VB ins ψ t` (the history with insertions), `runWith P VA VB ins ψ` (D5, §5.3: the
  purified output of the run with insertions, `finalWith P (insOps P VA VB ins) ψ`),
  `insAt P j E` (one insertion), `chainIns P J τ` (the insertions `J i` at the slots `i ∈ τ`),
  `InsLocal P ins` (every insertion keeps the later registers blank).  Lemmas: `runHist_succ`,
  `runHist_congr`, `runHist_none`, `runWith_none`, `insOps_of_eq_none`, `insOps_of_eq_some`,
  `runHist_blankFrom`, `insLocal_none`, `insLocal_insAt`, `insLocal_chainIns`.
* Suffixes: `runFrom P S τ x t` (the vector `x` at time `τ`, then the slots `τ ≤ j < t` with the
  slot operators `S`) and `propagate P VA VB τ x` (the plan's `U_{≥τ}`: the slots `j ≥ τ` and
  `post`); `historyWith_eq_runFrom`, `runFrom_start_succ`, `propagate_succ`,
  `propagate_of_length_le`, `runWith_eq_propagate`, `final_eq_propagate`.
* H2 `suffix_cancel`; LApp [F8] `cancel_backwards` (runs with insertions) and
  `cancel_backwards_final` (the purified output).
* C24: `test_last` (a), `insertion_last` (b), `orthogonal_last` (c).
* H5: `prefix_le` (in the run space, times `τ₀ ≤ τ ≤ P.L`) and LApp [L22] `prefix_ineq` (the end
  point after `post`).
* LApp `norm_sum_chains_le`: `‖Σ_{τ ∈ C} runWith (chainIns J τ) ψ‖² ≤ |C| ‖ψ‖²`.

## Conventions

* As in `LCPurified` and `LCHistoryA`: vectors are functions `Ω → ℂ`, inner products
  `star v ⬝ᵥ w`, squared norms `∑ ω, ‖v ω‖ ^ 2`; slot `j : Fin P.L` acts between the times `j` and
  `j + 1`, and for a slot `t` the next time is written `(t : ℕ) + 1`.
* Tests are `X : CMatrix (R × TC.Env P.L (LA ⊕ LB))`, applied as `liftRun P X` on `Omega` and as
  `lift P X` on `OmegaOut`.
* "No insertion at the slots `j ≥ τ`" is `∀ j : Fin P.L, τ ≤ (j : ℕ) → ins j = none` (for a slot
  `t`: `t ≤ j`; after a slot `i`: `i < j`).
* Every cancellation assumes isometric boxes (`hA : VAᴴ * VA = 1`, `hB : VBᴴ * VB = 1`).

## Deviations from the plans

* H2 (`suffix_cancel`) is stated for a start time `τ` with `SuppLT τ X` and `BlankFrom P τ y`
  (the plan's `SuppLE t` is `τ = t + 1`); only the second vector must be blank, because
  `U_{≥τ}ᴴ (lift X) U_{≥τ} = (liftRun X) ∏_{k ≥ τ} blankProj k`.
* C24 and `cancel_backwards` allow different inputs `ψ₁`, `ψ₂` for the two runs.  Locality
  (`InsLocal`) is a new hypothesis, assumed for the second run (both runs in `orthogonal_last`):
  an insertion that fills a later register would make the later slot operators vanish on it.
* C24 (b) needs the test to be `SuppLT i` (supported before the inserted slot `i`): a test acting
  on register `i` can rotate the centered insertion back into the range of `S_i`.
* C24 (c) `orthogonal_last` is symmetric: centered last insertions at two different slots, test
  `SuppLT (max i₁ i₂)`.
* H5 has explicit increments: `z (t + 1) = midOp t (S_t z t + w t)` with `S_tᴴ w t = 0` (vector
  form; `CenteredIns.adj_mulVec` gives it for `w t = E_t y_t`) and `z t` blank at register `t`,
  for the slots `t ≥ τ₀`; the test is `SuppLT τ₀ Y` (the plan's `SuppLE t` with `τ₀ = t + 1`).
  `prefix_le` compares the times `τ₀ ≤ τ ≤ P.L` in the run space; `prefix_ineq` compares `τ₀`
  with the output after `post` (LApp [L22], squared norms).  The test is called `Y` (`D` is the
  dimension).
* `norm_sum_chains_le`: chains are `Finset`s of slots; the contraction `J i` depends on the slot
  only, is centered (`CenteredIns`), keeps the later registers blank (`KeepsBlank`), and does not
  increase sums of squares on vectors blank from `i`; the bound is stated with squared norms.
* LApp `LAppCancel` names: `purify` is `final`, `prefixVec t` is `history t`, `slotIso` is
  `slotOp`, `insertAt s E` is `runWith (insAt P s E)`, `insertChain τ` is
  `runWith (chainIns P J τ)`, `ActsUpTo` is `SuppLT`/`SuppLE`, `Centered` is `CenteredIns`.
* Added: `insOps`, `runHist`, `insAt`, `chainIns`, `InsLocal`, `runFrom`, `propagate` and their
  lemmas, `cancel_backwards_final`.

## Use by later modules

* `LCInsertions` (L1–L4, H6): `runWith`, `insOps`, `insAt`, `InsLocal`, `insertion_last`,
  `orthogonal_last`, `cancel_backwards` (and `LCHistoryA`'s centering algebra).
* `LCMarks` (C36–C37): `cancel_backwards_final`, `test_last`, `final_eq_propagate`.
* `LAppExceptional` ([L7], trace out everything after `s_a`): `cancel_backwards_final`.
* `LAppNormLow` ([L23]): `test_last` (orthogonality over `t`), `prefix_le`, `prefix_ineq`.
* `LAppMarkW` (`BL_prefix_le`): `prefix_ineq` with sums of centered tests.
* `LAppSupply` ([H24] `eq_deriv`): `prefix_ineq`, `cancel_backwards`, `norm_sum_chains_le`.

## Proof route

* `insLocal_insAt`, `insLocal_chainIns`: unfold, `split_ifs at h`, `Option.some.inj`.
* `runHist_blankFrom`: induction on `t`.  Base: `initVec` vanishes off the blank environment
  (`blankProj_mulVec_apply`, `TC.Env.blank`).  Step `t < P.L`: `runHist_succ`; `insOps` is either
  `hins` or `insOps_of_eq_none` with `keepsBlank_slotOp`; then `BlankFrom.midOp_mulVec`.
  Step `t ≥ P.L`: `blankFrom_of_length_le`.
* `historyWith_eq_runFrom`: `Nat.le_induction` on `t ≥ τ`; `runFrom_of_le` at `t = τ`;
  `historyWith_succ`, `runFrom_succ`, `h` for `t < P.L`; the `_succ_of_le` lemmas for `t ≥ P.L`.
* `runFrom_start_succ`: `Nat.le_induction` on `t ≥ τ + 1`; base `runFrom_succ` at `t = τ`,
  `runFrom_of_le`; steps as in `historyWith_eq_runFrom`.
* `runWith_eq_propagate`: if `τ ≤ P.L`: `runWith_def`, `historyWith_eq_runFrom` with
  `insOps_of_eq_none`; else `runHist_of_le` and `propagate_of_length_le`.
* `suffix_cancel`: show `∀ x y, BlankFrom P τ' y → ⟨propagate τ' x, lift X (propagate τ' y)⟩ =
  ⟨x, liftRun X y⟩` for `τ ≤ τ'` by downward induction on `τ'` (induction on `P.L - τ'`).
  `τ' ≥ P.L`: `propagate_of_length_le`, `Matrix.star_mulVec`, `Matrix.dotProduct_mulVec`,
  `Matrix.vecMul_vecMul`, `conjTranspose_postOp_mul_lift_mul_postOp`.  `τ' < P.L`:
  `propagate_succ`; the hypothesis at `τ' + 1` (the vector `midOp (S y)` is blank from `τ' + 1`
  by `keepsBlank_slotOp` and `BlankFrom.midOp_mulVec`); then
  `conjTranspose_midOp_mul_liftRun_mul_midOp`, `slotOp_conjTranspose_mul_liftRun` and
  `liftRun_mul_slotOp` (with `SuppLT.mono`), `slotOp_adj_mul`, `liftRun_mul_blankProj` and
  `hy` at `τ'`.
* `test_last`: `cancel_backwards` at `τ = t + 1`; `runHist_succ`, `insOps_of_eq_none` at `t`;
  move `midOp` and `S_t` across (`Matrix.star_mulVec`, `Matrix.dotProduct_mulVec`,
  `Matrix.vecMul_vecMul`, `Matrix.mulVec_mulVec`, `conjTranspose_midOp_mul_liftRun_mul_midOp`);
  then `hc`.
* `insertion_last`: as `test_last` with `SuppLT.mono` to `i + 1`, `insOps_of_eq_some` for the
  second run, `slotOp_conjTranspose_mul_liftRun` at `t = i` and `hE`.
* `orthogonal_last`: `lt_or_gt_of_ne`.  `i₁ < i₂`: `insertion_last` (`SuppLT.mono` to `max`).
  `i₂ < i₁`: conjugate (`star v ⬝ᵥ (M *ᵥ w) = star (star w ⬝ᵥ (Mᴴ *ᵥ v))`,
  `lift_conjTranspose`) and `insertion_last` for `Xᴴ` (`SuppLT.conjTranspose`).
* `prefix_le`: `Nat.le_induction` on `τ ≥ τ₀`.  Step at a slot `t`, with `Y' = liftRun P Y`:
  `‖Y' z (t + 1)‖² = ‖Y' z t‖² + ‖Y' w t‖²`, from `midOp_mul_liftRun` and
  `LCHistoryAAux.sum_normSq_mulVec_of_isometry` (`midOp_isometry`); the cross term
  `⟨Y' S_t z, Y' w⟩ = ⟨Y' z, Y'ᴴ Y' S_tᴴ w⟩ = 0` (`liftRun_conjTranspose`, `liftRun_mul`,
  `SuppLT.mul`, `slotOp_conjTranspose_mul_liftRun`, `liftRun_mul_slotOp`, `hw`); and
  `‖Y' S_t z‖² = ‖Y' z‖²` (`slotOp_adj_mul`, `liftRun_mul_blankProj`, `hzb`); expand the
  squares with `LCPurifiedAux.star_dotProduct_self`.
* `norm_sum_chains_le`: `postOp_isometry` reduces to time `P.L`.  Claim by induction on
  `t ≤ P.L`: for every `C` whose chains lie in `{j | j < t}`,
  `‖Σ_{τ ∈ C} runHist (chainIns J τ) ψ t‖² ≤ |C| ‖ψ‖²`.  Base `t = 0`: `C ⊆ {∅}`, and
  `history_inner` at `0`.  Step: split `C` by `t ∈ τ` (`Finset.filter`); the chains containing
  `t` map injectively by `Finset.erase t` (`Finset.card_image_of_injOn`), and `runHist_congr`
  (the history at `t` does not see slot `t`); with `a`, `b` the two sums at time `t`:
  `‖midOp (S_t a + J_t b)‖² = ‖a‖² + ‖J_t b‖² ≤ ‖a‖² + ‖b‖²` by `midOp_isometry`, `hJc`
  (cross term), `slotOp_adj_mul` and `a` blank at `t` (`runHist_blankFrom`, `BlankFrom.sum`,
  `insLocal_chainIns`), and `hJn` (`b` blank from `t`).
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

section Runs

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-! ### Runs with insertions (LC D5) -/

/-- The slot operators of the run with the insertions `ins`: `E` at a slot `j` with
`ins j = some E`, the slot operator `S_j` of the boxes `VA`, `VB` at the other slots. -/
def insOps (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (j : Fin P.L) :
    CMatrix (Omega P R LA LB) :=
  (ins j).getD (slotOp P R VA VB j)

/-- The history of the run with the insertions `ins`: `v(0) = initVec ψ`,
`v(t+1) = midOp t (E_t v(t))` with `E_t = insOps P VA VB ins t`. -/
def runHist (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (ψ : In × R → ℂ) (t : ℕ) :
    Omega P R LA LB → ℂ :=
  historyWith P (insOps P VA VB ins) ψ t

/-- **The run with insertions** (LC D5, §5.3 `runWith`): the purified output of the run that uses
the operator `E` instead of `S_j` at every slot `j` with `ins j = some E`. -/
def runWith (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (ψ : In × R → ℂ) :
    OmegaOut P R LA LB → ℂ :=
  finalWith P (insOps P VA VB ins) ψ

/-- A single insertion: `E` at slot `j`. -/
def insAt (j : Fin P.L) (E : CMatrix (Omega P R LA LB)) :
    Fin P.L → Option (CMatrix (Omega P R LA LB)) :=
  fun i => if i = j then some E else none

/-- The insertions of a chain `τ`: `J i` at the slots `i ∈ τ`. -/
def chainIns (J : Fin P.L → CMatrix (Omega P R LA LB)) (τ : Finset (Fin P.L)) :
    Fin P.L → Option (CMatrix (Omega P R LA LB)) :=
  fun i => if i ∈ τ then some (J i) else none

/-- **Local insertions**: every insertion keeps the later registers blank. -/
def InsLocal (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) : Prop :=
  ∀ (j : Fin P.L) (E : CMatrix (Omega P R LA LB)), ins j = some E → KeepsBlank P j E

omit [Fintype R] [Fintype LA] [Fintype LB] in
theorem insOps_of_eq_none {ins : Fin P.L → Option (CMatrix (Omega P R LA LB))} {j : Fin P.L}
    (h : ins j = none) : insOps P VA VB ins j = slotOp P R VA VB j := by
  simp only [insOps, h, Option.getD_none]

omit [Fintype R] [Fintype LA] [Fintype LB] in
theorem insOps_of_eq_some {ins : Fin P.L → Option (CMatrix (Omega P R LA LB))} {j : Fin P.L}
    {E : CMatrix (Omega P R LA LB)} (h : ins j = some E) : insOps P VA VB ins j = E := by
  simp only [insOps, h, Option.getD_some]

theorem runHist_def (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (ψ : In × R → ℂ)
    (t : ℕ) : runHist P VA VB ins ψ t = historyWith P (insOps P VA VB ins) ψ t :=
  rfl

@[simp] theorem runHist_zero (ins : Fin P.L → Option (CMatrix (Omega P R LA LB)))
    (ψ : In × R → ℂ) : runHist P VA VB ins ψ 0 = initVec P LA LB ψ :=
  rfl

theorem runHist_succ (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (ψ : In × R → ℂ)
    {t : ℕ} (ht : t < P.L) :
    runHist P VA VB ins ψ (t + 1) =
      midOp P R LA LB ⟨t, ht⟩ *ᵥ (insOps P VA VB ins ⟨t, ht⟩ *ᵥ runHist P VA VB ins ψ t) :=
  historyWith_succ P (insOps P VA VB ins) ψ ht

theorem runHist_succ_of_le (ins : Fin P.L → Option (CMatrix (Omega P R LA LB)))
    (ψ : In × R → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    runHist P VA VB ins ψ (t + 1) = runHist P VA VB ins ψ t :=
  historyWith_succ_of_le P (insOps P VA VB ins) ψ ht

theorem runHist_of_le (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (ψ : In × R → ℂ)
    {t : ℕ} (ht : P.L ≤ t) : runHist P VA VB ins ψ t = runHist P VA VB ins ψ P.L :=
  historyWith_of_le P (insOps P VA VB ins) ψ ht

theorem runWith_def (ins : Fin P.L → Option (CMatrix (Omega P R LA LB))) (ψ : In × R → ℂ) :
    runWith P VA VB ins ψ = postOp P R LA LB *ᵥ runHist P VA VB ins ψ P.L :=
  rfl

/-- The history at time `t` only sees the insertions at the slots `j < t`. -/
theorem runHist_congr {ins ins' : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (ψ : In × R → ℂ) {t : ℕ} (h : ∀ j : Fin P.L, (j : ℕ) < t → ins j = ins' j) :
    runHist P VA VB ins ψ t = runHist P VA VB ins' ψ t :=
  historyWith_congr P ψ fun j hj => by simp only [insOps, h j hj]

/-- Without insertions, the run is the purified run. -/
theorem runHist_none (ψ : In × R → ℂ) (t : ℕ) :
    runHist P VA VB (fun _ => none) ψ t = history P VA VB ψ t :=
  rfl

theorem runWith_none (ψ : In × R → ℂ) : runWith P VA VB (fun _ => none) ψ = final P VA VB ψ :=
  rfl

theorem insLocal_none :
    InsLocal P (fun _ => none : Fin P.L → Option (CMatrix (Omega P R LA LB))) :=
  fun _ _ h => by cases h

omit [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] in
theorem insAt_self (j : Fin P.L) (E : CMatrix (Omega P R LA LB)) : insAt P j E j = some E := by
  simp [insAt]

omit [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] in
theorem insAt_of_ne {i j : Fin P.L} (h : i ≠ j) (E : CMatrix (Omega P R LA LB)) :
    insAt P j E i = none := by
  simp [insAt, h]

theorem insLocal_insAt {j : Fin P.L} {E : CMatrix (Omega P R LA LB)} (hE : KeepsBlank P j E) :
    InsLocal P (insAt P j E) := by
  intro i F h
  simp only [insAt] at h
  split_ifs at h with hi
  · subst hi; cases h; exact hE

omit [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] in
theorem chainIns_of_mem (J : Fin P.L → CMatrix (Omega P R LA LB)) {τ : Finset (Fin P.L)}
    {i : Fin P.L} (h : i ∈ τ) : chainIns P J τ i = some (J i) := by
  simp [chainIns, h]

omit [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] in
theorem chainIns_of_not_mem (J : Fin P.L → CMatrix (Omega P R LA LB)) {τ : Finset (Fin P.L)}
    {i : Fin P.L} (h : i ∉ τ) : chainIns P J τ i = none := by
  simp [chainIns, h]

theorem insLocal_chainIns {J : Fin P.L → CMatrix (Omega P R LA LB)}
    (hJ : ∀ i, KeepsBlank P i (J i)) (τ : Finset (Fin P.L)) : InsLocal P (chainIns P J τ) := by
  intro i F h
  simp only [chainIns] at h
  split_ifs at h with hi
  · cases h; exact hJ i

/-- **Blank registers of runs with local insertions**: the registers `j ≥ t` of the history
with insertions at time `t` are blank. -/
theorem runHist_blankFrom {ins : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (hins : InsLocal P ins) (ψ : In × R → ℂ) (t : ℕ) :
    BlankFrom P t (runHist P VA VB ins ψ t) := by
  induction t with
  | zero => exact history_blankFrom P VA VB ψ 0
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [runHist_succ P VA VB ins ψ ht]
      have hstep : BlankFrom P (t + 1)
          (insOps P VA VB ins ⟨t, ht⟩ *ᵥ runHist P VA VB ins ψ t) := by
        cases h : ins ⟨t, ht⟩ with
        | none =>
          rw [insOps_of_eq_none P VA VB h]
          exact keepsBlank_slotOp P VA VB ⟨t, ht⟩ _ ih
        | some E =>
          rw [insOps_of_eq_some P VA VB h]
          exact hins ⟨t, ht⟩ E h _ ih
      exact hstep.midOp_mulVec ⟨t, ht⟩
    · rw [runHist_succ_of_le P VA VB ins ψ (not_lt.mp ht)]
      exact ih.mono (Nat.le_succ t)

/-! ### Suffixes of runs -/

/-- The run from time `τ` with the vector `x` at time `τ`: the slots `j` with `τ ≤ j < t` are
applied with the slot operators `S` (`runFrom P S τ x t = x` for `t ≤ τ`, constant for
`t ≥ P.L`). -/
def runFrom (S : Fin P.L → CMatrix (Omega P R LA LB)) (τ : ℕ) (x : Omega P R LA LB → ℂ) :
    ℕ → Omega P R LA LB → ℂ
  | 0 => x
  | t + 1 =>
    if h : τ ≤ t ∧ t < P.L then midOp P R LA LB ⟨t, h.2⟩ *ᵥ (S ⟨t, h.2⟩ *ᵥ runFrom S τ x t)
    else runFrom S τ x t

/-- **The suffix map `U_{≥τ}`** of the run (the plan's `U_{>t}` with `τ = t + 1`): the slots
`j ≥ τ` with the slot operators of `VA`, `VB`, then the decoding `post`, applied to the vector
`x` at time `τ`. -/
def propagate (τ : ℕ) (x : Omega P R LA LB → ℂ) : OmegaOut P R LA LB → ℂ :=
  postOp P R LA LB *ᵥ runFrom P (slotOp P R VA VB) τ x P.L

@[simp] theorem runFrom_zero (S : Fin P.L → CMatrix (Omega P R LA LB)) (τ : ℕ)
    (x : Omega P R LA LB → ℂ) : runFrom P S τ x 0 = x :=
  rfl

theorem runFrom_succ (S : Fin P.L → CMatrix (Omega P R LA LB)) {τ : ℕ}
    (x : Omega P R LA LB → ℂ) {t : ℕ} (hτ : τ ≤ t) (ht : t < P.L) :
    runFrom P S τ x (t + 1) = midOp P R LA LB ⟨t, ht⟩ *ᵥ (S ⟨t, ht⟩ *ᵥ runFrom P S τ x t) := by
  simp only [runFrom, dif_pos (And.intro hτ ht)]

theorem runFrom_succ_of_lt (S : Fin P.L → CMatrix (Omega P R LA LB)) {τ : ℕ}
    (x : Omega P R LA LB → ℂ) {t : ℕ} (ht : t < τ) :
    runFrom P S τ x (t + 1) = runFrom P S τ x t := by
  simp only [runFrom, dif_neg (fun h : τ ≤ t ∧ t < P.L => absurd h.1 (not_le.mpr ht))]

theorem runFrom_succ_of_le (S : Fin P.L → CMatrix (Omega P R LA LB)) {τ : ℕ}
    (x : Omega P R LA LB → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    runFrom P S τ x (t + 1) = runFrom P S τ x t := by
  simp only [runFrom, dif_neg (fun h : τ ≤ t ∧ t < P.L => absurd h.2 (not_lt.mpr ht))]

theorem runFrom_of_le (S : Fin P.L → CMatrix (Omega P R LA LB)) {τ : ℕ}
    (x : Omega P R LA LB → ℂ) {t : ℕ} (ht : t ≤ τ) : runFrom P S τ x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom_succ_of_lt P S x (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht)]

theorem runFrom_of_length_le (S : Fin P.L → CMatrix (Omega P R LA LB)) {τ : ℕ}
    (x : Omega P R LA LB → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    runFrom P S τ x t = runFrom P S τ x P.L := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [runFrom_succ_of_le P S x ht, ih]

/-- A run continues from its history at any time `τ ≤ t` (the slot operators may differ before
`τ`). -/
theorem historyWith_eq_runFrom {S S' : Fin P.L → CMatrix (Omega P R LA LB)} {τ : ℕ}
    (h : ∀ j : Fin P.L, τ ≤ (j : ℕ) → S j = S' j) (ψ : In × R → ℂ) {t : ℕ} (hτt : τ ≤ t) :
    historyWith P S ψ t = runFrom P S' τ (historyWith P S ψ τ) t := by
  induction t, hτt using Nat.le_induction with
  | base => exact (runFrom_of_le P S' _ le_rfl).symm
  | succ t hτt ih =>
    by_cases ht : t < P.L
    · rw [historyWith_succ P S ψ ht, runFrom_succ P S' _ hτt ht, h ⟨t, ht⟩ hτt, ih]
    · have ht' : P.L ≤ t := not_lt.mp ht
      rw [historyWith_succ_of_le P S ψ ht', runFrom_succ_of_le P S' _ ht', ih]

/-- Peeling off the first slot of a suffix. -/
theorem runFrom_start_succ (S : Fin P.L → CMatrix (Omega P R LA LB)) {τ : ℕ} (hτ : τ < P.L)
    (x : Omega P R LA LB → ℂ) {t : ℕ} (ht : τ < t) :
    runFrom P S τ x t =
      runFrom P S (τ + 1) (midOp P R LA LB ⟨τ, hτ⟩ *ᵥ (S ⟨τ, hτ⟩ *ᵥ x)) t := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [runFrom_succ P S x le_rfl hτ, runFrom_of_le P S x le_rfl, runFrom_of_le P S _ le_rfl]
  | succ t ht ih =>
    by_cases hlt : t < P.L
    · rw [runFrom_succ P S x (Nat.le_of_lt ht) hlt, runFrom_succ P S _ ht hlt, ih]
    · have hge : P.L ≤ t := not_lt.mp hlt
      rw [runFrom_succ_of_le P S x hge, runFrom_succ_of_le P S _ hge, ih]

theorem propagate_def (τ : ℕ) (x : Omega P R LA LB → ℂ) :
    propagate P VA VB τ x = postOp P R LA LB *ᵥ runFrom P (slotOp P R VA VB) τ x P.L :=
  rfl

theorem propagate_of_length_le {τ : ℕ} (hτ : P.L ≤ τ) (x : Omega P R LA LB → ℂ) :
    propagate P VA VB τ x = postOp P R LA LB *ᵥ x := by
  rw [propagate, runFrom_of_le P _ x hτ]

theorem propagate_succ {τ : ℕ} (hτ : τ < P.L) (x : Omega P R LA LB → ℂ) :
    propagate P VA VB τ x =
      propagate P VA VB (τ + 1)
        (midOp P R LA LB ⟨τ, hτ⟩ *ᵥ (slotOp P R VA VB ⟨τ, hτ⟩ *ᵥ x)) := by
  rw [propagate, propagate, runFrom_start_succ P _ hτ x hτ]

/-- A run without insertions at the slots `j ≥ τ` is the suffix map applied to its history at
time `τ`. -/
theorem runWith_eq_propagate {τ : ℕ} {ins : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (h : ∀ j : Fin P.L, τ ≤ (j : ℕ) → ins j = none) (ψ : In × R → ℂ) :
    runWith P VA VB ins ψ = propagate P VA VB τ (runHist P VA VB ins ψ τ) := by
  rw [runWith_def, propagate_def]
  congr 1
  change historyWith P (insOps P VA VB ins) ψ P.L =
    runFrom P (slotOp P R VA VB) τ (historyWith P (insOps P VA VB ins) ψ τ) P.L
  by_cases hτ : τ ≤ P.L
  · exact historyWith_eq_runFrom P (fun j hj => insOps_of_eq_none P VA VB (h j hj)) ψ hτ
  · have hle : P.L ≤ τ := le_of_not_ge hτ
    rw [historyWith_of_le P _ ψ hle, runFrom_of_le P _ _ hle]

theorem final_eq_propagate (ψ : In × R → ℂ) (τ : ℕ) :
    final P VA VB ψ = propagate P VA VB τ (history P VA VB ψ τ) :=
  runWith_eq_propagate P VA VB (ins := fun _ => none) (fun _ _ => rfl) ψ

/-! ### Suffix cancellation (H2, LApp [F8]) -/

private theorem inner_mulVec_conj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : CMatrix m) (x y : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ y)) = star x ⬝ᵥ ((Aᴴ * B * A) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem sum_normSq_add_of_orth {ι : Type*} [Fintype ι] {a b : ι → ℂ}
    (h : star a ⬝ᵥ b = 0) :
    ∑ i, ‖(a + b) i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 := by
  have h' : star b ⬝ᵥ a = 0 := by
    have := congrArg star h
    rw [star_zero, star_dotProduct, star_star] at this
    exact this
  have hexp : star (a + b) ⬝ᵥ (a + b) = star a ⬝ᵥ a + star b ⬝ᵥ b := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h', add_zero, zero_add]
  rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self,
    LCPurifiedAux.star_dotProduct_self, ← Complex.ofReal_add] at hexp
  exact_mod_cast hexp

/-- **H2, suffix cancellation**: for a test `X` supported before `τ` and a vector `y` blank from
`τ`, all operations after time `τ` cancel:
`⟨U_{≥τ} x, (1 ⊗ X) U_{≥τ} y⟩ = ⟨x, (1 ⊗ X) y⟩`. -/
theorem suffix_cancel (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ : ℕ}
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT τ X) (x : Omega P R LA LB → ℂ)
    {y : Omega P R LA LB → ℂ} (hy : BlankFrom P τ y) :
    star (propagate P VA VB τ x) ⬝ᵥ (lift P X *ᵥ propagate P VA VB τ y) =
      star x ⬝ᵥ (liftRun P X *ᵥ y) := by
  have aux : ∀ (k τ' : ℕ), P.L - τ' ≤ k → τ ≤ τ' →
      ∀ (x y : Omega P R LA LB → ℂ), BlankFrom P τ' y →
      star (propagate P VA VB τ' x) ⬝ᵥ (lift P X *ᵥ propagate P VA VB τ' y) =
        star x ⬝ᵥ (liftRun P X *ᵥ y) := by
    intro k
    induction k with
    | zero =>
      intro τ' hk _ x y _
      have hge : P.L ≤ τ' := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hk)
      rw [propagate_of_length_le P VA VB hge, propagate_of_length_le P VA VB hge,
        inner_mulVec_conj, conjTranspose_postOp_mul_lift_mul_postOp]
    | succ k ih =>
      intro τ' hk hτ x y hy
      by_cases hlt : τ' < P.L
      · let j : Fin P.L := ⟨τ', hlt⟩
        have hy' : BlankFrom P (τ' + 1) (midOp P R LA LB j *ᵥ (slotOp P R VA VB j *ᵥ y)) :=
          (keepsBlank_slotOp P VA VB j y hy).midOp_mulVec j
        rw [propagate_succ P VA VB hlt x, propagate_succ P VA VB hlt y,
          ih (τ' + 1) (by omega) (le_trans hτ (Nat.le_succ τ')) _ _ hy',
          inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
          inner_mulVec_conj, slotOp_conjTranspose_mul_liftRun P VA VB hX hτ,
          Matrix.mul_assoc, slotOp_adj_mul P VA VB hA hB j,
          ← Matrix.mulVec_mulVec, hy j le_rfl]
      · have hge : P.L ≤ τ' := not_lt.mp hlt
        rw [propagate_of_length_le P VA VB hge, propagate_of_length_le P VA VB hge,
          inner_mulVec_conj, conjTranspose_postOp_mul_lift_mul_postOp]
  exact aux (P.L - τ) τ le_rfl le_rfl x y hy

/-- **Cancel backwards** (LApp [F8]): for runs without insertions at the slots `j ≥ τ` and a test
supported before `τ`, the cross term of the outputs is the cross term of the histories at
time `τ`. -/
theorem cancel_backwards (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ : ℕ}
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT τ X)
    {ins₁ ins₂ : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (h₁ : ∀ j : Fin P.L, τ ≤ (j : ℕ) → ins₁ j = none)
    (h₂ : ∀ j : Fin P.L, τ ≤ (j : ℕ) → ins₂ j = none) (hl₂ : InsLocal P ins₂)
    (ψ₁ ψ₂ : In × R → ℂ) :
    star (runWith P VA VB ins₁ ψ₁) ⬝ᵥ (lift P X *ᵥ runWith P VA VB ins₂ ψ₂) =
      star (runHist P VA VB ins₁ ψ₁ τ) ⬝ᵥ (liftRun P X *ᵥ runHist P VA VB ins₂ ψ₂ τ) := by
  rw [runWith_eq_propagate P VA VB h₁, runWith_eq_propagate P VA VB h₂]
  exact suffix_cancel P VA VB hA hB hX _ (runHist_blankFrom P VA VB hl₂ ψ₂ τ)

/-- Cancel backwards in the purified output: a test supported before `τ` sees the output as the
history at time `τ`. -/
theorem cancel_backwards_final (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ : ℕ}
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT τ X) (ψ₁ ψ₂ : In × R → ℂ) :
    star (final P VA VB ψ₁) ⬝ᵥ (lift P X *ᵥ final P VA VB ψ₂) =
      star (history P VA VB ψ₁ τ) ⬝ᵥ (liftRun P X *ᵥ history P VA VB ψ₂ τ) :=
  cancel_backwards P VA VB hA hB hX (ins₁ := fun _ => none) (ins₂ := fun _ => none)
    (fun _ _ => rfl) (fun _ _ => rfl) (insLocal_none P) ψ₁ ψ₂

/-! ### The last position (C24) -/

/-- **C24 (a), a centered test at the last position**: if `X` is supported up to the slot `t`
and centered at `t`, and neither run has an insertion at the slots `j ≥ t`, the cross term
vanishes. -/
theorem test_last (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {t : Fin P.L}
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLE (t : ℕ) X)
    (hc : CenteredTest P VA VB t X) {ins₁ ins₂ : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (h₁ : ∀ j : Fin P.L, t ≤ j → ins₁ j = none) (h₂ : ∀ j : Fin P.L, t ≤ j → ins₂ j = none)
    (hl₂ : InsLocal P ins₂) (ψ₁ ψ₂ : In × R → ℂ) :
    star (runWith P VA VB ins₁ ψ₁) ⬝ᵥ (lift P X *ᵥ runWith P VA VB ins₂ ψ₂) = 0 := by
  rw [cancel_backwards P VA VB hA hB hX.suppLT
    (fun j hj => h₁ j (Nat.le_of_succ_le hj)) (fun j hj => h₂ j (Nat.le_of_succ_le hj)) hl₂,
    runHist_succ P VA VB ins₁ ψ₁ t.isLt, runHist_succ P VA VB ins₂ ψ₂ t.isLt,
    insOps_of_eq_none P VA VB (h₁ t le_rfl), insOps_of_eq_none P VA VB (h₂ t le_rfl),
    inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
    inner_mulVec_conj, hc, Matrix.zero_mulVec, dotProduct_zero]

/-- **C24 (b), a centered insertion at the last position**: if the second run has the centered
insertion `E` at slot `i` and none after `i`, the first run has none at the slots `j ≥ i`, and
the test is supported before `i`, the cross term vanishes. -/
theorem insertion_last (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {i : Fin P.L}
    {E : CMatrix (Omega P R LA LB)} (hE : CenteredIns P VA VB i E)
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT (i : ℕ) X)
    {ins₁ ins₂ : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (h₁ : ∀ j : Fin P.L, i ≤ j → ins₁ j = none) (h₂i : ins₂ i = some E)
    (h₂ : ∀ j : Fin P.L, i < j → ins₂ j = none) (hl₂ : InsLocal P ins₂) (ψ₁ ψ₂ : In × R → ℂ) :
    star (runWith P VA VB ins₁ ψ₁) ⬝ᵥ (lift P X *ᵥ runWith P VA VB ins₂ ψ₂) = 0 := by
  rw [cancel_backwards P VA VB hA hB (hX.mono (Nat.le_succ _))
    (fun j hj => h₁ j (Nat.le_of_succ_le hj)) (fun j hj => h₂ j hj) hl₂,
    runHist_succ P VA VB ins₁ ψ₁ i.isLt, runHist_succ P VA VB ins₂ ψ₂ i.isLt,
    insOps_of_eq_none P VA VB (h₁ i le_rfl), insOps_of_eq_some P VA VB h₂i,
    inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    slotOp_conjTranspose_mul_liftRun P VA VB hX le_rfl,
    Matrix.mul_assoc, hE, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero]

/-- **C24 (c), different last positions are orthogonal**: two runs whose last insertions are
centered and sit at different slots give a vanishing cross term (for tests supported before
both last positions' maximum; `X = 1` is plain orthogonality). -/
theorem orthogonal_last (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {i₁ i₂ : Fin P.L}
    (hne : i₁ ≠ i₂) {E₁ E₂ : CMatrix (Omega P R LA LB)} (hE₁ : CenteredIns P VA VB i₁ E₁)
    (hE₂ : CenteredIns P VA VB i₂ E₂) {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : SuppLT (max (i₁ : ℕ) (i₂ : ℕ)) X)
    {ins₁ ins₂ : Fin P.L → Option (CMatrix (Omega P R LA LB))}
    (h₁i : ins₁ i₁ = some E₁) (h₁ : ∀ j : Fin P.L, i₁ < j → ins₁ j = none)
    (hl₁ : InsLocal P ins₁) (h₂i : ins₂ i₂ = some E₂) (h₂ : ∀ j : Fin P.L, i₂ < j → ins₂ j = none)
    (hl₂ : InsLocal P ins₂) (ψ₁ ψ₂ : In × R → ℂ) :
    star (runWith P VA VB ins₁ ψ₁) ⬝ᵥ (lift P X *ᵥ runWith P VA VB ins₂ ψ₂) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right (Nat.le_of_lt hlt)] at hX
    exact insertion_last P VA VB hA hB hE₂ hX
      (fun j hj => h₁ j (lt_of_lt_of_le hlt hj)) h₂i h₂ hl₂ ψ₁ ψ₂
  · rw [max_eq_left (Nat.le_of_lt hgt)] at hX
    have hswap :
        star (runWith P VA VB ins₁ ψ₁) ⬝ᵥ (lift P X *ᵥ runWith P VA VB ins₂ ψ₂) =
          star (star (runWith P VA VB ins₂ ψ₂) ⬝ᵥ
            (lift P Xᴴ *ᵥ runWith P VA VB ins₁ ψ₁)) := by
      rw [← lift_conjTranspose, star_dotProduct]
      congr 1
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    rw [hswap, insertion_last P VA VB hA hB hE₁ hX.conjTranspose
      (fun j hj => h₂ j (lt_of_lt_of_le hgt hj)) h₁i h₁ hl₁ ψ₂ ψ₁, star_zero]

/-! ### The prefix inequality (H5, LApp [L22]) -/

/-- **H5, the prefix inequality** (in the run space): let `z` be propagated by the circuit from
time `τ₀` on with increments `w t` centered at their own slots (`S_tᴴ w t = 0`), with `z t` blank
at register `t`.  For a test `Y` supported before `τ₀`, `‖(1 ⊗ Y) z τ₀‖² ≤ ‖(1 ⊗ Y) z τ‖²` for
`τ₀ ≤ τ ≤ P.L`. -/
theorem prefix_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ₀ : ℕ}
    {Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hY : SuppLT τ₀ Y)
    (z : ℕ → Omega P R LA LB → ℂ) (w : Fin P.L → Omega P R LA LB → ℂ)
    (hz : ∀ t : Fin P.L, τ₀ ≤ (t : ℕ) →
      z ((t : ℕ) + 1) = midOp P R LA LB t *ᵥ (slotOp P R VA VB t *ᵥ z t + w t))
    (hw : ∀ t : Fin P.L, τ₀ ≤ (t : ℕ) → (slotOp P R VA VB t)ᴴ *ᵥ w t = 0)
    (hzb : ∀ t : Fin P.L, τ₀ ≤ (t : ℕ) → blankProj P R LA LB t *ᵥ z t = z t)
    {τ : ℕ} (hτ₀ : τ₀ ≤ τ) (hτ : τ ≤ P.L) :
    ∑ ω, ‖(liftRun P Y *ᵥ z τ₀) ω‖ ^ 2 ≤ ∑ ω, ‖(liftRun P Y *ᵥ z τ) ω‖ ^ 2 := by
  induction τ, hτ₀ using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have htl : t < P.L := Nat.lt_of_succ_le hτ
    refine le_trans (ih (Nat.le_of_lt htl)) ?_
    let j : Fin P.L := ⟨t, htl⟩
    rw [hz j ht, Matrix.mulVec_mulVec, ← midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
      LCHistoryAAux.sum_normSq_mulVec_of_isometry _ (midOp_isometry P j), Matrix.mulVec_add]
    have hYY : SuppLT τ₀ (Yᴴ * Y) := hY.conjTranspose.mul hY
    have horth : star (liftRun P Y *ᵥ (slotOp P R VA VB j *ᵥ z t)) ⬝ᵥ
        (liftRun P Y *ᵥ w j) = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        liftRun_conjTranspose, ← liftRun_mul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, slotOp_conjTranspose_mul_liftRun P VA VB hYY ht,
        ← Matrix.mulVec_mulVec, hw j ht, Matrix.mulVec_zero, dotProduct_zero]
    have hnorm : ∑ ω, ‖(liftRun P Y *ᵥ (slotOp P R VA VB j *ᵥ z t)) ω‖ ^ 2 =
        ∑ ω, ‖(liftRun P Y *ᵥ z t) ω‖ ^ 2 := by
      have key : star (liftRun P Y *ᵥ (slotOp P R VA VB j *ᵥ z t)) ⬝ᵥ
          (liftRun P Y *ᵥ (slotOp P R VA VB j *ᵥ z t)) =
          star (liftRun P Y *ᵥ z t) ⬝ᵥ (liftRun P Y *ᵥ z t) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          liftRun_conjTranspose, ← liftRun_mul,
          inner_mulVec_conj, slotOp_conjTranspose_mul_liftRun P VA VB hYY ht,
          Matrix.mul_assoc, slotOp_adj_mul P VA VB hA hB j,
          ← Matrix.mulVec_mulVec, hzb j ht,
          liftRun_mul, ← liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at key
      exact_mod_cast key
    rw [sum_normSq_add_of_orth horth, hnorm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => sq_nonneg _)

/-- **LApp [L22], the prefix inequality at the output**: as `prefix_le`, compared with the
output `post (z P.L)` and the test `1 ⊗ Y` there. -/
theorem prefix_ineq (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ₀ : ℕ}
    {Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hY : SuppLT τ₀ Y)
    (z : ℕ → Omega P R LA LB → ℂ) (w : Fin P.L → Omega P R LA LB → ℂ)
    (hz : ∀ t : Fin P.L, τ₀ ≤ (t : ℕ) →
      z ((t : ℕ) + 1) = midOp P R LA LB t *ᵥ (slotOp P R VA VB t *ᵥ z t + w t))
    (hw : ∀ t : Fin P.L, τ₀ ≤ (t : ℕ) → (slotOp P R VA VB t)ᴴ *ᵥ w t = 0)
    (hzb : ∀ t : Fin P.L, τ₀ ≤ (t : ℕ) → blankProj P R LA LB t *ᵥ z t = z t)
    (hτ₀ : τ₀ ≤ P.L) :
    ∑ ω, ‖(liftRun P Y *ᵥ z τ₀) ω‖ ^ 2 ≤
      ∑ ω, ‖(lift P Y *ᵥ (postOp P R LA LB *ᵥ z P.L)) ω‖ ^ 2 := by
  have h := prefix_le P VA VB hA hB hY z w hz hw hzb hτ₀ le_rfl
  rw [Matrix.mulVec_mulVec, ← postOp_mul_liftRun, ← Matrix.mulVec_mulVec,
    LCHistoryAAux.sum_normSq_mulVec_of_isometry (postOp P R LA LB) (postOp_isometry P)]
  exact h

/-! ### Sums over chains of centered contractions -/

/-- **Sums over chains** (LApp `norm_sum_chains_le`): for centered contractions `J i` that keep
the later registers blank, the runs with the insertions `J i` along the chains `τ ∈ C` satisfy
`‖Σ_{τ ∈ C} runWith (chainIns J τ) ψ‖² ≤ |C| ‖ψ‖²`. -/
theorem norm_sum_chains_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (J : Fin P.L → CMatrix (Omega P R LA LB)) (hJc : ∀ i, CenteredIns P VA VB i (J i))
    (hJl : ∀ i, KeepsBlank P i (J i))
    (hJn : ∀ (i : Fin P.L) (x : Omega P R LA LB → ℂ), BlankFrom P i x →
      ∑ ω, ‖(J i *ᵥ x) ω‖ ^ 2 ≤ ∑ ω, ‖x ω‖ ^ 2)
    (C : Finset (Finset (Fin P.L))) (ψ : In × R → ℂ) :
    ∑ ω, ‖(∑ τ ∈ C, runWith P VA VB (chainIns P J τ) ψ) ω‖ ^ 2 ≤
      (C.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
  have aux : ∀ (t : ℕ), t ≤ P.L → ∀ (C : Finset (Finset (Fin P.L))),
      (∀ τ ∈ C, ∀ k ∈ τ, (k : ℕ) < t) →
      ∑ ω, ‖(∑ τ ∈ C, runHist P VA VB (chainIns P J τ) ψ t) ω‖ ^ 2 ≤
        (C.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _ C hC
      have hsub : C ⊆ {∅} := by
        intro τ hτ
        rw [Finset.mem_singleton]
        exact Finset.eq_empty_of_forall_notMem fun k hk => Nat.not_lt_zero _ (hC τ hτ k hk)
      by_cases hne : C.Nonempty
      · have hCeq : C = {∅} := by
          obtain ⟨τ, hτ⟩ := hne
          have hτe : τ = ∅ := Finset.mem_singleton.mp (hsub hτ)
          refine Finset.Subset.antisymm hsub ?_
          rw [Finset.singleton_subset_iff, ← hτe]
          exact hτ
        rw [hCeq, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
          runHist_zero]
        have key := history_inner P VA VB hA hB ψ ψ 0
        rw [history_zero, LCPurifiedAux.star_dotProduct_self,
          LCPurifiedAux.star_dotProduct_self] at key
        exact le_of_eq (by exact_mod_cast key)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    | succ t ih =>
      intro ht1 C hC
      have ht : t < P.L := Nat.lt_of_succ_le ht1
      let j : Fin P.L := ⟨t, ht⟩
      let C₀ : Finset (Finset (Fin P.L)) := C.filter fun τ => j ∉ τ
      let C₁ : Finset (Finset (Fin P.L)) := C.filter fun τ => j ∈ τ
      let a : Omega P R LA LB → ℂ := ∑ τ ∈ C₀, runHist P VA VB (chainIns P J τ) ψ t
      let b : Omega P R LA LB → ℂ := ∑ τ ∈ C₁, runHist P VA VB (chainIns P J τ) ψ t
      have hsplit : ∑ τ ∈ C, runHist P VA VB (chainIns P J τ) ψ (t + 1) =
          midOp P R LA LB j *ᵥ (slotOp P R VA VB j *ᵥ a + J j *ᵥ b) := by
        rw [← Finset.sum_filter_add_sum_filter_not C (fun τ => j ∈ τ), add_comm]
        have h0 : ∑ τ ∈ C₀, runHist P VA VB (chainIns P J τ) ψ (t + 1) =
            midOp P R LA LB j *ᵥ (slotOp P R VA VB j *ᵥ a) := by
          rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          have hnot : j ∉ τ := (Finset.mem_filter.mp hτ).2
          rw [runHist_succ P VA VB _ ψ ht,
            insOps_of_eq_none P VA VB (chainIns_of_not_mem P J hnot)]
        have h1 : ∑ τ ∈ C₁, runHist P VA VB (chainIns P J τ) ψ (t + 1) =
            midOp P R LA LB j *ᵥ (J j *ᵥ b) := by
          rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          have hmem : j ∈ τ := (Finset.mem_filter.mp hτ).2
          rw [runHist_succ P VA VB _ ψ ht,
            insOps_of_eq_some P VA VB (chainIns_of_mem P J hmem)]
        rw [h0, h1, ← Matrix.mulVec_add]
      have ha_blank : BlankFrom P t a :=
        BlankFrom.sum C₀ fun τ _ => runHist_blankFrom P VA VB (insLocal_chainIns P hJl τ) ψ t
      have hb_blank : BlankFrom P t b :=
        BlankFrom.sum C₁ fun τ _ => runHist_blankFrom P VA VB (insLocal_chainIns P hJl τ) ψ t
      have horth : star (slotOp P R VA VB j *ᵥ a) ⬝ᵥ (J j *ᵥ b) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, (hJc j).adj_mulVec b, dotProduct_zero]
      have hnorm_a : ∑ ω, ‖(slotOp P R VA VB j *ᵥ a) ω‖ ^ 2 = ∑ ω, ‖a ω‖ ^ 2 := by
        have key : star (slotOp P R VA VB j *ᵥ a) ⬝ᵥ (slotOp P R VA VB j *ᵥ a) =
            star a ⬝ᵥ a := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            slotOp_adj_mul P VA VB hA hB j, ha_blank j le_rfl]
        rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at key
        exact_mod_cast key
      have hC₀_bound : ∑ ω, ‖a ω‖ ^ 2 ≤ (C₀.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
        refine ih (Nat.le_of_lt ht) C₀ fun τ hτ k hk => ?_
        have hmemC : τ ∈ C := (Finset.mem_filter.mp hτ).1
        have hnot : j ∉ τ := (Finset.mem_filter.mp hτ).2
        have hlt : (k : ℕ) < t + 1 := hC τ hmemC k hk
        have hne : (k : ℕ) ≠ t := fun h => hnot (by
          have : k = j := Fin.ext h
          rwa [← this])
        omega
      let C₁' : Finset (Finset (Fin P.L)) := C₁.image fun τ => τ.erase j
      have hinj : Set.InjOn (fun τ : Finset (Fin P.L) => τ.erase j) C₁ := by
        intro τ₁ h₁ τ₂ h₂ heq
        have hm₁ : j ∈ τ₁ := (Finset.mem_filter.mp h₁).2
        have hm₂ : j ∈ τ₂ := (Finset.mem_filter.mp h₂).2
        dsimp only at heq
        rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, heq]
      have hbeq : b = ∑ σ ∈ C₁', runHist P VA VB (chainIns P J σ) ψ t := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun τ _ => runHist_congr P VA VB ψ fun k hk => ?_
        have hkj : k ≠ j := fun h => by subst h; exact Nat.lt_irrefl t hk
        simp only [chainIns, Finset.mem_erase, hkj, ne_eq, not_false_eq_true, true_and]
      have hC₁_bound : ∑ ω, ‖b ω‖ ^ 2 ≤ (C₁.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
        rw [hbeq, ← Finset.card_image_of_injOn hinj]
        refine ih (Nat.le_of_lt ht) C₁' fun σ hσ k hk => ?_
        rcases Finset.mem_image.mp hσ with ⟨τ, hτ, rfl⟩
        have hmemC : τ ∈ C := (Finset.mem_filter.mp hτ).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hkτ : k ∈ τ := (Finset.mem_erase.mp hk).2
        have hlt : (k : ℕ) < t + 1 := hC τ hmemC k hkτ
        have hne : (k : ℕ) ≠ t := fun h => hkj (Fin.ext h)
        omega
      have hcard : C₁.card + C₀.card = C.card :=
        Finset.card_filter_add_card_filter_not (fun τ => j ∈ τ)
      rw [hsplit, LCHistoryAAux.sum_normSq_mulVec_of_isometry _ (midOp_isometry P j),
        sum_normSq_add_of_orth horth, hnorm_a]
      calc ∑ ω, ‖a ω‖ ^ 2 + ∑ ω, ‖(J j *ᵥ b) ω‖ ^ 2
          ≤ ∑ ω, ‖a ω‖ ^ 2 + ∑ ω, ‖b ω‖ ^ 2 := add_le_add le_rfl (hJn j b hb_blank)
        _ ≤ (C₀.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 + (C₁.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 :=
            add_le_add hC₀_bound hC₁_bound
        _ = (C.card : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
            rw [← add_mul, ← Nat.cast_add, add_comm C₀.card, hcard]
  have hsum : ∑ τ ∈ C, runWith P VA VB (chainIns P J τ) ψ =
      postOp P R LA LB *ᵥ ∑ τ ∈ C, runHist P VA VB (chainIns P J τ) ψ P.L := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun τ _ => runWith_def P VA VB _ ψ
  rw [hsum, LCHistoryAAux.sum_normSq_mulVec_of_isometry _ (postOp_isometry P)]
  exact aux P.L le_rfl C fun _ _ k _ => k.isLt

end Runs

end

end Indefinite.LC
