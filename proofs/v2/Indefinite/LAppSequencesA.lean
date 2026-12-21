import Indefinite.LAppExtract
import Indefinite.LAppRowWeights

/-!
# Low-range sequence expansion, part A: word grammar and change operators (`LAppSequencesA`)

First, self-contained part of the Tier C module `LAppSequences` (row `LAppSequences` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppChangeOps`, `LAppLongTerms`, `LAppOrderedMass`,
`LAppFixedMiddle`) import `Indefinite.LAppSequences`, which imports and re-exports this file.

**Paper.**  Appendix C (`sections/locations.tex`), subsections `app:extract` and `app:sequences`:
* Alternating forward (`C → P`) and reverse (`P → C`) changes at boxes `A` and `B`, starting from
  `conj(X_{aj})` and closing on the external `Y_{gi}`: the shortest closed sequence is
  `[.fwdA, .revB]` (length 2); every other closed sequence has even length `≥ 4`, and every
  `rev → fwd` transition acts on the same box (used at fixed error, `locations.tex` 258–268).
* Operator form on auxiliary index registers `Aux = Dat k × Dat k` and `LowEnv` (`locations.tex`
  199–208):
  `T_{s, A} = n⁻¹ ∑ |u, v⟩⟨a, l| ⊗ |P: l, v⟩⟨C: u, a|_s`,
  `T_{t, B} = n⁻¹ ∑ |u, v⟩⟨g, i| ⊗ |P: i, u⟩⟨C: v, g|_t`,
  with reverse changes as adjoints `T_{s, A}†`, `T_{t, B}†`.
* Row filters `D̃_M = H_M† diag(z_k) H_M` (`LAppRowWeights.rowFilter`) acting on the second
  auxiliary index as `I ⊗ D̃_Mᵀ` (`auxFilter`), and index rearrangement
  `T_{gi, aj} ↦ ∑ T_{gi, aj} |g, j⟩⟨a, i|` (`rearrange`, a partial transpose on the second
  `Dat k` coordinate).

**Plan.**  Tier C outline Part 5.7 (row `LAppSequences`: imports `LAppExtract`,
`LAppRowWeights`; consumer `LAppChangeOps`), Part 3.2 (split rule), R5 (two-list from the start);
lower-bound appendix outline §1.B `[L5]`, `[L10]`, §2.B `[L5]`, `[L10]`, §5.3 entries `LAppSequences`
(`Change`, `Closed`, `closedWords`, `closed_length_two`, `closed_length_ge_four`) and
`LAppChangeOps` (`rearrange`, coloring).

## Contents

* **Change alphabet & word grammar:** `Change` (`.fwdA | .revA | .fwdB | .revB`), `Change.inMat`,
  `Change.outMat`, `Change.box`, `Change.isFwd`, `Change.dual`, `pendingMat`, `ValidWord`,
  **`Closed`**, `validWords`, `closedWordsOfLen`, **`closedWords`**, `usedCount`,
  `closedUsedCount`, `boxCount`, `changeFactor`, `rowDenomOpen`, `rowDenomClosed`,
  `seqScalarOpen`, `seqScalarClosed`, together with **`closed_length_two`**,
  **`closed_length_ge_four`**, `validWord_rev_fwd_same_box`, `card_validWords`,
  `card_closedWordsOfLen`, `usedCount_pendingMat_lt`, `closedUsedCount_le`, `rowDenomOpen_le`,
  `rowDenomClosed_le`.
* **Auxiliary-register & environment operators:** `Aux`, `AuxEnv`, `envSlotOp`, `envMaskOp`,
  `liftEnv`, `liftFREnv`, **`rearrange`**, `auxBlock`, `auxFilter`, `stepOpFwdA`, `stepOpFwdB`,
  `stepOp`, `listProdRev`, `wordChainOp`, `openSlots`, `validSlotTuples`, `wordOpDistinct`,
  `ValidBaseCfg`, `baseEnvMask`, `basePsiMask`, `rowFiltersOf`.
* **Key algebraic & norm bridges (for `LAppSequences` and `LAppChangeOps`):**
  `liftEnv_envSlotOp`, `liftEnv_envMaskOp`, `liftFREnv_one_kron`, `liftFREnv_mul`,
  `liftFREnv_conjTranspose`, `liftFREnv_rearrange_eq_sum`, `rearrange_rearrange`,
  `rearrange_mul_one_kron`, `rearrange_one_kron_mul`, `auxBlock_mul_one_kron`,
  `auxBlock_one_kron_mul`, `stepOp_dual`, `stepOp_eq_sum_fwdA`, `stepOp_eq_sum_fwdB`,
  `stepOp_mul_preservesSlot_mul_stepOp_eq_zero` (same-slot same-direction vanishing for coloring),
  and L2 operator-norm bounds `norm_rowFiltersOf_le`, `norm_transpose_rowFiltersOf_le`,
  `norm_auxFilter_le`, `norm_auxBlock_le`, `norm_liftEnv_le`, `norm_liftFREnv_le`.

## Conventions

* A word `w : List Change` lists changes in chronological IBP order: `w[0]` is applied first
  (rightmost in `wordChainOp`), `w[w.length - 1]` last (leftmost).  Thus `[.fwdA, .revB]` means
  forward at `A` then reverse at `B`.
* `closedWords L` holds all closed words of length strictly less than `L` (`w ∈ closedWords L ↔
  Closed w ∧ w.length < L`), matching the `L`-step expansion whose open remainder sums over
  `validWords L` (words of length `L`); for `3 ≤ L`, `[.fwdA, .revB] ∈ closedWords L`.
* `Matrix.Norms.L2Operator` is opened only in the final `Norms` section so that `Continuous`
  statements in `LAppSequences` use the default product topology on matrices.

## Proof routes

* `mem_validWords`, `card_validWords`, `card_closedWordsOfLen`: induction on `m : ℕ` using
  `validWord_concat_iff`, `pendingMat_concat` and pairwise disjointness of `biUnion` images
  (determined by `List.dropLast` and `List.getLast?`).
* `usedCount_Z_eq`, `usedCount_X_add_Y`, `usedCount_pendingMat_lt`, `closedUsedCount_le`:
  induction on `w` from the right (`List.reverseRecOn`), tracking `w.length % 2` and `pendingMat w`.
* `rowDenomOpen_le`, `rowDenomClosed_le`: bound each `Nat.descFactorial r c` below by `(r / 2)^c`
  when `2 * c ≤ r` (`Nat.descFactorial_succ`, induction on `c`), then combine the three matrices
  using `usedCount_sum`.
* `liftFREnv_mul`, `liftFREnv_rearrange_eq_sum`, `stepOp_eq_sum_fwdA/B`,
  `stepOp_mul_preservesSlot_mul_stepOp_eq_zero`: entrywise (`Matrix.mul_apply`, `Finset.sum_ite_eq`);
  in the last lemma, `stepOp c₁ s` forces `e_mid s = tagP` (if `isFwd`) or `tagC` (if `!isFwd`),
  `hX` preserves the tag at `s`, and `stepOp c₂ s` requires the opposite tag (`slotLab_injective`).
* `norm_auxFilter_le`, `norm_auxBlock_le`, `norm_liftEnv_le`, `norm_liftFREnv_le`:
  `Matrix.l2_opNorm_def`, `ContinuousLinearMap.opNorm_le_bound`, summing squared norms over
  spectator fibers (`EuclideanSpace.norm_sq_eq`, `Fintype.sum_prod_type`).

Private helpers go in the namespace `Indefinite.LApp.LAppSequencesAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Change alphabet and word grammar -/

section WordGrammar

/-- **Plan `Change`** (`locations.tex` `app:extract`, lower-bound appendix outline §5.3): the four
single-slot change operations produced by differentiating `X, Y, Z` in the cross block. -/
inductive Change : Type
  | fwdA
  | revA
  | fwdB
  | revB
  deriving DecidableEq, Fintype

namespace Change

/-- The hidden matrix whose conjugate is consumed by the IBP step producing `c`. -/
def inMat : Change → HiddenMat
  | .fwdA => .X
  | .fwdB => .Y
  | .revA => .Z
  | .revB => .Z

/-- The hidden matrix whose conjugate is left dangling after the change `c`. -/
def outMat : Change → HiddenMat
  | .fwdA => .Z
  | .fwdB => .Z
  | .revA => .X
  | .revB => .Y

/-- The box acted on by `c` (`false` = `A`, `true` = `B`). -/
def box : Change → Bool
  | .fwdA => false
  | .revA => false
  | .fwdB => true
  | .revB => true

/-- Whether `c` is a forward change (`C → P`, `true`) or reverse (`P → C`, `false`). -/
def isFwd : Change → Bool
  | .fwdA => true
  | .fwdB => true
  | .revA => false
  | .revB => false

/-- Adjoint / opposite-direction change on the same box. -/
def dual : Change → Change
  | .fwdA => .revA
  | .revA => .fwdA
  | .fwdB => .revB
  | .revB => .fwdB

@[simp] theorem dual_dual (c : Change) : c.dual.dual = c := by cases c <;> rfl
@[simp] theorem box_dual (c : Change) : c.dual.box = c.box := by cases c <;> rfl
@[simp] theorem isFwd_dual (c : Change) : c.dual.isFwd = !c.isFwd := by cases c <;> rfl

theorem eq_fwdA_of_inMat_X {c : Change} (h : c.inMat = .X) : c = .fwdA := by
  cases c <;> simp_all [inMat]

theorem eq_fwdB_of_inMat_Y {c : Change} (h : c.inMat = .Y) : c = .fwdB := by
  cases c <;> simp_all [inMat]

theorem eq_rev_of_inMat_Z {c : Change} (h : c.inMat = .Z) : c = .revA ∨ c = .revB := by
  cases c <;> simp_all [inMat]

theorem eq_revB_of_outMat_Y {c : Change} (h : c.outMat = .Y) : c = .revB := by
  cases c <;> simp_all [outMat]

end Change

/-- Auxiliary tracker for the pending conjugate hidden matrix starting from `m`. -/
def pendingMatFrom : HiddenMat → List Change → HiddenMat
  | m, [] => m
  | _, c :: cs => pendingMatFrom c.outMat cs

/-- The dangling conjugate hidden matrix remaining after applying the word `w` starting from the
initial external `conj(X_{aj})`. -/
def pendingMat (w : List Change) : HiddenMat :=
  pendingMatFrom .X w

@[simp] theorem pendingMat_nil : pendingMat [] = .X := rfl

theorem pendingMatFrom_append (m : HiddenMat) (w₁ w₂ : List Change) :
    pendingMatFrom m (w₁ ++ w₂) = pendingMatFrom (pendingMatFrom m w₁) w₂ := by
  induction w₁ generalizing m with
  | nil => rfl
  | cons c cs ih => exact ih c.outMat

@[simp] theorem pendingMat_concat (w : List Change) (c : Change) :
    pendingMat (w ++ [c]) = c.outMat := by
  simp [pendingMat, pendingMatFrom_append, pendingMatFrom]

/-- Decidable check that `w` is a valid chain of IBP transitions starting from pending matrix `m`. -/
def validWordFrom : HiddenMat → List Change → Bool
  | _, [] => true
  | m, c :: cs => decide (c.inMat = m) && validWordFrom c.outMat cs

theorem validWordFrom_append (m : HiddenMat) (w₁ w₂ : List Change) :
    validWordFrom m (w₁ ++ w₂) = (validWordFrom m w₁ && validWordFrom (pendingMatFrom m w₁) w₂) := by
  induction w₁ generalizing m with
  | nil => simp [validWordFrom, pendingMatFrom]
  | cons c cs ih =>
    simp [validWordFrom, pendingMatFrom, ih c.outMat, Bool.and_assoc]

/-- A word `w : List Change` is a valid open IBP sequence starting from `conj(X_{aj})`. -/
def ValidWord (w : List Change) : Prop :=
  validWordFrom .X w = true

instance instDecidablePredValidWord : DecidablePred ValidWord :=
  fun w => inferInstanceAs (Decidable (validWordFrom .X w = true))

@[simp] theorem validWord_nil : ValidWord [] := rfl

theorem validWord_concat_iff (w : List Change) (c : Change) :
    ValidWord (w ++ [c]) ↔ ValidWord w ∧ c.inMat = pendingMat w := by
  simp [ValidWord, validWordFrom_append, validWordFrom, pendingMat]

/-- **Plan `Closed`** (`locations.tex` `app:extract`, lower-bound appendix outline §5.3): a valid sequence
ending with pending matrix `Y`, ready to close by differentiating the external `Y_{gi}`. -/
def Closed (w : List Change) : Prop :=
  ValidWord w ∧ pendingMat w = .Y

instance instDecidablePredClosed : DecidablePred Closed :=
  fun w => inferInstanceAs (Decidable (ValidWord w ∧ pendingMat w = .Y))

theorem closed_shortest : Closed [.fwdA, .revB] := by
  decide

theorem not_closed_nil : ¬ Closed [] := by
  decide

namespace LAppSequencesAux

private theorem validWordFrom_getElem_isFwd (m : HiddenMat) (w : List Change)
    (hw : validWordFrom m w = true) (q : Fin w.length) :
    w[q].isFwd = decide (if m = .Z then Odd (q : ℕ) else Even (q : ℕ)) := by
  induction w generalizing m with
  | nil => exact Fin.elim0 q
  | cons c cs ih =>
    simp only [validWordFrom, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨hc, hcs⟩
    rcases q with ⟨q, hq⟩
    cases q with
    | zero =>
      subst hc
      cases c <;> simp [Change.inMat, Change.isFwd]
    | succ q' =>
      let q1 : Fin cs.length := ⟨q', Nat.lt_of_succ_lt_succ hq⟩
      have hsub := ih c.outMat hcs q1
      have hcm : (c.outMat = .Z) ↔ (m ≠ .Z) := by
        subst hc; cases c <;> simp [Change.inMat, Change.outMat]
      change cs[q1].isFwd = _
      rw [hsub]
      congr 1
      by_cases hm : m = .Z
      · have hout : c.outMat ≠ .Z := fun h => (hcm.mp h) hm
        simp [hm, hout, q1, Nat.odd_iff, Nat.even_iff]
        omega
      · have hout : c.outMat = .Z := hcm.mpr hm
        simp [hm, hout, q1, Nat.odd_iff, Nat.even_iff]
        omega

private theorem pendingMatFrom_eq_Z_iff (m : HiddenMat) (w : List Change)
    (hw : validWordFrom m w = true) :
    pendingMatFrom m w = .Z ↔ if m = .Z then Even w.length else Odd w.length := by
  induction w generalizing m with
  | nil => cases m <;> simp [pendingMatFrom]
  | cons c cs ih =>
    simp only [validWordFrom, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨hc, hcs⟩
    have hcm : (c.outMat = .Z) ↔ (m ≠ .Z) := by
      subst hc; cases c <;> simp [Change.inMat, Change.outMat]
    rw [pendingMatFrom, ih c.outMat hcs]
    by_cases hm : m = .Z
    · have hout : c.outMat ≠ .Z := fun h => (hcm.mp h) hm
      simp [hm, hout, Nat.odd_iff, Nat.even_iff]
      omega
    · have hout : c.outMat = .Z := hcm.mpr hm
      simp [hm, hout, Nat.odd_iff, Nat.even_iff]
      omega

private theorem validWordFrom_adj_inMat (m : HiddenMat) (w : List Change)
    (hw : validWordFrom m w = true) {q : ℕ} (hq : q + 1 < w.length) :
    w[q + 1].inMat = w[q].outMat := by
  induction w generalizing m q with
  | nil => simp at hq
  | cons c cs ih =>
    simp only [validWordFrom, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨_, hcs⟩
    cases q with
    | zero =>
      cases cs with
      | nil => simp at hq
      | cons c' cs' =>
        simp only [validWordFrom, Bool.and_eq_true, decide_eq_true_eq] at hcs
        simpa using hcs.1
    | succ q' =>
      exact ih c.outMat hcs (Nat.lt_of_succ_lt_succ hq)

private theorem descFactorial_ge_half_pow (r c : ℕ) (h : 2 * c ≤ r) :
    ((r : ℝ) / 2) ^ c ≤ (r.descFactorial c : ℝ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((r - c : ℕ) : ℝ)]
    have h1 : ((r : ℝ) / 2) ^ c ≤ (r.descFactorial c : ℝ) := ih (by omega)
    have h2 : (r : ℝ) / 2 ≤ ((r - c : ℕ) : ℝ) := by
      have hcr : c ≤ r := by omega
      rw [Nat.cast_sub hcr]
      have : (2 : ℝ) * (c : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 * c ≤ r by omega)
      linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

end LAppSequencesAux

/-- Every valid word alternates forward (even indices) and reverse (odd indices), and its pending
matrix is `.Z` iff its length is odd. -/
theorem validWord_getElem_isFwd {w : List Change} (hw : ValidWord w) (q : Fin w.length) :
    w[q].isFwd = decide (Even (q : ℕ)) := by
  simpa using LAppSequencesAux.validWordFrom_getElem_isFwd .X w hw q

/-- For a valid word, `pendingMat w = .Z` iff `Odd w.length`. -/
theorem pendingMat_eq_Z_iff {w : List Change} (hw : ValidWord w) :
    pendingMat w = .Z ↔ Odd w.length := by
  simpa [pendingMat] using LAppSequencesAux.pendingMatFrom_eq_Z_iff .X w hw

/-- **Fixed-error transition property** (`locations.tex` 258–260): in any valid word, every reverse
change followed by a forward change acts on the same box (`(.revA, .fwdA)` or `(.revB, .fwdB)`). -/
theorem validWord_rev_fwd_same_box {w : List Change} (hw : ValidWord w) {q : ℕ}
    (hq : q + 1 < w.length) (hodd : Odd q) :
    w[q].isFwd = false ∧ w[q + 1].isFwd = true ∧ w[q].box = w[q + 1].box := by
  have h1 : w[q].isFwd = false := by
    have := validWord_getElem_isFwd hw ⟨q, by omega⟩
    have hne : ¬ Even q := Nat.not_even_iff_odd.mpr hodd
    simpa [hne] using this
  have h2 : w[q + 1].isFwd = true := by
    have := validWord_getElem_isFwd hw ⟨q + 1, hq⟩
    have hev : Even (q + 1) := by
      rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    simpa [hev] using this
  have hadj := LAppSequencesAux.validWordFrom_adj_inMat .X w hw hq
  have hbox : w[q].box = w[q + 1].box := by
    cases hc1 : w[q] <;> cases hc2 : w[q + 1] <;>
      simp_all [Change.isFwd, Change.inMat, Change.outMat, Change.box]
  exact ⟨h1, h2, hbox⟩

theorem closed_even_length {w : List Change} (hw : Closed w) : Even w.length := by
  by_contra h
  have hodd : Odd w.length := Nat.not_even_iff_odd.mp h
  have hZ := (pendingMat_eq_Z_iff hw.1).mpr hodd
  rw [hw.2] at hZ
  cases hZ

theorem closed_two_le_length {w : List Change} (hw : Closed w) : 2 ≤ w.length := by
  have hmod := Nat.even_iff.mp (closed_even_length hw)
  rcases w with _ | ⟨c, w'⟩
  · exact absurd hw not_closed_nil
  · cases w' with
    | nil => simp at hmod
    | cons _ _ => simp

/-- **Plan `closed_length_two`** (`[L5]`, `locations.tex` `app:extract`): the unique closed
sequence of length 2 is `[.fwdA, .revB]`. -/
theorem closed_length_two {w : List Change} (hw : Closed w) (h2 : w.length = 2) :
    w = [.fwdA, .revB] := by
  rcases w with _ | ⟨c₀, _ | ⟨c₁, _ | _⟩⟩ <;> simp at h2
  rcases hw with ⟨hv, hp⟩
  have h0 : c₀ = .fwdA := by
    have : c₀.inMat = .X := by
      simp [ValidWord, validWordFrom] at hv
      exact hv.1
    exact Change.eq_fwdA_of_inMat_X this
  have h1 : c₁ = .revB := by
    have : c₁.outMat = .Y := by simpa [pendingMat, pendingMatFrom] using hp
    exact Change.eq_revB_of_outMat_Y this
  rw [h0, h1]

/-- **Plan `closed_length_ge_four`** (`[L5]`, `locations.tex` `app:extract`): every closed sequence
other than `[.fwdA, .revB]` has at least 4 changes. -/
theorem closed_length_ge_four {w : List Change} (hw : Closed w) (hne : w ≠ [.fwdA, .revB]) :
    4 ≤ w.length := by
  have hev := closed_even_length hw
  have h2 := closed_two_le_length hw
  rcases hev with ⟨q, hq⟩
  have hne2 : w.length ≠ 2 := fun h => hne (closed_length_two hw h)
  omega

/-- Next valid one-step extensions of a word `w`. -/
def nextWords (w : List Change) : Finset (List Change) :=
  match pendingMat w with
  | .X => {w ++ [.fwdA]}
  | .Y => {w ++ [.fwdB]}
  | .Z => {w ++ [.revA], w ++ [.revB]}

/-- The finset of all valid open words of exact length `m`. -/
def validWords : ℕ → Finset (List Change)
  | 0 => {[]}
  | m + 1 => (validWords m).biUnion nextWords

/-- The finset of all closed words of exact length `m`. -/
def closedWordsOfLen (m : ℕ) : Finset (List Change) :=
  (validWords m).filter fun w => decide (pendingMat w = .Y)

/-- **Plan `closedWords`** (lower-bound appendix outline §5.3): all closed words of length `< L` (produced
by expanding the score up to open remainder length `L`). -/
def closedWords (L : ℕ) : Finset (List Change) :=
  (Finset.range L).biUnion closedWordsOfLen

namespace LAppSequencesAux

private theorem mem_nextWords_iff {u w : List Change} :
    w ∈ nextWords u ↔ ∃ c : Change, w = u ++ [c] ∧ c.inMat = pendingMat u := by
  unfold nextWords
  cases hp : pendingMat u <;> simp only [Finset.mem_singleton, Finset.mem_insert]
  · constructor
    · rintro rfl; exact ⟨.fwdA, rfl, rfl⟩
    · rintro ⟨c, rfl, hc⟩; rw [Change.eq_fwdA_of_inMat_X hc]
  · constructor
    · rintro rfl; exact ⟨.fwdB, rfl, rfl⟩
    · rintro ⟨c, rfl, hc⟩; rw [Change.eq_fwdB_of_inMat_Y hc]
  · constructor
    · rintro (rfl | rfl)
      · exact ⟨.revA, rfl, rfl⟩
      · exact ⟨.revB, rfl, rfl⟩
    · rintro ⟨c, rfl, hc⟩
      rcases Change.eq_rev_of_inMat_Z hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem card_nextWords_of_valid {u : List Change} (hu : ValidWord u) :
    (nextWords u).card = if Odd u.length then 2 else 1 := by
  unfold nextWords
  cases hp : pendingMat u
  · have hno : ¬ Odd u.length := fun ho => by
      have := (pendingMat_eq_Z_iff hu).mpr ho; rw [hp] at this; cases this
    simp [hno]
  · have hno : ¬ Odd u.length := fun ho => by
      have := (pendingMat_eq_Z_iff hu).mpr ho; rw [hp] at this; cases this
    simp [hno]
  · have ho : Odd u.length := (pendingMat_eq_Z_iff hu).mp hp
    simp only [ho, ↓reduceIte]
    rw [Finset.card_pair]
    intro h
    have := List.append_cancel_left h
    simp at this

end LAppSequencesAux

theorem mem_validWords {m : ℕ} {w : List Change} :
    w ∈ validWords m ↔ ValidWord w ∧ w.length = m := by
  induction m generalizing w with
  | zero =>
    simp only [validWords, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨validWord_nil, rfl⟩
    · rintro ⟨_, hlen⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m ih =>
    simp only [validWords, Finset.mem_biUnion, ih, LAppSequencesAux.mem_nextWords_iff]
    constructor
    · rintro ⟨u, ⟨hu, hlen⟩, c, rfl, hc⟩
      exact ⟨(validWord_concat_iff u c).mpr ⟨hu, hc⟩, by simp [hlen]⟩
    · rintro ⟨hw, hlen⟩
      have hne : w ≠ [] := fun h => by subst h; simp at hlen
      have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      rw [← hsplit] at hw
      obtain ⟨hu, hc⟩ := (validWord_concat_iff _ _).mp hw
      refine ⟨w.dropLast, ⟨hu, ?_⟩, w.getLast hne, hsplit.symm, hc⟩
      rw [List.length_dropLast, hlen]; omega

theorem mem_closedWordsOfLen {m : ℕ} {w : List Change} :
    w ∈ closedWordsOfLen m ↔ Closed w ∧ w.length = m := by
  simp only [closedWordsOfLen, Finset.mem_filter, mem_validWords, decide_eq_true_eq, Closed]
  tauto

theorem mem_closedWords {L : ℕ} {w : List Change} :
    w ∈ closedWords L ↔ Closed w ∧ w.length < L := by
  simp only [closedWords, Finset.mem_biUnion, Finset.mem_range, mem_closedWordsOfLen]
  exact ⟨fun ⟨m, hm, hw, hlen⟩ => ⟨hw, hlen ▸ hm⟩, fun ⟨hw, hlt⟩ => ⟨w.length, hlt, hw, rfl⟩⟩

@[simp] theorem closedWords_zero : closedWords 0 = ∅ := by
  simp [closedWords]

theorem closedWords_succ (L : ℕ) :
    closedWords (L + 1) = closedWords L ∪ closedWordsOfLen L := by
  ext w
  simp only [Finset.mem_union, mem_closedWords, mem_closedWordsOfLen]
  constructor
  · rintro ⟨hw, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  · rintro (⟨hw, h⟩ | ⟨hw, h⟩) <;> exact ⟨hw, by omega⟩

theorem disjoint_closedWords_closedWordsOfLen (L : ℕ) :
    Disjoint (closedWords L) (closedWordsOfLen L) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1 := (mem_closedWords.mp hw1).2
  have h2 := (mem_closedWordsOfLen.mp hw2).2
  omega

theorem shortest_mem_closedWords {L : ℕ} (hL : 3 ≤ L) : [.fwdA, .revB] ∈ closedWords L :=
  mem_closedWords.mpr ⟨closed_shortest, by simp; omega⟩

theorem sum_closedWords_eq_shortest_add {α : Type*} [AddCommMonoid α] {L : ℕ} (hL : 3 ≤ L)
    (f : List Change → α) :
    ∑ w ∈ closedWords L, f w =
      f [.fwdA, .revB] + ∑ w ∈ (closedWords L).filter (fun w => 4 ≤ w.length), f w := by
  have hmem : [.fwdA, .revB] ∈ closedWords L := shortest_mem_closedWords hL
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_erase, Finset.mem_filter, mem_closedWords]
  constructor
  · rintro ⟨hne, hw, hlt⟩
    exact ⟨⟨hw, hlt⟩, closed_length_ge_four hw hne⟩
  · rintro ⟨⟨hw, hlt⟩, h4⟩
    exact ⟨fun h => by subst h; simp at h4, hw, hlt⟩

/-- Number of valid words of length `m` is `2^(m / 2)`. -/
theorem card_validWords (m : ℕ) : (validWords m).card = 2 ^ (m / 2) := by
  induction m with
  | zero => simp [validWords]
  | succ m ih =>
    rw [validWords, Finset.card_biUnion]
    · have hsum : ∑ u ∈ validWords m, (nextWords u).card =
          ∑ _u ∈ validWords m, if Odd m then 2 else 1 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨hv, hlen⟩ := mem_validWords.mp hu
        rw [LAppSequencesAux.card_nextWords_of_valid hv, hlen]
      rw [hsum, Finset.sum_const, smul_eq_mul, ih]
      by_cases ho : Odd m
      · rw [if_pos ho]
        rcases ho with ⟨q, rfl⟩
        have h1 : (2 * q + 1) / 2 = q := by omega
        have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        rw [h1, h2, pow_succ]
      · rw [if_neg ho]
        have hev : Even m := Nat.not_odd_iff_even.mp ho
        rcases hev with ⟨q, rfl⟩
        have h1 : (q + q) / 2 = q := by omega
        have h2 : (q + q + 1) / 2 = q := by omega
        rw [h1, h2, mul_one]
    · intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (nextWords u₁) (nextWords u₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨c₁, h1, _⟩ := LAppSequencesAux.mem_nextWords_iff.mp hw₁
      obtain ⟨c₂, h2, _⟩ := LAppSequencesAux.mem_nextWords_iff.mp hw₂
      have heq := h1.symm.trans h2
      have hdl := congrArg List.dropLast heq
      simp only [List.dropLast_concat] at hdl
      exact hne hdl

/-- Number of closed words of length `m` is `2^(m / 2 - 1)` for even `m ≥ 2`, else `0`. -/
theorem card_closedWordsOfLen (m : ℕ) :
    (closedWordsOfLen m).card = if Even m ∧ 2 ≤ m then 2 ^ (m / 2 - 1) else 0 := by
  by_cases hm : Even m ∧ 2 ≤ m
  · rw [if_pos hm]
    rcases hm with ⟨hev, h2⟩
    rcases m with _ | m'
    · omega
    have hodd : Odd m' := by
      rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have heq : closedWordsOfLen (m' + 1) = (validWords m').image (fun u => u ++ [.revB]) := by
      ext w
      simp only [mem_closedWordsOfLen, Finset.mem_image, mem_validWords]
      constructor
      · rintro ⟨⟨hv, hp⟩, hlen⟩
        have hne : w ≠ [] := fun h => by subst h; simp at hlen
        have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        rw [← hsplit] at hv hp
        obtain ⟨hu, _⟩ := (validWord_concat_iff _ _).mp hv
        have hlast : w.getLast hne = .revB :=
          Change.eq_revB_of_outMat_Y (by simpa using hp)
        refine ⟨w.dropLast, ⟨hu, ?_⟩, ?_⟩
        · rw [List.length_dropLast, hlen]; omega
        · rwa [hlast] at hsplit
      · rintro ⟨u, ⟨hu, hlen⟩, rfl⟩
        have hZ : pendingMat u = .Z := (pendingMat_eq_Z_iff hu).mpr (hlen ▸ hodd)
        refine ⟨⟨(validWord_concat_iff u .revB).mpr ⟨hu, by simp [Change.inMat, hZ]⟩,
          by simp [Change.outMat]⟩, by simp [hlen]⟩
    rw [heq, Finset.card_image_of_injective _ (fun u₁ u₂ h => by simpa using congrArg List.dropLast h),
      card_validWords]
    congr 1
    rcases hodd with ⟨q, rfl⟩
    omega
  · rw [if_neg hm]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hc, hlen⟩ := mem_closedWordsOfLen.mp hw
    exact hm ⟨hlen ▸ closed_even_length hc, hlen ▸ closed_two_le_length hc⟩

/-! ### Row counts, box counts and scalar prefactors -/

/-- Number of hidden rows of matrix `m` consumed during the open word `w`. -/
def usedCount (w : List Change) (m : HiddenMat) : ℕ :=
  (w.filter fun c => decide (c.inMat = m)).length

/-- Number of hidden rows of matrix `m` consumed by a closed word `w` (including the final closure
row of `Y`). -/
def closedUsedCount (w : List Change) (m : HiddenMat) : ℕ :=
  usedCount w m + if m = .Y then 1 else 0

/-- Number of changes in `w` acting on box `b` (`false` = `A`, `true` = `B`). -/
def boxCount (w : List Change) (b : Bool) : ℕ :=
  (w.filter fun c => decide (c.box = b)).length

theorem usedCount_nil (m : HiddenMat) : usedCount [] m = 0 := rfl

theorem usedCount_concat (w : List Change) (c : Change) (m : HiddenMat) :
    usedCount (w ++ [c]) m = usedCount w m + if c.inMat = m then 1 else 0 := by
  simp only [usedCount, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : c.inMat = m <;> simp [h]

theorem boxCount_nil (b : Bool) : boxCount [] b = 0 := rfl

theorem boxCount_concat (w : List Change) (c : Change) (b : Bool) :
    boxCount (w ++ [c]) b = boxCount w b + if c.box = b then 1 else 0 := by
  simp only [boxCount, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : c.box = b <;> simp [h]

theorem usedCount_sum (w : List Change) :
    usedCount w .X + usedCount w .Y + usedCount w .Z = w.length := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [usedCount, Change.inMat] at ih ⊢ <;> omega

theorem closedUsedCount_sum (w : List Change) :
    closedUsedCount w .X + closedUsedCount w .Y + closedUsedCount w .Z = w.length + 1 := by
  have h := usedCount_sum w
  simp only [closedUsedCount, reduceCtorEq, ↓reduceIte, add_zero]
  omega

theorem boxCount_sum (w : List Change) :
    boxCount w false + boxCount w true = w.length := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [boxCount, Change.box] at ih ⊢ <;> omega

theorem usedCount_Z_eq {w : List Change} (hw : ValidWord w) :
    usedCount w .Z = w.length / 2 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u c ih =>
    obtain ⟨hu, hc⟩ := (validWord_concat_iff u c).mp hw
    rw [usedCount_concat, ih hu, List.length_append, List.length_singleton, hc]
    by_cases ho : Odd u.length
    · have hZ : pendingMat u = .Z := (pendingMat_eq_Z_iff hu).mpr ho
      rw [if_pos hZ]; rcases ho with ⟨q, hq⟩; omega
    · have hZ : pendingMat u ≠ .Z := fun h => ho ((pendingMat_eq_Z_iff hu).mp h)
      rw [if_neg hZ]; rcases Nat.not_odd_iff_even.mp ho with ⟨q, hq⟩; omega

theorem usedCount_X_add_Y {w : List Change} (hw : ValidWord w) :
    usedCount w .X + usedCount w .Y = (w.length + 1) / 2 := by
  have h1 := usedCount_sum w
  have h2 := usedCount_Z_eq hw
  omega

theorem usedCount_le {w : List Change} (hw : ValidWord w) (m : HiddenMat) :
    usedCount w m ≤ (w.length + 1) / 2 := by
  have hZ := usedCount_Z_eq hw
  have hXY := usedCount_X_add_Y hw
  cases m <;> omega

/-- At every step `w.length < L` of the expansion, the matrix `pendingMat w` has used strictly fewer
than `(L + 1) / 2` hidden rows (so `(L + 1) / 2 ≤ r_h` guarantees an unused hidden row). -/
theorem usedCount_pendingMat_lt {w : List Change} (hw : ValidWord w) {L : ℕ} (h : w.length < L) :
    usedCount w (pendingMat w) < (L + 1) / 2 := by
  have hZ := usedCount_Z_eq hw
  have hXY := usedCount_X_add_Y hw
  cases hp : pendingMat w
  · have hno : ¬ Odd w.length := fun ho => by
      have := (pendingMat_eq_Z_iff hw).mpr ho; rw [hp] at this; cases this
    rcases Nat.not_odd_iff_even.mp hno with ⟨q, hq⟩
    omega
  · have hno : ¬ Odd w.length := fun ho => by
      have := (pendingMat_eq_Z_iff hw).mpr ho; rw [hp] at this; cases this
    rcases Nat.not_odd_iff_even.mp hno with ⟨q, hq⟩
    omega
  · have ho : Odd w.length := (pendingMat_eq_Z_iff hw).mp hp
    rcases ho with ⟨q, hq⟩
    omega

/-- Every matrix uses at most `w.length / 2` hidden rows in a closed sequence `w` (including the
final `Y` closure row, since `w` starts with `.fwdA`). -/
theorem closedUsedCount_le {w : List Change} (hw : Closed w) (m : HiddenMat) :
    closedUsedCount w m ≤ w.length / 2 := by
  have hZ := usedCount_Z_eq hw.1
  have hXY := usedCount_X_add_Y hw.1
  have hev := closed_even_length hw
  have hXpos : 1 ≤ usedCount w .X := by
    rcases w with _ | ⟨c, cs⟩
    · exact absurd hw not_closed_nil
    · have hc : c.inMat = .X := by
        have hv := hw.1
        simp [ValidWord, validWordFrom] at hv
        exact hv.1
      simp [usedCount, hc]
  rcases hev with ⟨q, hq⟩
  cases m <;> simp only [closedUsedCount, reduceCtorEq, ↓reduceIte, add_zero] <;> omega

/-- Change-scale prefactor `(h_A n)^{#A} (h_B n)^{#B}` accompanying `wordOpDistinct` (the factors
`n = 2^k` compensate the `n⁻¹` normalization inside `stepOp`). -/
def changeFactor (ηA ηB : ℝ) (k : ℕ) (w : List Change) : ℝ :=
  (changeScale ηA * (2 ^ k : ℝ)) ^ boxCount w false *
    (changeScale ηB * (2 ^ k : ℝ)) ^ boxCount w true

/-- Row-averaging denominator `((r_h)_{#X} (r_h)_{#Y} (r_h)_{#Z})⁻¹` for an open word `w`. -/
def rowDenomOpen (r_h : ℕ) (w : List Change) : ℝ :=
  ((r_h.descFactorial (usedCount w .X) : ℝ) *
    (r_h.descFactorial (usedCount w .Y) : ℝ) *
    (r_h.descFactorial (usedCount w .Z) : ℝ))⁻¹

/-- Row-averaging denominator for a closed word `w` (including the final `Y` closure row). -/
def rowDenomClosed (r_h : ℕ) (w : List Change) : ℝ :=
  ((r_h.descFactorial (closedUsedCount w .X) : ℝ) *
    (r_h.descFactorial (closedUsedCount w .Y) : ℝ) *
    (r_h.descFactorial (closedUsedCount w .Z) : ℝ))⁻¹

/-- Total scalar prefactor of an open word `w`. -/
def seqScalarOpen (ηA ηB : ℝ) (k r_h : ℕ) (w : List Change) : ℝ :=
  changeFactor ηA ηB k w * rowDenomOpen r_h w

/-- Total scalar prefactor of a closed word `w`. -/
def seqScalarClosed (ηA ηB : ℝ) (k r_h : ℕ) (w : List Change) : ℝ :=
  changeFactor ηA ηB k w * rowDenomClosed r_h w

@[simp] theorem changeFactor_nil (ηA ηB : ℝ) (k : ℕ) : changeFactor ηA ηB k [] = 1 := by
  simp [changeFactor, boxCount]

@[simp] theorem rowDenomOpen_nil (r_h : ℕ) : rowDenomOpen r_h [] = 1 := by
  simp [rowDenomOpen, usedCount]

@[simp] theorem seqScalarOpen_nil (ηA ηB : ℝ) (k r_h : ℕ) : seqScalarOpen ηA ηB k r_h [] = 1 := by
  simp [seqScalarOpen]

theorem changeFactor_concat (ηA ηB : ℝ) (k : ℕ) (w : List Change) (c : Change) :
    changeFactor ηA ηB k (w ++ [c]) =
      changeFactor ηA ηB k w * (changeScale (if c.box then ηB else ηA) * (2 ^ k : ℝ)) := by
  simp only [changeFactor, boxCount_concat]
  cases c <;> simp [Change.box, pow_succ] <;> ring

theorem rowDenomOpen_concat (r_h : ℕ) (w : List Change) (c : Change) :
    rowDenomOpen r_h (w ++ [c]) =
      rowDenomOpen r_h w * ((r_h - usedCount w c.inMat : ℕ) : ℝ)⁻¹ := by
  simp only [rowDenomOpen, usedCount_concat]
  cases c <;> simp only [Change.inMat, ↓reduceIte, reduceCtorEq, add_zero,
    Nat.descFactorial_succ, Nat.cast_mul, mul_inv] <;> ring

theorem rowDenomClosed_eq (r_h : ℕ) (w : List Change) :
    rowDenomClosed r_h w =
      rowDenomOpen r_h w * ((r_h - usedCount w .Y : ℕ) : ℝ)⁻¹ := by
  simp only [rowDenomClosed, rowDenomOpen, closedUsedCount, ↓reduceIte, reduceCtorEq, add_zero,
    Nat.descFactorial_succ, Nat.cast_mul, mul_inv]
  ring

theorem seqScalarClosed_shortest (ηA ηB : ℝ) (k r_h : ℕ) :
    seqScalarClosed ηA ηB k r_h [.fwdA, .revB] =
      changeScale ηA * changeScale ηB * (2 ^ k : ℝ) ^ 2 * ((r_h : ℝ) ^ 3)⁻¹ := by
  simp [seqScalarClosed, changeFactor, rowDenomClosed, boxCount, closedUsedCount, usedCount,
    Change.box, Change.inMat]
  ring

/-- Denominator upper bound for open words: when `w.length + 1 ≤ r_h`, every row-averaging factor
is at most `2 / r_h`. -/
theorem rowDenomOpen_le {r_h : ℕ} {w : List Change} (hw : ValidWord w)
    (hr : w.length + 1 ≤ r_h) :
    rowDenomOpen r_h w ≤ (2 / (r_h : ℝ)) ^ w.length := by
  have hrpos : (0 : ℝ) < (r_h : ℝ) := by exact_mod_cast (show 0 < r_h by omega)
  have hX := LAppSequencesAux.descFactorial_ge_half_pow r_h (usedCount w .X)
    (by have := usedCount_le hw .X; omega)
  have hY := LAppSequencesAux.descFactorial_ge_half_pow r_h (usedCount w .Y)
    (by have := usedCount_le hw .Y; omega)
  have hZ := LAppSequencesAux.descFactorial_ge_half_pow r_h (usedCount w .Z)
    (by have := usedCount_le hw .Z; omega)
  have hprod : ((r_h : ℝ) / 2) ^ w.length ≤
      (r_h.descFactorial (usedCount w .X) : ℝ) *
        (r_h.descFactorial (usedCount w .Y) : ℝ) *
        (r_h.descFactorial (usedCount w .Z) : ℝ) := by
    calc ((r_h : ℝ) / 2) ^ w.length
        = ((r_h : ℝ) / 2) ^ (usedCount w .X + usedCount w .Y + usedCount w .Z) := by
          rw [usedCount_sum]
      _ = ((r_h : ℝ) / 2) ^ usedCount w .X *
            ((r_h : ℝ) / 2) ^ usedCount w .Y *
            ((r_h : ℝ) / 2) ^ usedCount w .Z := by rw [pow_add, pow_add]
      _ ≤ _ := mul_le_mul (mul_le_mul hX hY (by positivity) (by positivity)) hZ
          (by positivity) (by positivity)
  rw [rowDenomOpen]
  calc ((r_h.descFactorial (usedCount w .X) : ℝ) *
          (r_h.descFactorial (usedCount w .Y) : ℝ) *
          (r_h.descFactorial (usedCount w .Z) : ℝ))⁻¹
      ≤ (((r_h : ℝ) / 2) ^ w.length)⁻¹ := inv_anti₀ (by positivity) hprod
    _ = (((r_h : ℝ) / 2)⁻¹) ^ w.length := (inv_pow _ _).symm
    _ = (2 / (r_h : ℝ)) ^ w.length := by rw [inv_div]

/-- Denominator upper bound for closed words: when `w.length ≤ r_h`, every row-averaging factor
(including closure) is at most `2 / r_h`. -/
theorem rowDenomClosed_le {r_h : ℕ} {w : List Change} (hw : Closed w) (hr : w.length ≤ r_h) :
    rowDenomClosed r_h w ≤ (2 / (r_h : ℝ)) ^ (w.length + 1) := by
  have h2 := closed_two_le_length hw
  have hrpos : (0 : ℝ) < (r_h : ℝ) := by exact_mod_cast (show 0 < r_h by omega)
  have hX := LAppSequencesAux.descFactorial_ge_half_pow r_h (closedUsedCount w .X)
    (by have := closedUsedCount_le hw .X; omega)
  have hY := LAppSequencesAux.descFactorial_ge_half_pow r_h (closedUsedCount w .Y)
    (by have := closedUsedCount_le hw .Y; omega)
  have hZ := LAppSequencesAux.descFactorial_ge_half_pow r_h (closedUsedCount w .Z)
    (by have := closedUsedCount_le hw .Z; omega)
  have hprod : ((r_h : ℝ) / 2) ^ (w.length + 1) ≤
      (r_h.descFactorial (closedUsedCount w .X) : ℝ) *
        (r_h.descFactorial (closedUsedCount w .Y) : ℝ) *
        (r_h.descFactorial (closedUsedCount w .Z) : ℝ) := by
    calc ((r_h : ℝ) / 2) ^ (w.length + 1)
        = ((r_h : ℝ) / 2) ^ (closedUsedCount w .X + closedUsedCount w .Y + closedUsedCount w .Z) := by
          rw [closedUsedCount_sum]
      _ = ((r_h : ℝ) / 2) ^ closedUsedCount w .X *
            ((r_h : ℝ) / 2) ^ closedUsedCount w .Y *
            ((r_h : ℝ) / 2) ^ closedUsedCount w .Z := by rw [pow_add, pow_add]
      _ ≤ _ := mul_le_mul (mul_le_mul hX hY (by positivity) (by positivity)) hZ
          (by positivity) (by positivity)
  rw [rowDenomClosed]
  calc ((r_h.descFactorial (closedUsedCount w .X) : ℝ) *
          (r_h.descFactorial (closedUsedCount w .Y) : ℝ) *
          (r_h.descFactorial (closedUsedCount w .Z) : ℝ))⁻¹
      ≤ (((r_h : ℝ) / 2) ^ (w.length + 1))⁻¹ := inv_anti₀ (by positivity) hprod
    _ = (((r_h : ℝ) / 2)⁻¹) ^ (w.length + 1) := (inv_pow _ _).symm
    _ = (2 / (r_h : ℝ)) ^ (w.length + 1) := by rw [inv_div]

end WordGrammar

/-! ### Auxiliary-register and environment operators (`AuxEnv`, `stepOp`, `rearrange`) -/

section AuxOperators

/-- Auxiliary index register `Dat k × Dat k` carrying the two indices of the current conjugate
hidden-matrix entry (`locations.tex` `app:sequences`). -/
abbrev Aux (k : ℕ) : Type := TC.Dat k × TC.Dat k

/-- Auxiliary index register tensored with the protocol environment `LowEnv P k κ`. -/
abbrev AuxEnv {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) :
    Type :=
  Aux k × LowEnv P k κ

instance instDecidableEqAuxEnv {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) [DecidableEq κ] : DecidableEq (AuxEnv P k κ) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqLowEnv P.L k κ)

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

/-- Pure-`LowEnv` single-slot operator (acting as `Q` on slot `s` and identity on all other slots;
lifts via `liftEnv` to `LAppExtract.slotEnvOp`). -/
def envSlotOp (s : Fin P.L) (Q : CMatrix (LC.Lab1 k κ)) : CMatrix (LowEnv P k κ) :=
  Matrix.of fun e' e =>
    if ∀ s' : Fin P.L, s' ≠ s → e' s' = e s' then
      match P.pattern s, e' s, e s with
      | false, some (.inl l'), some (.inl l) => Q l' l
      | true, some (.inr l'), some (.inr l) => Q l' l
      | _, _, _ => 0
    else 0

/-- Pure-`LowEnv` product of single-slot operators (lifts via `liftEnv` to `LAppExtract.envProdOp`). -/
def envMaskOp (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) : CMatrix (LowEnv P k κ) :=
  Matrix.of fun e' e =>
    ∏ s : Fin P.L,
      match P.pattern s, e' s, e s with
      | false, some (.inl l'), some (.inl l) => Q s l' l
      | true, some (.inr l'), some (.inr l) => Q s l' l
      | _, _, _ => 0

variable (k κ) in
/-- Lift a pure-`LowEnv` operator to `PsiCfg` (identity on output, junk and reference). -/
def liftEnv (X : CMatrix (LowEnv P k κ)) : CMatrix (PsiCfg P k κ) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then X ω'.2.2 ω.2.2 else 0

variable (k κ) in
/-- Lift an `AuxEnv` operator to `PsiCfg` acting on `((F, R), env)` and as the identity on the
spectator registers `(h, z, c, h')`. -/
def liftFREnv (X : CMatrix (AuxEnv P k κ)) : CMatrix (PsiCfg P k κ) :=
  Matrix.of fun ω' ω =>
    if ω'.1.1.2 = ω.1.1.2 ∧ ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω'.2.1.2.2 = ω.2.1.2.2 then
      X ((ω'.1.1.1, ω'.2.1.2.1), ω'.2.2) ((ω.1.1.1, ω.2.1.2.1), ω.2.2)
    else 0

/-- **Plan `rearrange`** (`locations.tex` line 241, `LAppChangeOps.norm_rearranged_le`): the index
rearrangement `T_{gi, aj} ↦ ∑ T_{gi, aj} |g, j⟩⟨a, i|`, i.e. partial transpose on the second
`Dat k` coordinate of `Aux k`. -/
def rearrange {E : Type*} (W : CMatrix (Aux k × E)) : CMatrix (Aux k × E) :=
  Matrix.of fun p' p => W ((p'.1.1, p.1.2), p'.2) ((p.1.1, p'.1.2), p.2)

/-- Extract the `(p, q)` auxiliary block `⟨p| W |q⟩` of an operator on `Aux k × E`. -/
def auxBlock {E : Type*} (W : CMatrix (Aux k × E)) (p q : Aux k) : CMatrix E :=
  Matrix.of fun e' e => W (p, e') (q, e)

variable (k κ) in
/-- Row-filter operator `I ⊗ Dᵀ ⊗ I_{LowEnv}` acting on the second auxiliary index
(`locations.tex` line 238). -/
def auxFilter (D : CMatrix (TC.Dat k)) : CMatrix (AuxEnv P k κ) :=
  ((1 : CMatrix (TC.Dat k)) ⊗ₖ Dᵀ) ⊗ₖ (1 : CMatrix (LowEnv P k κ))

variable (k κ) in
/-- Single-slot forward `A` change operator
`T_{s, A} = n⁻¹ ∑_{a,l,u,v} |u, v⟩⟨a, l| ⊗ |P: l, v⟩⟨C: u, a|_s` on `AuxEnv`. -/
def stepOpFwdA (s : Fin P.L) : CMatrix (AuxEnv P k κ) :=
  Matrix.of fun p' p =>
    if (∀ s' : Fin P.L, s' ≠ s → p'.2 s' = p.2 s') ∧
        p'.2 s = some (slotLab P s (.tagP p.1.2 p'.1.2)) ∧
        p.2 s = some (slotLab P s (.tagC p'.1.1 p.1.1)) then
      (2 ^ k : ℂ)⁻¹
    else 0

variable (k κ) in
/-- Single-slot forward `B` change operator
`T_{t, B} = n⁻¹ ∑_{g,i,u,v} |u, v⟩⟨g, i| ⊗ |P: i, u⟩⟨C: v, g|_t` on `AuxEnv`. -/
def stepOpFwdB (s : Fin P.L) : CMatrix (AuxEnv P k κ) :=
  Matrix.of fun p' p =>
    if (∀ s' : Fin P.L, s' ≠ s → p'.2 s' = p.2 s') ∧
        p'.2 s = some (slotLab P s (.tagP p.1.2 p'.1.1)) ∧
        p.2 s = some (slotLab P s (.tagC p'.1.2 p.1.1)) then
      (2 ^ k : ℂ)⁻¹
    else 0

variable (k κ) in
/-- Single-slot change operator on `AuxEnv` (`revA = fwdAᴴ`, `revB = fwdBᴴ`). -/
def stepOp : Change → Fin P.L → CMatrix (AuxEnv P k κ)
  | .fwdA, s => stepOpFwdA P k κ s
  | .fwdB, s => stepOpFwdB P k κ s
  | .revA, s => (stepOpFwdA P k κ s)ᴴ
  | .revB, s => (stepOpFwdB P k κ s)ᴴ

@[simp] theorem stepOp_dual (c : Change) (s : Fin P.L) :
    stepOp P k κ c.dual s = (stepOp P k κ c s)ᴴ := by
  cases c <;> simp [Change.dual, stepOp]

/-- Reverse-order product of a list of square matrices: `listProdRev [A₀, A₁, ..., A_{m-1}] =
A_{m-1} * ... * A₁ * A₀`, so step `0` acts first (rightmost). -/
def listProdRev {α : Type*} [Fintype α] [DecidableEq α] : List (CMatrix α) → CMatrix α
  | [] => 1
  | A :: As => listProdRev As * A

@[simp] theorem listProdRev_nil {α : Type*} [Fintype α] [DecidableEq α] :
    listProdRev ([] : List (CMatrix α)) = 1 := rfl

theorem listProdRev_append {α : Type*} [Fintype α] [DecidableEq α] (As Bs : List (CMatrix α)) :
    listProdRev (As ++ Bs) = listProdRev Bs * listProdRev As := by
  induction As with
  | nil => simp [listProdRev]
  | cons A As ih => simp [listProdRev, ih, Matrix.mul_assoc]

theorem listProdRev_concat {α : Type*} [Fintype α] [DecidableEq α] (As : List (CMatrix α))
    (B : CMatrix α) :
    listProdRev (As ++ [B]) = B * listProdRev As := by
  simp [listProdRev_append, listProdRev]

/-- Open slots of box `b` under initial slot configuration `baseCfg`. -/
def openSlots (baseCfg : Fin P.L → SlotInsert k) (b : Bool) : Finset (Fin P.L) :=
  (slotSet P b).filter fun s => (baseCfg s).isOpen

/-- Valid slot-distinct tuples `s : Fin w.length → Fin P.L` matching `w` and open in `baseCfg`. -/
def validSlotTuples (baseCfg : Fin P.L → SlotInsert k) (w : List Change) :
    Finset (Fin w.length → Fin P.L) :=
  Finset.univ.filter fun s =>
    Function.Injective s ∧ ∀ q : Fin w.length, s q ∈ openSlots P baseCfg w[q].box

/-- Valid initial slot configuration for the sequence expansion: every slot is `.full`, `.active`,
or `.idle` (covers both `fun _ => .full` and `actCfg P A`). -/
def ValidBaseCfg (baseCfg : Fin P.L → SlotInsert k) : Prop :=
  ∀ s : Fin P.L, baseCfg s = .full ∨ baseCfg s = .active ∨ baseCfg s = .idle

theorem validBaseCfg_full : ValidBaseCfg P (fun _ => (SlotInsert.full : SlotInsert k)) :=
  fun _ => Or.inl rfl

theorem validBaseCfg_actCfg (A : Finset (Fin P.L)) : ValidBaseCfg P (actCfg (k := k) P A) := by
  intro s
  dsimp only [actCfg]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

theorem openSlots_full (b : Bool) :
    openSlots P (fun _ => (SlotInsert.full : SlotInsert k)) b = slotSet P b := by
  ext s; simp [openSlots, SlotInsert.isOpen]

theorem openSlots_actCfg_A (A : Finset (Fin P.L)) :
    openSlots P (actCfg (k := k) P A) false = slotsA P := by
  ext s
  simp only [openSlots, Finset.mem_filter, mem_slotSet]
  exact ⟨And.left, fun hs => ⟨hs, by simp [actCfg, hs, SlotInsert.isOpen]⟩⟩

theorem openSlots_actCfg_B (A : Finset (Fin P.L)) :
    openSlots P (actCfg (k := k) P A) true = slotsB P ∩ A := by
  ext s
  simp only [openSlots, Finset.mem_filter, Finset.mem_inter, mem_slotSet]
  constructor
  · rintro ⟨hs, ho⟩
    refine ⟨hs, ?_⟩
    by_contra hA
    simp [actCfg, hs, hA, SlotInsert.isOpen] at ho
  · rintro ⟨hs, hA⟩
    exact ⟨hs, by simp [actCfg, hs, hA, SlotInsert.isOpen]⟩

variable (κ) in
/-- Pure-`LowEnv` diagonal mask corresponding to `baseCfg`. -/
def baseEnvMask (baseCfg : Fin P.L → SlotInsert k) : CMatrix (LowEnv P k κ) :=
  envMaskOp P fun s => (baseCfg s).toLabOp κ

variable (κ) in
/-- `PsiCfg` diagonal mask corresponding to `baseCfg` (`envProdOp P (toLabOp ∘ baseCfg)`). -/
def basePsiMask (baseCfg : Fin P.L → SlotInsert k) : CMatrix (PsiCfg P k κ) :=
  envProdOp P fun s => (baseCfg s).toLabOp κ

theorem basePsiMask_actCfg (A : Finset (Fin P.L)) :
    basePsiMask P κ (actCfg (k := k) P A) = actProj P k κ A := rfl

/-- Random row-filter triple `D̃_M = rowFilter (hiddenRows M̂) (θ_row (M, ·))` (`locations.tex`
231–233, `LAppRowWeights.rowFilter`). -/
def rowFiltersOf [Fintype κ] (t : TC.HiddenTriple (TC.Dat k) κ) (θ_row : HiddenMat × κ → ℝ) :
    HiddenMat → CMatrix (TC.Dat k) :=
  fun m => rowFilter (TC.hiddenRows (hiddenMatOf t m)) fun r => θ_row (m, r)

variable [Fintype κ]

variable (k κ) in
/-- Composed chain operator on `AuxEnv` for a word `w`, slot tuple `s` and per-step filter matrices
`D : Fin w.length → CMatrix (Dat k)`. -/
def wordChainOp (w : List Change) (s : Fin w.length → Fin P.L)
    (D : Fin w.length → CMatrix (TC.Dat k)) : CMatrix (AuxEnv P k κ) :=
  listProdRev (List.ofFn fun q : Fin w.length =>
    stepOp P k κ w[q] (s q) * auxFilter P k κ (D q))

variable (k κ) in
/-- **Slot-distinct sum operator** for a word `w`, initial mask `baseCfg`, and matrix filters
`D : HiddenMat → CMatrix (Dat k)` (the object decomposed by coloring in `LAppChangeOps`). -/
def wordOpDistinct (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (D : HiddenMat → CMatrix (TC.Dat k)) : CMatrix (AuxEnv P k κ) :=
  ∑ s ∈ validSlotTuples P baseCfg w,
    wordChainOp P k κ w s fun q => D w[q].inMat

theorem wordOpDistinct_nil (baseCfg : Fin P.L → SlotInsert k)
    (D : HiddenMat → CMatrix (TC.Dat k)) :
    wordOpDistinct P k κ baseCfg [] D = 1 := by
  have h : validSlotTuples P baseCfg [] = {Fin.elim0} := by
    ext s
    simp only [validSlotTuples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext q; exact Fin.elim0 q
    · intro hs; subst hs; exact ⟨fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩
  rw [wordOpDistinct, h, Finset.sum_singleton, wordChainOp]
  rfl

/-! ### Algebraic properties of `liftEnv`, `liftFREnv`, `rearrange`, `auxBlock`, `stepOp` -/

omit [Fintype κ] in
theorem liftEnv_envSlotOp (s : Fin P.L) (Q : CMatrix (LC.Lab1 k κ)) :
    liftEnv P k κ (envSlotOp P s Q) = slotEnvOp P s Q := by
  ext ω' ω
  simp only [liftEnv, envSlotOp, slotEnvOp, Matrix.of_apply]
  split_ifs <;> tauto

omit [DecidableEq κ] [Fintype κ] in
theorem liftEnv_envMaskOp (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    liftEnv P k κ (envMaskOp P Q) = envProdOp P Q := by
  ext ω' ω
  simp only [liftEnv, envMaskOp, envProdOp, Matrix.of_apply]
  rfl

omit [Fintype κ] in
theorem liftEnv_baseEnvMask (baseCfg : Fin P.L → SlotInsert k) :
    liftEnv P k κ (baseEnvMask P κ baseCfg) = basePsiMask P κ baseCfg :=
  liftEnv_envMaskOp P _

theorem basePsiMask_full_mulVec_ψ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : LC.Theta1 k κ) :
    basePsiMask P κ (fun _ => .full) *ᵥ ψ P S pA ηA pB ηB r π θ =
      ψ P S pA ηA pB ηB r π θ :=
  envProdOp_one_mulVec_ψ P S pA ηA pB ηB r π θ

omit [DecidableEq κ] [Fintype κ] in
theorem liftFREnv_one_kron (X : CMatrix (LowEnv P k κ)) :
    liftFREnv P k κ ((1 : CMatrix (Aux k)) ⊗ₖ X) = liftEnv P k κ X := by
  ext ω' ω
  simp only [liftFREnv, liftEnv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rcases h with ⟨h1, h2⟩
    simp [h1, h2]
  · rw [if_neg h]
    split_ifs with hs hp
    · exfalso; apply h
      rcases hs with ⟨h1b, h1c, h2a, h2c⟩
      rcases Prod.mk.inj hp with ⟨h1a, h2b⟩
      refine ⟨Prod.ext (Prod.ext h1a h1b) h1c, Prod.ext h2a (Prod.ext h2b h2c)⟩
    · simp
    · rfl

theorem liftFREnv_mul (X Y : CMatrix (AuxEnv P k κ)) :
    liftFREnv P k κ (X * Y) = liftFREnv P k κ X * liftFREnv P k κ Y := by
  ext ω' ω
  simp only [liftFREnv, Matrix.of_apply, Matrix.mul_apply]
  by_cases hs : ω'.1.1.2 = ω.1.1.2 ∧ ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω'.2.1.2.2 = ω.2.1.2.2
  · rcases hs with ⟨h1, h2, h3, h4⟩
    rw [if_pos ⟨h1, h2, h3, h4⟩]
    let Spec := (Fin 2 × P.Junk) × (Fin 2 × Fin 2)
    let eEquiv : Spec × AuxEnv P k κ ≃ PsiCfg P k κ :=
      { toFun := fun ((⟨h, z⟩, ⟨c, h'⟩), ⟨⟨f, r⟩, e⟩) => (((f, h), z), (c, r, h'), e)
        invFun := fun ⟨⟨⟨f, h⟩, z⟩, ⟨c, r, h'⟩, e⟩ => ((⟨h, z⟩, ⟨c, h'⟩), ⟨⟨f, r⟩, e⟩)
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _⟩, _⟩ => rfl }
    let sp0 : Spec := ((ω.1.1.2, ω.1.2), (ω.2.1.1, ω.2.1.2.2))
    rw [← Equiv.sum_comp eEquiv]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single sp0]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rcases a with ⟨⟨d, r⟩, e⟩
      simp [eEquiv, sp0, h1, h2, h3, h4]
    · intro sp _ hsp
      refine Finset.sum_eq_zero fun a _ => ?_
      rcases sp with ⟨⟨h', z⟩, ⟨c, h''⟩⟩
      rcases a with ⟨⟨d, r⟩, e⟩
      have hne : ¬ (h' = ω.1.1.2 ∧ z = ω.1.2 ∧ c = ω.2.1.1 ∧ h'' = ω.2.1.2.2) :=
        fun ⟨ha, hb, hc, hd⟩ => by subst ha; subst hb; subst hc; subst hd; exact hsp rfl
      simp [eEquiv, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun ω'' _ => ?_
    split_ifs with ha hb
    · exfalso; apply hs
      exact ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.1.trans hb.2.2.1,
        ha.2.2.2.trans hb.2.2.2⟩
    · simp
    · simp
    · simp

theorem liftEnv_mul (X Y : CMatrix (LowEnv P k κ)) :
    liftEnv P k κ (X * Y) = liftEnv P k κ X * liftEnv P k κ Y := by
  rw [← liftFREnv_one_kron, ← liftFREnv_one_kron, ← liftFREnv_one_kron, ← liftFREnv_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq κ] [Fintype κ] in
theorem liftFREnv_conjTranspose (X : CMatrix (AuxEnv P k κ)) :
    (liftFREnv P k κ X)ᴴ = liftFREnv P k κ Xᴴ := by
  ext ω' ω
  simp only [Matrix.conjTranspose_apply, liftFREnv, Matrix.of_apply]
  by_cases h : ω'.1.1.2 = ω.1.1.2 ∧ ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω'.2.1.2.2 = ω.2.1.2.2
  · have h' : ω.1.1.2 = ω'.1.1.2 ∧ ω.1.2 = ω'.1.2 ∧ ω.2.1.1 = ω'.2.1.1 ∧ ω.2.1.2.2 = ω'.2.1.2.2 :=
      ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    rw [if_pos h', if_pos h]
  · have h' : ¬(ω.1.1.2 = ω'.1.1.2 ∧ ω.1.2 = ω'.1.2 ∧ ω.2.1.1 = ω'.2.1.1 ∧ ω.2.1.2.2 = ω'.2.1.2.2) :=
      fun h0 => h ⟨h0.1.symm, h0.2.1.symm, h0.2.2.1.symm, h0.2.2.2.symm⟩
    rw [if_neg h', if_neg h, star_zero]

omit [DecidableEq κ] [Fintype κ] in
theorem liftEnv_conjTranspose (X : CMatrix (LowEnv P k κ)) :
    (liftEnv P k κ X)ᴴ = liftEnv P k κ Xᴴ := by
  rw [← liftFREnv_one_kron, ← liftFREnv_one_kron, liftFREnv_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

@[simp] theorem rearrange_rearrange {E : Type*} (W : CMatrix (Aux k × E)) :
    rearrange (rearrange W) = W := by
  ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩; rfl

theorem rearrange_mul_one_kron {E : Type*} [Fintype E] [DecidableEq E]
    (W : CMatrix (Aux k × E)) (G : CMatrix E) :
    rearrange (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) =
      rearrange W * ((1 : CMatrix (Aux k)) ⊗ₖ G) := by
  ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩
  simp only [rearrange, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (a, j), Finset.sum_eq_single (a, i)]
  · simp
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rearrange_one_kron_mul {E : Type*} [Fintype E] [DecidableEq E]
    (G : CMatrix E) (W : CMatrix (Aux k × E)) :
    rearrange (((1 : CMatrix (Aux k)) ⊗ₖ G) * W) =
      ((1 : CMatrix (Aux k)) ⊗ₖ G) * rearrange W := by
  ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩
  simp only [rearrange, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (g, i), Finset.sum_eq_single (g, j)]
  · simp
  · intro q _ hq; simp [Ne.symm hq]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq; simp [Ne.symm hq]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem auxBlock_mul_one_kron {E : Type*} [Fintype E] [DecidableEq E]
    (W : CMatrix (Aux k × E)) (G : CMatrix E) (p q : Aux k) :
    auxBlock (W * ((1 : CMatrix (Aux k)) ⊗ₖ G)) p q = auxBlock W p q * G := by
  ext e' e
  simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'; simp [hq']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem auxBlock_one_kron_mul {E : Type*} [Fintype E] [DecidableEq E]
    (G : CMatrix E) (W : CMatrix (Aux k × E)) (p q : Aux k) :
    auxBlock (((1 : CMatrix (Aux k)) ⊗ₖ G) * W) p q = G * auxBlock W p q := by
  ext e' e
  simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
  · simp
  · intro p' _ hp'; simp [Ne.symm hp']
  · intro h; exact absurd (Finset.mem_univ _) h

namespace LAppSequencesAux

private theorem psiRegs_op1_out_single {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (g a : TC.Dat k) (ω' ω : PsiCfg P k κ) :
    (psiRegs P k κ).op1 .out (Matrix.single g a 1) ω' ω =
      if ω'.1.1.1 = g ∧ ω.1.1.1 = a ∧ ω'.1.1.2 = ω.1.1.2 ∧ ω'.1.2 = ω.1.2 ∧ ω'.2 = ω.2 then
        1
      else 0 := by
  rw [TC.Regs.op1_apply]
  cases hl : ((psiRegs P k κ).lens .out).link ω' ω with
  | none =>
    simp only [Option.elim_none]
    symm; rw [if_neg]
    rintro ⟨hg, ha, hh, hz, h2⟩
    have heq : ((psiRegs P k κ).lens .out).set ω' ω.1.1.1 = ω := by
      rcases ω' with ⟨⟨⟨f', h'⟩, z'⟩, r', e'⟩
      rcases ω with ⟨⟨⟨f, h⟩, z⟩, r, e⟩
      simp only at hh hz h2
      rcases Prod.mk.inj h2 with ⟨hr, he⟩
      subst hh; subst hz; subst hr; subst he
      rfl
    have hsome : ((psiRegs P k κ).lens .out).link ω' ω = some (ω'.1.1.1, ω.1.1.1) :=
      (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .out)).mpr ⟨rfl, heq⟩
    rw [hl] at hsome; cases hsome
  | some p =>
    obtain ⟨v', v⟩ := p
    obtain ⟨hg', hs⟩ := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .out)).mp hl
    have hv' : v' = ω'.1.1.1 := Option.some.inj hg'.symm
    subst hv'
    rcases ω' with ⟨⟨⟨f', h'⟩, z'⟩, r', e'⟩
    rcases ω with ⟨⟨⟨f, h⟩, z⟩, r, e⟩
    change (((v, h'), z'), r', e') = (((f, h), z), r, e) at hs
    cases hs
    simp only [Option.elim_some, Matrix.single_apply, and_true]
    by_cases h1 : g = f' ∧ a = v
    · rw [if_pos h1, if_pos ⟨h1.1.symm, h1.2.symm⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩)]

private theorem psiRegs_op1_ref_single {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j i : TC.Dat k) (ω' ω : PsiCfg P k κ) :
    (psiRegs P k κ).op1 .ref (Matrix.single j i 1) ω' ω =
      if ω'.2.1.2.1 = j ∧ ω.2.1.2.1 = i ∧ ω'.1 = ω.1 ∧ ω'.2.1.1 = ω.2.1.1 ∧
          ω'.2.1.2.2 = ω.2.1.2.2 ∧ ω'.2.2 = ω.2.2 then
        1
      else 0 := by
  rw [TC.Regs.op1_apply]
  cases hl : ((psiRegs P k κ).lens .ref).link ω' ω with
  | none =>
    simp only [Option.elim_none]
    symm; rw [if_neg]
    rintro ⟨hj, hi, h1, hc, hh', he⟩
    have heq : ((psiRegs P k κ).lens .ref).set ω' ω.2.1.2.1 = ω := by
      rcases ω' with ⟨o', ⟨c', d', h''⟩, e'⟩
      rcases ω with ⟨o, ⟨c, d, h'''⟩, e⟩
      simp only at h1 hc hh' he
      subst h1; subst hc; subst hh'; subst he
      rfl
    have hsome : ((psiRegs P k κ).lens .ref).link ω' ω = some (ω'.2.1.2.1, ω.2.1.2.1) :=
      (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .ref)).mpr ⟨rfl, heq⟩
    rw [hl] at hsome; cases hsome
  | some p =>
    obtain ⟨v', v⟩ := p
    obtain ⟨hg', hs⟩ := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .ref)).mp hl
    have hv' : v' = ω'.2.1.2.1 := Option.some.inj hg'.symm
    subst hv'
    rcases ω' with ⟨o', ⟨c', d', h''⟩, e'⟩
    rcases ω with ⟨o, ⟨c, d, h'''⟩, e⟩
    change (o', (c', v, h''), e') = (o, (c, d, h'''), e) at hs
    cases hs
    simp only [Option.elim_some, Matrix.single_apply, and_true]
    by_cases h1 : j = d' ∧ i = v
    · rw [if_pos h1, if_pos ⟨h1.1.symm, h1.2.symm⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩)]

private theorem psiRegs_op1_out_mul_ref_mul_liftEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (g a j i : TC.Dat k) (B : CMatrix (LowEnv P k κ)) (ω' ω : PsiCfg P k κ) :
    ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
      (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
      liftEnv P k κ B) ω' ω =
      if ω'.1.1.1 = g ∧ ω.1.1.1 = a ∧ ω'.2.1.2.1 = j ∧ ω.2.1.2.1 = i ∧
          ω'.1.1.2 = ω.1.1.2 ∧ ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω'.2.1.2.2 = ω.2.1.2.2 then
        B ω'.2.2 ω.2.2
      else 0 := by
  have h12 : ∀ ω₁ : PsiCfg P k κ,
      ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1)) ω' ω₁ =
      if ω'.1.1.1 = g ∧ ω₁.1.1.1 = a ∧ ω'.2.1.2.1 = j ∧ ω₁.2.1.2.1 = i ∧
          ω'.1.1.2 = ω₁.1.1.2 ∧ ω'.1.2 = ω₁.1.2 ∧ ω'.2.1.1 = ω₁.2.1.1 ∧
          ω'.2.1.2.2 = ω₁.2.1.2.2 ∧ ω'.2.2 = ω₁.2.2 then 1 else 0 := by
    intro ω₁
    rw [Matrix.mul_apply]
    let mid : PsiCfg P k κ := (((ω₁.1.1.1, ω'.1.1.2), ω'.1.2), ω'.2)
    rw [Finset.sum_eq_single mid]
    · rw [psiRegs_op1_out_single, psiRegs_op1_ref_single]
      rcases ω₁ with ⟨⟨⟨f₁, h₁⟩, z₁⟩, ⟨c₁, d₁, h₁'⟩, e₁⟩
      rcases ω' with ⟨⟨⟨f', h'⟩, z'⟩, ⟨c', d', h''⟩, e'⟩
      dsimp only [mid]
      by_cases hcond : f' = g ∧ f₁ = a ∧ d' = j ∧ d₁ = i ∧
          h' = h₁ ∧ z' = z₁ ∧ c' = c₁ ∧ h'' = h₁' ∧ e' = e₁
      · rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp
      · rw [if_neg hcond]
        split_ifs with h1 h2
        · exfalso; apply hcond
          rcases h1 with ⟨hf', hf₁, _⟩
          rcases h2 with ⟨hr', hr₁, hh, hrc, hrh, he⟩
          exact ⟨hf', hf₁, hr', hr₁, congrArg (fun x => x.1.2) hh, congrArg Prod.snd hh,
            hrc, hrh, he⟩
        · simp
        · simp
        · simp
    · intro x _ hx
      rw [psiRegs_op1_out_single, psiRegs_op1_ref_single]
      split_ifs with ha hb
      · exfalso; apply hx
        rcases ω₁ with ⟨⟨⟨f₁, h₁⟩, z₁⟩, r₁, e₁⟩
        rcases x with ⟨⟨⟨fx, hx'⟩, zx⟩, rx, ex⟩
        rcases ω' with ⟨⟨⟨f', h'⟩, z'⟩, r', e'⟩
        simp only [mid] at ha hb ⊢
        rcases ha with ⟨_, hfx, hhx, hzx, hrx⟩
        have hfx1 : fx = f₁ := congrArg (fun t => t.1.1) hb.2.2.1
        rcases Prod.mk.inj hrx with ⟨hrr, hee⟩
        subst hhx; subst hzx; subst hrr; subst hee; subst hfx1
        rfl
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply]
  let mid : PsiCfg P k κ := (ω.1, ω.2.1, ω'.2.2)
  rw [Finset.sum_eq_single mid]
  · rw [h12, liftEnv, Matrix.of_apply]
    rcases ω' with ⟨⟨⟨f', h'⟩, z'⟩, ⟨c', r', h''⟩, e'⟩
    rcases ω with ⟨⟨⟨f, h⟩, z⟩, ⟨c, r, h'''⟩, e⟩
    dsimp only [mid]
    by_cases hcond : f' = g ∧ f = a ∧ r' = j ∧ r = i ∧
        h' = h ∧ z' = z ∧ c' = c ∧ h'' = h'''
    · rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp
    · rw [if_neg hcond]
      split_ifs with h1 h2
      · exfalso; apply hcond
        rcases h1 with ⟨hf', hf, hr', hr, hh, hz, hc, hh', _⟩
        exact ⟨hf', hf, hr', hr, hh, hz, hc, hh'⟩
      · simp
      · simp
      · simp
  · intro x _ hx
    rw [h12, liftEnv, Matrix.of_apply]
    split_ifs with ha hb
    · exfalso; apply hx
      rcases x with ⟨ox, rx, ex⟩
      rcases ω with ⟨o, r, e⟩
      simp only [mid] at ha hb ⊢
      rcases hb with ⟨hbo, hbr⟩
      subst hbo; subst hbr
      exact Prod.ext rfl (Prod.ext rfl ha.2.2.2.2.2.2.2.2.symm)
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem stepOp_fwd_tag_of_ne_zero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {c : Change} (hc : c.isFwd = true) (s : Fin P.L) {p' p : AuxEnv P k κ}
    (h : stepOp P k κ c s p' p ≠ 0) :
    isSlotTagP P s (p'.2 s) = true ∧ isSlotTagC P s (p.2 s) = true := by
  cases c <;> simp [Change.isFwd] at hc
  · simp only [stepOp, stepOpFwdA, Matrix.of_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp] at h
    rcases h.1 with ⟨_, hP, hC⟩
    exact ⟨(isSlotTagP_eq_true_iff P s _).mpr ⟨_, _, hP⟩,
      (isSlotTagC_eq_true_iff P s _).mpr ⟨_, _, hC⟩⟩
  · simp only [stepOp, stepOpFwdB, Matrix.of_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp] at h
    rcases h.1 with ⟨_, hP, hC⟩
    exact ⟨(isSlotTagP_eq_true_iff P s _).mpr ⟨_, _, hP⟩,
      (isSlotTagC_eq_true_iff P s _).mpr ⟨_, _, hC⟩⟩

private theorem stepOp_rev_tag_of_ne_zero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {c : Change} (hc : c.isFwd = false) (s : Fin P.L) {p' p : AuxEnv P k κ}
    (h : stepOp P k κ c s p' p ≠ 0) :
    isSlotTagC P s (p'.2 s) = true ∧ isSlotTagP P s (p.2 s) = true := by
  have h' : stepOp P k κ c.dual s p p' ≠ 0 := by
    rw [stepOp_dual, Matrix.conjTranspose_apply, star_ne_zero]
    exact h
  have hd : c.dual.isFwd = true := by rw [Change.isFwd_dual, hc]; rfl
  exact (stepOp_fwd_tag_of_ne_zero P hd s h').symm

open scoped Matrix.Norms.L2Operator in
private theorem norm_one_kron_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : CMatrix β) :
    ‖(1 : CMatrix α) ⊗ₖ A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def ((1 : CMatrix α) ⊗ₖ A)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hsq : ‖((1 : CMatrix α) ⊗ₖ A).toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    let xa : EuclideanSpace ℂ β := WithLp.toLp 2 fun b => x (a, b)
    have hmul : ‖A.toEuclideanLin xa‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖xa‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec xa) 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    show ‖∑ q : α × β, (((1 : CMatrix α) ⊗ₖ A) (a, b') q) * x q‖ = ‖∑ b : β, A b' b * x (a, b)‖
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [Matrix.kroneckerMap_apply]
    · intro a' _ ha'; simp [Matrix.kroneckerMap_apply, ha'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ‖((1 : CMatrix α) ⊗ₖ A).toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖
  nlinarith [norm_nonneg (((1 : CMatrix α) ⊗ₖ A).toEuclideanLin x),
    mul_nonneg (norm_nonneg A) (norm_nonneg x)]

open scoped Matrix.Norms.L2Operator in
private theorem norm_kron_one_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : CMatrix α) :
    ‖A ⊗ₖ (1 : CMatrix β)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (A ⊗ₖ (1 : CMatrix β))]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hsq : ‖(A ⊗ₖ (1 : CMatrix β)).toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    let xb : EuclideanSpace ℂ α := WithLp.toLp 2 fun a => x (a, b)
    have hmul : ‖A.toEuclideanLin xb‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖xb‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec xb) 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun a' _ => ?_
    congr 1
    show ‖∑ q : α × β, ((A ⊗ₖ (1 : CMatrix β)) (a', b) q) * x q‖ = ‖∑ a : α, A a' a * x (a, b)‖
    congr 1
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply]
    · intro b' _ hb'; simp [Matrix.kroneckerMap_apply, hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ‖(A ⊗ₖ (1 : CMatrix β)).toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖
  nlinarith [norm_nonneg ((A ⊗ₖ (1 : CMatrix β)).toEuclideanLin x),
    mul_nonneg (norm_nonneg A) (norm_nonneg x)]

end LAppSequencesAux

/-- Index expansion of `liftFREnv (rearrange M)` in terms of `op1 .out`, `op1 .ref` and
`auxBlock M (g, i) (a, j)` (connects closed sequences to `crossWith_eq_inner`). -/
theorem liftFREnv_rearrange_eq_sum (M : CMatrix (AuxEnv P k κ)) (x y : PsiCfg P k κ → ℂ) :
    star x ⬝ᵥ (liftFREnv P k κ (rearrange M) *ᵥ y) =
      ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        star x ⬝ᵥ (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          liftEnv P k κ (auxBlock M (g, i) (a, j))) *ᵥ y) := by
  have hmat : liftFREnv P k κ (rearrange M) =
      ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        (psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          liftEnv P k κ (auxBlock M (g, i) (a, j)) := by
    ext ω' ω
    simp only [Matrix.sum_apply, LAppSequencesAux.psiRegs_op1_out_mul_ref_mul_liftEnv,
      liftFREnv, rearrange, auxBlock, Matrix.of_apply]
    rw [Finset.sum_eq_single ω.1.1.1]
    · rw [Finset.sum_eq_single ω.2.1.2.1]
      · rw [Finset.sum_eq_single ω'.1.1.1]
        · rw [Finset.sum_eq_single ω'.2.1.2.1]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro g _ hg; exact Finset.sum_eq_zero fun j _ => by simp [hg.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; exact Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun j _ => by simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun j _ => by simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmat]
  simp_rw [Matrix.sum_mulVec, dotProduct_sum]

/-- Paper display (`locations.tex` line 200) for `stepOpFwdA`. -/
theorem stepOp_eq_sum_fwdA (s : Fin P.L) :
    stepOp P k κ .fwdA s =
      ((2 ^ k : ℂ)⁻¹) • ∑ a : TC.Dat k, ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        (Matrix.single (u, v) (a, l) (1 : ℂ) : CMatrix (Aux k)) ⊗ₖ
          envSlotOp P s (liftTagOp κ (fwdTagMat l v u a)) := by
  ext ⟨⟨u₀, v₀⟩, e'⟩ ⟨⟨a₀, l₀⟩, e⟩
  simp only [stepOp, stepOpFwdA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single l₀]
    · rw [Finset.sum_eq_single u₀]
      · rw [Finset.sum_eq_single v₀]
        · simp only [and_self, ↓reduceIte, one_mul, envSlotOp, Matrix.of_apply]
          by_cases hoff : ∀ s' : Fin P.L, s' ≠ s → e' s' = e s'
          · have hL : ((∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
                e' s = some (slotLab P s (.tagP l₀ v₀)) ∧
                e s = some (slotLab P s (.tagC u₀ a₀))) ↔
              (e' s = some (slotLab P s (.tagP l₀ v₀)) ∧
                e s = some (slotLab P s (.tagC u₀ a₀))) := ⟨And.right, fun h => ⟨hoff, h⟩⟩
            rw [if_congr hL rfl rfl, if_pos hoff]
            cases hs : P.pattern s <;> cases h1 : e' s with
            | none => simp [slotLab, hs]
            | some x =>
              cases x <;> cases h2 : e s with
              | none => simp [slotLab, hs]
              | some y =>
                cases y <;> simp only [slotLab, hs, liftTagOp, fwdTagMat, Matrix.of_apply,
                  Matrix.single_apply, reduceCtorEq, Option.some.injEq, Sum.inl.injEq,
                  Sum.inr.injEq, and_false, false_and, ↓reduceIte, mul_zero]
                all_goals first
                  | rfl
                  | (rename_i l' l; cases l' <;> cases l <;>
                      simp [TagLab.ofLab1?, TagLab.tagP.injEq, TagLab.tagC.injEq, eq_comm])
          · have hL : ¬ ((∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
                e' s = some (slotLab P s (.tagP l₀ v₀)) ∧
                e s = some (slotLab P s (.tagC u₀ a₀))) := fun h => hoff h.1
            rw [if_neg hL, if_neg hoff, mul_zero]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun v _ => by simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Paper display (`locations.tex` line 202) for `stepOpFwdB`. -/
theorem stepOp_eq_sum_fwdB (s : Fin P.L) :
    stepOp P k κ .fwdB s =
      ((2 ^ k : ℂ)⁻¹) • ∑ g : TC.Dat k, ∑ i : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        (Matrix.single (u, v) (g, i) (1 : ℂ) : CMatrix (Aux k)) ⊗ₖ
          envSlotOp P s (liftTagOp κ (fwdTagMat i u v g)) := by
  ext ⟨⟨u₀, v₀⟩, e'⟩ ⟨⟨g₀, i₀⟩, e⟩
  simp only [stepOp, stepOpFwdB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single g₀]
  · rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single u₀]
      · rw [Finset.sum_eq_single v₀]
        · simp only [and_self, ↓reduceIte, one_mul, envSlotOp, Matrix.of_apply]
          by_cases hoff : ∀ s' : Fin P.L, s' ≠ s → e' s' = e s'
          · have hL : ((∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
                e' s = some (slotLab P s (.tagP i₀ u₀)) ∧
                e s = some (slotLab P s (.tagC v₀ g₀))) ↔
              (e' s = some (slotLab P s (.tagP i₀ u₀)) ∧
                e s = some (slotLab P s (.tagC v₀ g₀))) := ⟨And.right, fun h => ⟨hoff, h⟩⟩
            rw [if_congr hL rfl rfl, if_pos hoff]
            cases hs : P.pattern s <;> cases h1 : e' s with
            | none => simp [slotLab, hs]
            | some x =>
              cases x <;> cases h2 : e s with
              | none => simp [slotLab, hs]
              | some y =>
                cases y <;> simp only [slotLab, hs, liftTagOp, fwdTagMat, Matrix.of_apply,
                  Matrix.single_apply, reduceCtorEq, Option.some.injEq, Sum.inl.injEq,
                  Sum.inr.injEq, and_false, false_and, ↓reduceIte, mul_zero]
                all_goals first
                  | rfl
                  | (rename_i l' l; cases l' <;> cases l <;>
                      simp [TagLab.ofLab1?, TagLab.tagP.injEq, TagLab.tagC.injEq, eq_comm])
          · have hL : ¬ ((∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
                e' s = some (slotLab P s (.tagP i₀ u₀)) ∧
                e s = some (slotLab P s (.tagC v₀ g₀))) := fun h => hoff h.1
            rw [if_neg hL, if_neg hoff, mul_zero]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro g _ hg; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun v _ => by simp [hg]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Same-slot same-direction vanishing** (`locations.tex` line 215, for `LAppChangeOps`
coloring): if `X` leaves the slot-`s` environment coordinate unchanged (as any product of
`auxFilter _` and `stepOp _ s'` with `s' ≠ s` does), then applying two changes of the same
direction (`c₁.isFwd = c₂.isFwd`) at the same slot `s` gives `0`. -/
theorem stepOp_mul_preservesSlot_mul_stepOp_eq_zero {c₁ c₂ : Change} (hdir : c₁.isFwd = c₂.isFwd)
    (s : Fin P.L) (X : CMatrix (AuxEnv P k κ))
    (hX : ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → X p' p = 0) :
    stepOp P k κ c₂ s * X * stepOp P k κ c₁ s = 0 := by
  ext p' p
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun q₁ _ => ?_
  by_cases h1 : stepOp P k κ c₁ s q₁ p = 0
  · simp [h1]
  · rw [Finset.sum_eq_zero]
    · simp
    · intro q₂ _
      by_cases h2 : stepOp P k κ c₂ s p' q₂ = 0
      · simp [h2]
      · by_cases hX0 : X q₂ q₁ = 0
        · simp [hX0]
        · exfalso
          have hseq : q₂.2 s = q₁.2 s := by
            by_contra hne; exact hX0 (hX q₂ q₁ hne)
          cases hd : c₁.isFwd
          · have hd2 : c₂.isFwd = false := hdir.symm.trans hd
            have ht1 := (LAppSequencesAux.stepOp_rev_tag_of_ne_zero P hd s h1).1
            have ht2 := (LAppSequencesAux.stepOp_rev_tag_of_ne_zero P hd2 s h2).2
            rw [hseq] at ht2
            exact not_isSlotTagP_and_isSlotTagC P s (q₁.2 s) ⟨ht2, ht1⟩
          · have hd2 : c₂.isFwd = true := hdir.symm.trans hd
            have ht1 := (LAppSequencesAux.stepOp_fwd_tag_of_ne_zero P hd s h1).1
            have ht2 := (LAppSequencesAux.stepOp_fwd_tag_of_ne_zero P hd2 s h2).2
            rw [hseq] at ht2
            exact not_isSlotTagP_and_isSlotTagC P s (q₁.2 s) ⟨ht1, ht2⟩

end AuxOperators

/-! ### L2 operator-norm bounds for `LAppChangeOps` -/

section Norms

open scoped Matrix.Norms.L2Operator

variable {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem norm_rowFiltersOf_le (t : TC.HiddenTriple (TC.Dat k) κ) (θ_row : HiddenMat × κ → ℝ)
    (m : HiddenMat) : ‖rowFiltersOf t θ_row m‖ ≤ 2 :=
  norm_rowFilter_le _ (TC.norm_hiddenRows_le (hiddenMatOf t m)) _

theorem norm_transpose_rowFiltersOf_le (t : TC.HiddenTriple (TC.Dat k) κ)
    (θ_row : HiddenMat × κ → ℝ) (m : HiddenMat) :
    ‖(rowFiltersOf t θ_row m)ᵀ‖ ≤ 2 :=
  norm_transpose_rowFilter_le _ (TC.norm_hiddenRows_le (hiddenMatOf t m)) _

theorem norm_auxFilter_le (M : CMatrix (TC.Dat k)) :
    ‖auxFilter P k κ M‖ ≤ ‖Mᵀ‖ := by
  rw [auxFilter]
  exact (LAppSequencesAux.norm_kron_one_le _).trans (LAppSequencesAux.norm_one_kron_le Mᵀ)

theorem norm_auxFilter_rowFiltersOf_le (t : TC.HiddenTriple (TC.Dat k) κ)
    (θ_row : HiddenMat × κ → ℝ) (m : HiddenMat) :
    ‖auxFilter P k κ (rowFiltersOf t θ_row m)‖ ≤ 2 :=
  (norm_auxFilter_le P _).trans (norm_transpose_rowFiltersOf_le t θ_row m)

theorem norm_auxBlock_le {E : Type*} [Fintype E] [DecidableEq E]
    (W : CMatrix (Aux k × E)) (p q : Aux k) :
    ‖auxBlock W p q‖ ≤ ‖W‖ := by
  rw [Matrix.l2_opNorm_def (auxBlock W p q)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : EuclideanSpace ℂ (Aux k × E) := WithLp.toLp 2 fun r => if r.1 = q then x r.2 else 0
  have hynorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single q]
    · simp [y]
    · intro q' _ hq'; simp [y, hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : ‖W.toEuclideanLin y‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (W.l2_opNorm_mulVec y) 2
  have hsq : ‖(auxBlock W p q).toEuclideanLin x‖ ^ 2 ≤ (‖W‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, ← hynorm]
    refine le_trans ?_ hmul
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hle : ∑ e' : E, ‖(W.toEuclideanLin y).ofLp (p, e')‖ ^ 2 ≤
        ∑ p' : Aux k, ∑ e' : E, ‖(W.toEuclideanLin y).ofLp (p', e')‖ ^ 2 :=
      Finset.single_le_sum (f := fun p' : Aux k => ∑ e' : E, ‖(W.toEuclideanLin y).ofLp (p', e')‖ ^ 2)
        (fun p' _ => Finset.sum_nonneg fun e' _ => sq_nonneg _) (Finset.mem_univ p)
    refine le_trans (le_of_eq ?_) hle
    refine Finset.sum_congr rfl fun e' _ => ?_
    congr 1
    show ‖∑ e : E, W (p, e') (q, e) * x e‖ =
      ‖∑ r : Aux k × E, W (p, e') r * (if r.1 = q then x r.2 else 0)‖
    congr 1
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  change ‖(auxBlock W p q).toEuclideanLin x‖ ≤ ‖W‖ * ‖x‖
  nlinarith [norm_nonneg ((auxBlock W p q).toEuclideanLin x),
    mul_nonneg (norm_nonneg W) (norm_nonneg x)]

theorem norm_liftFREnv_le (X : CMatrix (AuxEnv P k κ)) :
    ‖liftFREnv P k κ X‖ ≤ ‖X‖ := by
  rw [Matrix.l2_opNorm_def (liftFREnv P k κ X)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let Spec := (Fin 2 × P.Junk) × (Fin 2 × Fin 2)
  let emb : Spec × AuxEnv P k κ → PsiCfg P k κ :=
    fun ((⟨h, z⟩, ⟨c, h'⟩), ⟨⟨f, r⟩, e⟩) => (((f, h), z), (c, r, h'), e)
  have hemb_bij : Function.Bijective emb := by
    constructor
    · rintro ⟨⟨⟨h₁, z₁⟩, ⟨c₁, h₁'⟩⟩, ⟨⟨f₁, r₁⟩, e₁⟩⟩
        ⟨⟨⟨h₂, z₂⟩, ⟨c₂, h₂'⟩⟩, ⟨⟨f₂, r₂⟩, e₂⟩⟩ h
      simp only [emb, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩; rfl
    · rintro ⟨⟨⟨f, h⟩, z⟩, ⟨c, r, h'⟩, e⟩
      exact ⟨((⟨h, z⟩, ⟨c, h'⟩), ⟨⟨f, r⟩, e⟩), rfl⟩
  let eEquiv : Spec × AuxEnv P k κ ≃ PsiCfg P k κ := Equiv.ofBijective emb hemb_bij
  have hsq : ‖(liftFREnv P k κ X).toEuclideanLin x‖ ^ 2 ≤ (‖X‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp eEquiv, ← Equiv.sum_comp eEquiv]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    have hsp_le : ∀ sp : Spec,
        ∑ a' : AuxEnv P k κ, ‖((liftFREnv P k κ X).toEuclideanLin x).ofLp (eEquiv (sp, a'))‖ ^ 2 ≤
          ‖X‖ ^ 2 * ∑ a : AuxEnv P k κ, ‖x.ofLp (eEquiv (sp, a))‖ ^ 2 := fun sp => by
      let xs : EuclideanSpace ℂ (AuxEnv P k κ) := WithLp.toLp 2 fun a => x (eEquiv (sp, a))
      have hmul : ‖X.toEuclideanLin xs‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖xs‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (X.l2_opNorm_mulVec xs) 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hmul
      refine le_trans (le_of_eq ?_) hmul
      refine Finset.sum_congr rfl fun a' _ => ?_
      congr 1
      show ‖∑ ω : PsiCfg P k κ, liftFREnv P k κ X (eEquiv (sp, a')) ω * x ω‖ =
        ‖∑ a : AuxEnv P k κ, X a' a * x (eEquiv (sp, a))‖
      congr 1
      rw [← Equiv.sum_comp eEquiv, Fintype.sum_prod_type, Finset.sum_eq_single sp]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rcases sp with ⟨⟨h, z⟩, ⟨c, h'⟩⟩
        rcases a' with ⟨⟨f', r'⟩, e'⟩
        rcases a with ⟨⟨f, r⟩, e⟩
        simp [eEquiv, emb, liftFREnv]
      · intro sp' _ hsp'
        refine Finset.sum_eq_zero fun a _ => ?_
        rcases sp with ⟨⟨h, z⟩, ⟨c, h'⟩⟩
        rcases sp' with ⟨⟨h₂, z₂⟩, ⟨c₂, h₂'⟩⟩
        rcases a' with ⟨⟨f', r'⟩, e'⟩
        rcases a with ⟨⟨f, r⟩, e⟩
        have hne : ¬ (h = h₂ ∧ z = z₂ ∧ c = c₂ ∧ h' = h₂') := fun ⟨hh, hz, hc, hh'⟩ => by
          subst hh; subst hz; subst hc; subst hh'; exact hsp' rfl
        simp [eEquiv, emb, liftFREnv, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Finset.sum_le_sum fun sp _ => hsp_le sp
  change ‖(liftFREnv P k κ X).toEuclideanLin x‖ ≤ ‖X‖ * ‖x‖
  nlinarith [norm_nonneg ((liftFREnv P k κ X).toEuclideanLin x),
    mul_nonneg (norm_nonneg X) (norm_nonneg x)]

theorem norm_liftEnv_le (X : CMatrix (LowEnv P k κ)) :
    ‖liftEnv P k κ X‖ ≤ ‖X‖ := by
  rw [← liftFREnv_one_kron]
  exact (norm_liftFREnv_le P _).trans (LAppSequencesAux.norm_one_kron_le X)

end Norms

end

end Indefinite.LApp
