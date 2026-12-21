import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Bool.Count
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-!
# Fitting adaptive query words into fixed schedules (`TCWordFit`)

Tier C shared module, wave 1; it imports only Mathlib.

**Paper.** Appendix F (`app:separate`, `sections/unequal.tex`, second paragraph): for
`M_A ≤ M_B` use `m = 2M_A` blocks of one call to `A` followed by `k = ⌈M_B/M_A⌉` calls to `B`,
and "fit every adaptive schedule greedily, filling gaps with dummies"; at most `M_A` blocks use
their `A` slot and at most `⌈M_B/k⌉ ≤ M_A` blocks skip it while a query is pending, so the blocks
suffice. Section 1 (`sections/intro.tex`, paragraph before the notation): for lower bounds, `q`
adaptive calls become `q` rounds of `A` then `B`, a dummy being sent to the unused box.

**Plan.** Tier C outline Part 5.1, row `TCWordFit`, and resolution R4 (one greedy word
fit for both schedules); source plans lower-bound appendix outline §5.2 `LAppSchedule` ([S1](1),
whose proof is in §2.E) and lower-bound outline C14 step 1 and `LCFit` (the alternating word).

## Conventions

A *word* is a `List Bool`. The letter `false` is box `A` and `true` is box `B`, as for
`ICO.BudgetQueryTree.Tree.query` (`query false` calls box `A`). A *schedule* `σ : List Bool`
lists the boxes of the fixed slots of a protocol, in order. The *query word* of a branch of an
adaptive circuit lists the boxes that the branch calls, in order. `u <+ σ` is `List.Sublist`
(notation from `open scoped List`).

## Contents

* `wordBlock k = A B^k` and `wordBlocks k n = (A B^k)^n`, with lengths and letter counts.
* `alternatingWord m = (AB)^m = wordBlocks 1 m`, the schedule of Theorem 2: length `2m`, letter
  `j` is `decide (j % 2 = 1)` (the shape of `Protocol.Alternating m`), `m` letters of each kind.
* `pattern MA MB = (A B^⌈MB/MA⌉)^{2MA} = wordBlocks (MB ⌈/⌉ MA) (2 * MA)`, the schedule of
  Theorem 6: `2MA` letters `A` and `2MA·⌈MB/MA⌉ ≤ 4MB` letters `B` (when `MA ≤ MB`).
* `greedyFit σ u`: the online greedy assignment of the word `u` to the slots of `σ`. It succeeds
  exactly when `u` is a sublist of `σ` (`greedyFit_isSome_iff`: greedy subsequence matching is
  optimal), and then it is a valid assignment (`greedyFit_length`, `greedyFit_filterMap`,
  `greedyFit_slot`).
* Success of the fit: `sublist_wordBlocks` (a word with `a` letters `A` and `b` letters `B` fits
  into `(A B^k)^n` when `a + ⌈b/k⌉ ≤ n`, `k ≥ 1`), hence `sublist_alternatingWord` (length `≤ m`
  against `(AB)^m`) and `sublist_pattern` (counts `≤ (MA, MB)` against `pattern MA MB`), with the
  `greedyFit` forms `greedyFit_alternatingWord_isSome` and `greedyFit_isSome` ([S1](1)).
* `count_eq_card_filter_get`: a letter count as the number of slots carrying the letter, for
  protocols whose pattern is `σ.get`.

## Use in `TCFitTree`

The tree fit `fitTree σ T` runs the greedy algorithm along every branch of `T` at once: at
`query b` with remaining schedule `c :: σ'` it serves `b` if `c = b`, and otherwise it inserts a
dummy call of box `c` and retries. Correspondingly, if every query word of the current subtree,
prefixed by the pending letter `b`, is a sublist of `c :: σ'`, then after serving
(`List.cons_sublist_cons`) or after a dummy (`cons_sublist_cons_of_ne`) the same holds for the
remaining tree and `σ'`, and a pending letter never meets an empty schedule (`List.sublist_nil`).
The budget hypotheses enter only through `sublist_alternatingWord` (all query words have length
`≤ q ≤ m`) and `sublist_pattern_append` (counts `≤ (MA, MB)`, any padding word).
-/

open scoped List

namespace Indefinite.TC

/-! ### Blocks `(A B^k)^n` -/

/-- The block `A B^k`: one slot of box `A` (`false`) followed by `k` slots of box `B` (`true`). -/
def wordBlock (k : ℕ) : List Bool := false :: List.replicate k true

/-- The schedule `(A B^k)^n`: `n` consecutive blocks `A B^k`. -/
def wordBlocks (k n : ℕ) : List Bool := (List.replicate n (wordBlock k)).flatten

@[simp] theorem wordBlocks_zero (k : ℕ) : wordBlocks k 0 = [] := rfl

theorem wordBlocks_succ (k n : ℕ) : wordBlocks k (n + 1) = wordBlock k ++ wordBlocks k n := rfl

theorem wordBlocks_add (k n n' : ℕ) :
    wordBlocks k (n + n') = wordBlocks k n ++ wordBlocks k n' := by
  unfold wordBlocks
  rw [List.replicate_add, List.flatten_append]

@[simp] theorem wordBlock_length (k : ℕ) : (wordBlock k).length = k + 1 := by
  simp [wordBlock]

@[simp] theorem wordBlock_count_false (k : ℕ) : (wordBlock k).count false = 1 := by
  simp [wordBlock, List.count_replicate]

@[simp] theorem wordBlock_count_true (k : ℕ) : (wordBlock k).count true = k := by
  simp [wordBlock]

theorem wordBlocks_length (k n : ℕ) : (wordBlocks k n).length = n * (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordBlocks_succ, List.length_append, ih, wordBlock_length]
    ring

theorem wordBlocks_count_false (k n : ℕ) : (wordBlocks k n).count false = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordBlocks_succ, List.count_append, ih, wordBlock_count_false]
    ring

theorem wordBlocks_count_true (k n : ℕ) : (wordBlocks k n).count true = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordBlocks_succ, List.count_append, ih, wordBlock_count_true]
    ring

/-- More blocks serve more words: `(A B^k)^n` is a prefix of `(A B^k)^{n'}` for `n ≤ n'`. -/
theorem wordBlocks_sublist_wordBlocks (k : ℕ) {n n' : ℕ} (h : n ≤ n') :
    wordBlocks k n <+ wordBlocks k n' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wordBlocks_add]
  exact List.sublist_append_left _ _

namespace TCWordFitAux

/-- Product form of the block fit, with `k + 1` slots of box `B` per block: `r ≤ k + 1` left-over
`B` slots, then `a + t` fresh blocks (`a` the number of letters `A`), where the `t` extra blocks
pay for the letters `B` beyond the left-over slots (`b ≤ r + (k + 1) t`). Induction on `u`: a
letter `A` takes the `A` slot of the next block (leaving `k + 1` slots `B`), a letter `B` takes a
left-over slot, or else (`r = 0`, then `t ≥ 1`) the first `B` slot of a paid block. -/
theorem sublist_replicate_append_wordBlocks_mul (k : ℕ) (u : List Bool) :
    ∀ r t : ℕ, r ≤ k + 1 → u.count true ≤ r + (k + 1) * t →
      u <+ List.replicate r true ++ wordBlocks (k + 1) (u.count false + t) := by
  induction u with
  | nil => intro r t _ _; exact List.nil_sublist _
  | cons x u ih =>
    intro r t hr h
    cases x with
    | false =>
      have hf : (false :: u).count false = u.count false + 1 := List.count_cons_self
      have ht : (false :: u).count true = u.count true := List.count_cons_of_ne (by decide)
      rw [ht] at h
      rw [hf, show u.count false + 1 + t = u.count false + t + 1 by omega, wordBlocks_succ,
        wordBlock, List.cons_append]
      exact ((ih (k + 1) t le_rfl (by omega)).cons_cons false).trans
        (List.sublist_append_right _ _)
    | true =>
      have hf : (true :: u).count false = u.count false := List.count_cons_of_ne (by decide)
      have ht : (true :: u).count true = u.count true + 1 := List.count_cons_self
      rw [ht] at h
      rw [hf]
      rcases r with _ | r
      · rcases t with _ | t
        · omega
        · rw [Nat.left_distrib] at h
          rw [show u.count false + (t + 1) = u.count false + t + 1 by omega, wordBlocks_succ,
            wordBlock, List.replicate_succ, List.replicate_zero, List.nil_append,
            List.cons_append, List.cons_append]
          exact ((ih k t (by omega) (by omega)).cons_cons true).cons false
      · rw [List.replicate_succ, List.cons_append]
        exact (ih r t (by omega) (by omega)).cons_cons true

/-- Induction form of `sublist_wordBlocks`: `r ≤ k` unused slots of box `B` are left in the
current block, followed by `n` fresh blocks.

Proof route (induction on `u`, generalizing `r` and `n`): a letter `B` takes a left-over `B` slot
if `r ≥ 1`, and otherwise the first `B` slot of the next block, leaving `k - 1`; a letter `A`
takes the `A` slot of the next block (skipping the `r` left-over slots), leaving `k`. In each
case the bound `a + ⌈(b - r)/k⌉ ≤ n` passes to the rest, using `⌈x/k⌉ = ⌈(x - k)/k⌉ + 1` for
`x ≥ 1` and the monotonicity of `⌈·/k⌉` (`r ≤ k`). -/
theorem sublist_replicate_append_wordBlocks {k : ℕ} (hk : 1 ≤ k) (u : List Bool) (r n : ℕ)
    (hr : r ≤ k) (h : u.count false + (u.count true - r) ⌈/⌉ k ≤ n) :
    u <+ List.replicate r true ++ wordBlocks k n := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul : u.count true - r ≤ (k' + 1) * ((u.count true - r) ⌈/⌉ (k' + 1)) :=
    (ceilDiv_le_iff_le_mul (Nat.succ_pos k')).1 le_rfl
  exact (sublist_replicate_append_wordBlocks_mul k' u r ((u.count true - r) ⌈/⌉ (k' + 1)) hr
    (by omega)).trans ((wordBlocks_sublist_wordBlocks (k' + 1) h).append_left _)

end TCWordFitAux

/-- **Fit into blocks.** A word with `a` letters `A` and `b` letters `B` is served by `n` blocks
`A B^k` (`k ≥ 1`) as soon as `a + ⌈b/k⌉ ≤ n`. This is the counting of `app:separate`: blocks
using their `A` slot serve the `A`s, and the blocks skipping it while a `B` is pending are paid by
the `B`s, at most `⌈b/k⌉` of them. -/
theorem sublist_wordBlocks {k n : ℕ} {u : List Bool} (hk : 1 ≤ k)
    (h : u.count false + u.count true ⌈/⌉ k ≤ n) : u <+ wordBlocks k n := by
  simpa using
    TCWordFitAux.sublist_replicate_append_wordBlocks hk u 0 n (Nat.zero_le k) (by simpa using h)

/-! ### The alternating word `(AB)^m` (Theorem 2) -/

/-- The alternating schedule `(AB)^m = A B A B ⋯ A B` (`2m` slots): box `A` (`false`) at the even
positions and box `B` (`true`) at the odd ones. This is the pattern of `Protocol.Alternating m`. -/
def alternatingWord (m : ℕ) : List Bool := (List.replicate m [false, true]).flatten

theorem alternatingWord_eq_wordBlocks (m : ℕ) : alternatingWord m = wordBlocks 1 m := rfl

@[simp] theorem alternatingWord_zero : alternatingWord 0 = [] := rfl

theorem alternatingWord_succ (m : ℕ) :
    alternatingWord (m + 1) = false :: true :: alternatingWord m := rfl

@[simp] theorem alternatingWord_length (m : ℕ) : (alternatingWord m).length = 2 * m := by
  rw [alternatingWord_eq_wordBlocks, wordBlocks_length]
  ring

@[simp] theorem alternatingWord_count_false (m : ℕ) : (alternatingWord m).count false = m :=
  wordBlocks_count_false 1 m

@[simp] theorem alternatingWord_count_true (m : ℕ) : (alternatingWord m).count true = m := by
  rw [alternatingWord_eq_wordBlocks, wordBlocks_count_true, Nat.mul_one]

/-- Letter `j` of `(AB)^m` is `B` exactly for odd `j`. -/
theorem alternatingWord_getElem (m j : ℕ) (hj : j < (alternatingWord m).length) :
    (alternatingWord m)[j] = decide (j % 2 = 1) := by
  induction m generalizing j with
  | zero => simp at hj
  | succ m ih =>
    rw [List.getElem_of_eq (alternatingWord_succ m)]
    rcases j with _ | _ | j
    · rfl
    · rfl
    · rw [List.getElem_cons_succ, List.getElem_cons_succ, ih j]
      have h2 : (j + 1 + 1) % 2 = j % 2 := by omega
      rw [h2]

theorem alternatingWord_get (m : ℕ) (j : Fin (alternatingWord m).length) :
    (alternatingWord m).get j = decide (j.val % 2 = 1) :=
  alternatingWord_getElem m j j.2

/-! ### The pattern `(A B^⌈MB/MA⌉)^{2MA}` (Theorem 6) -/

/-- The schedule `(A B^k)^{2MA}` with `k = ⌈MB/MA⌉` of `app:separate`: `2MA` blocks, each one slot
of box `A` followed by `k` slots of box `B`. -/
def pattern (MA MB : ℕ) : List Bool :=
  (List.replicate (2 * MA) (false :: List.replicate (MB ⌈/⌉ MA) true)).flatten

theorem pattern_eq_wordBlocks (MA MB : ℕ) :
    pattern MA MB = wordBlocks (MB ⌈/⌉ MA) (2 * MA) := rfl

theorem pattern_length (MA MB : ℕ) : (pattern MA MB).length = 2 * MA * (MB ⌈/⌉ MA + 1) :=
  wordBlocks_length _ _

/-- The `A` list of the pattern has `m₀ = 2MA` slots. -/
@[simp] theorem pattern_count_false (MA MB : ℕ) : (pattern MA MB).count false = 2 * MA :=
  wordBlocks_count_false _ _

/-- The `B` list of the pattern has exactly `m₀·k = 2MA·⌈MB/MA⌉` slots. -/
theorem pattern_count_true_eq (MA MB : ℕ) :
    (pattern MA MB).count true = 2 * MA * (MB ⌈/⌉ MA) :=
  wordBlocks_count_true _ _

/-- The `B` list of the pattern has `ℓ = m₀·k ≤ 4MB` slots (`app:separate`). -/
theorem pattern_count_true {MA MB : ℕ} (hle : MA ≤ MB) : (pattern MA MB).count true ≤ 4 * MB := by
  rw [pattern_count_true_eq]
  rcases Nat.eq_zero_or_pos MA with h0 | hpos
  · subst h0
    simp
  · have h1 : MA * (MB ⌈/⌉ MA) ≤ MB + MA - 1 := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact Nat.mul_div_le (MB + MA - 1) MA
    rw [Nat.mul_assoc]
    omega

theorem pattern_append_count_false (MA MB : ℕ) (pad : List Bool) :
    (pattern MA MB ++ pad).count false = 2 * MA + pad.count false := by
  rw [List.count_append, pattern_count_false]

theorem pattern_append_count_true_le {MA MB : ℕ} (hle : MA ≤ MB) (pad : List Bool) :
    (pattern MA MB ++ pad).count true ≤ 4 * MB + pad.count true := by
  rw [List.count_append]
  exact Nat.add_le_add_right (pattern_count_true hle) _

/-! ### Success of the fit -/

/-- **Alternating fit** (LC C14 step 1; `intro.tex`): a word of length at most `m` is served by
`(AB)^m`, because every pair `AB` of slots serves at least one pending letter. -/
theorem sublist_alternatingWord {m : ℕ} {u : List Bool} (h : u.length ≤ m) :
    u <+ alternatingWord m := by
  rw [alternatingWord_eq_wordBlocks]
  exact sublist_wordBlocks le_rfl (by rw [ceilDiv_one, List.count_false_add_count_true]; exact h)

/-- **Pattern fit** ([S1](1), `app:separate`): a word with at most `MA` letters `A` and at most
`MB` letters `B` is served by `pattern MA MB`, for `1 ≤ MA ≤ MB`. -/
theorem sublist_pattern {MA MB : ℕ} {u : List Bool} (hA : u.count false ≤ MA)
    (hB : u.count true ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB) : u <+ pattern MA MB := by
  have hMA : 0 < MA := h1
  -- `MB ≤ MA·⌈MB/MA⌉`, so `⌈MB/MA⌉ ≥ 1` and `⌈b/⌈MB/MA⌉⌉ ≤ MA` for `b ≤ MB`
  have hmul : MB ≤ MA * (MB ⌈/⌉ MA) := (ceilDiv_le_iff_le_mul hMA).1 le_rfl
  have hk : 1 ≤ MB ⌈/⌉ MA := by
    rcases Nat.eq_zero_or_pos (MB ⌈/⌉ MA) with h0 | h0
    · rw [h0, Nat.mul_zero] at hmul
      omega
    · exact h0
  have hc : u.count true ⌈/⌉ (MB ⌈/⌉ MA) ≤ MA := by
    rw [ceilDiv_le_iff_le_mul (by omega)]
    calc u.count true ≤ MB := hB
      _ ≤ MA * (MB ⌈/⌉ MA) := hmul
      _ = (MB ⌈/⌉ MA) * MA := Nat.mul_comm _ _
  rw [pattern_eq_wordBlocks]
  exact sublist_wordBlocks hk (by omega)

/-- The pattern fit survives any padding word appended to the schedule. -/
theorem sublist_pattern_append {MA MB : ℕ} {u : List Bool} (hA : u.count false ≤ MA)
    (hB : u.count true ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB) (pad : List Bool) :
    u <+ pattern MA MB ++ pad :=
  (sublist_pattern hA hB h1 hle).trans (List.sublist_append_left _ _)

/-! ### The greedy online assignment -/

/-- The online greedy assignment of the word `u` (the boxes asked for, in order) to the slots of
the schedule `σ`. Scanning the slots in order, a slot whose box is the pending letter serves it
(`some b`); any other slot is a dummy (`none`); once `u` is served, all remaining slots are
dummies. The result is `none` when `σ` runs out while a letter is pending. -/
def greedyFit : List Bool → List Bool → Option (List (Option Bool))
  | σ, [] => some (List.replicate σ.length none)
  | [], _ :: _ => none
  | c :: σ, b :: u =>
      if c = b then (greedyFit σ u).map (some b :: ·)
      else (greedyFit σ (b :: u)).map (none :: ·)

@[simp] theorem greedyFit_nil_right (σ : List Bool) :
    greedyFit σ [] = some (List.replicate σ.length none) := by
  cases σ <;> rfl

@[simp] theorem greedyFit_nil_cons (b : Bool) (u : List Bool) : greedyFit [] (b :: u) = none :=
  rfl

theorem greedyFit_cons_cons (c b : Bool) (σ u : List Bool) :
    greedyFit (c :: σ) (b :: u) =
      if c = b then (greedyFit σ u).map (some b :: ·)
      else (greedyFit σ (b :: u)).map (none :: ·) :=
  rfl

/-- A slot carrying the pending letter serves it. -/
@[simp] theorem greedyFit_cons_cons_self (b : Bool) (σ u : List Bool) :
    greedyFit (b :: σ) (b :: u) = (greedyFit σ u).map (some b :: ·) := by
  rw [greedyFit_cons_cons, if_pos rfl]

/-- A slot carrying another letter is a dummy, and the pending letter waits. -/
theorem greedyFit_cons_cons_of_ne {c b : Bool} (h : c ≠ b) (σ u : List Bool) :
    greedyFit (c :: σ) (b :: u) = (greedyFit σ (b :: u)).map (none :: ·) := by
  rw [greedyFit_cons_cons, if_neg h]

/-- The dummy step of the greedy fit, in sublist form: a pending letter `b` never uses a slot of
another box `a`. -/
theorem cons_sublist_cons_of_ne {α : Type*} {a b : α} (h : a ≠ b) {l l' : List α} :
    b :: l <+ a :: l' ↔ b :: l <+ l' := by
  refine ⟨fun hs => ?_, fun hs => hs.cons a⟩
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, -⟩
  · exact hs
  · exact absurd (List.cons.inj hr).1.symm h

/-- **Greedy is optimal.** The greedy online fit of `u` into `σ` succeeds exactly when `u` is a
sublist of `σ`. -/
theorem greedyFit_isSome_iff (σ u : List Bool) : (greedyFit σ u).isSome ↔ u <+ σ := by
  induction σ generalizing u with
  | nil => cases u <;> simp
  | cons c σ ih =>
    cases u with
    | nil => simp
    | cons b u =>
      by_cases h : c = b
      · subst h
        simp [ih]
      · rw [greedyFit_cons_cons_of_ne h, Option.isSome_map, ih, cons_sublist_cons_of_ne h]

namespace TCWordFitAux

/-- `greedyFit_length`, by induction on the schedule for all words. -/
theorem greedyFit_length_aux (σ : List Bool) :
    ∀ (u : List Bool) (s : List (Option Bool)), greedyFit σ u = some s →
      s.length = σ.length := by
  induction σ with
  | nil =>
    intro u s h
    cases u with
    | nil =>
      rw [greedyFit_nil_right, Option.some_inj] at h
      subst h
      simp
    | cons b u => simp at h
  | cons c σ ih =>
    intro u s h
    cases u with
    | nil =>
      rw [greedyFit_nil_right, Option.some_inj] at h
      subst h
      simp
    | cons a u =>
      by_cases hca : c = a
      · subst hca
        rw [greedyFit_cons_cons_self, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        simp [ih _ _ hs']
      · rw [greedyFit_cons_cons_of_ne hca, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        simp [ih _ _ hs']

/-- `greedyFit_filterMap`, by induction on the schedule for all words. -/
theorem greedyFit_filterMap_aux (σ : List Bool) :
    ∀ (u : List Bool) (s : List (Option Bool)), greedyFit σ u = some s →
      s.filterMap id = u := by
  induction σ with
  | nil =>
    intro u s h
    cases u with
    | nil =>
      rw [greedyFit_nil_right, Option.some_inj] at h
      subst h
      simp
    | cons b u => simp at h
  | cons c σ ih =>
    intro u s h
    cases u with
    | nil =>
      rw [greedyFit_nil_right, Option.some_inj] at h
      subst h
      simp
    | cons a u =>
      by_cases hca : c = a
      · subst hca
        rw [greedyFit_cons_cons_self, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        exact congrArg (List.cons c) (ih u s' hs')
      · rw [greedyFit_cons_cons_of_ne hca, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        exact ih (a :: u) s' hs'

/-- `greedyFit_slot`, by induction on the schedule for all words and slots. -/
theorem greedyFit_slot_aux (σ : List Bool) :
    ∀ (u : List Bool) (s : List (Option Bool)), greedyFit σ u = some s →
      ∀ (j : ℕ) (hj : j < s.length) (hj' : j < σ.length) (b : Bool), s[j] = some b →
        σ[j] = b := by
  induction σ with
  | nil =>
    intro u s h j hj hj' b hb
    simp at hj'
  | cons c σ ih =>
    intro u s h j hj hj' b hb
    cases u with
    | nil =>
      rw [greedyFit_nil_right, Option.some_inj] at h
      subst h
      simp at hb
    | cons a u =>
      by_cases hca : c = a
      · subst hca
        rw [greedyFit_cons_cons_self, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, Option.some.injEq] at hb ⊢
          exact hb
        | succ j =>
          simp only [List.getElem_cons_succ] at hb ⊢
          exact ih u s' hs' j _ _ b hb
      · rw [greedyFit_cons_cons_of_ne hca, Option.map_eq_some_iff] at h
        obtain ⟨s', hs', rfl⟩ := h
        cases j with
        | zero => simp at hb
        | succ j =>
          simp only [List.getElem_cons_succ] at hb ⊢
          exact ih (a :: u) s' hs' j _ _ b hb

end TCWordFitAux

/-- The assignment has one entry per slot. -/
theorem greedyFit_length {σ u : List Bool} {s : List (Option Bool)}
    (h : greedyFit σ u = some s) : s.length = σ.length :=
  TCWordFitAux.greedyFit_length_aux σ u s h

/-- The served letters, read in slot order, are exactly the word. -/
theorem greedyFit_filterMap {σ u : List Bool} {s : List (Option Bool)}
    (h : greedyFit σ u = some s) : s.filterMap id = u :=
  TCWordFitAux.greedyFit_filterMap_aux σ u s h

/-- A slot serves only a letter of its own box. -/
theorem greedyFit_slot {σ u : List Bool} {s : List (Option Bool)} (h : greedyFit σ u = some s)
    {j : ℕ} (hj : j < s.length) (hj' : j < σ.length) {b : Bool} (hb : s[j] = some b) :
    σ[j] = b :=
  TCWordFitAux.greedyFit_slot_aux σ u s h j hj hj' b hb

/-- Appending slots to a schedule never breaks a greedy fit. -/
theorem greedyFit_append_isSome {σ u : List Bool} (h : (greedyFit σ u).isSome)
    (pad : List Bool) : (greedyFit (σ ++ pad) u).isSome :=
  (greedyFit_isSome_iff _ _).2
    (((greedyFit_isSome_iff _ _).1 h).trans (List.sublist_append_left _ _))

/-- **Alternating fit**, greedy form: every word of length at most `m` is served by the greedy
online assignment into `(AB)^m`. -/
theorem greedyFit_alternatingWord_isSome {m : ℕ} {u : List Bool} (h : u.length ≤ m) :
    (greedyFit (alternatingWord m) u).isSome :=
  (greedyFit_isSome_iff _ _).2 (sublist_alternatingWord h)

/-- **Pattern fit**, greedy form ([S1](1)): every word with at most `MA` letters `A` and at most
`MB` letters `B` is served by the greedy online assignment into `(A B^⌈MB/MA⌉)^{2MA}`. -/
theorem greedyFit_isSome {MA MB : ℕ} {u : List Bool} (hA : u.count false ≤ MA)
    (hB : u.count true ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB) :
    (greedyFit (pattern MA MB) u).isSome :=
  (greedyFit_isSome_iff _ _).2 (sublist_pattern hA hB h1 hle)

/-! ### Letter counts as slot counts -/

/-- The number of letters `b` of a schedule is the number of its slots carrying `b`; this turns
the list counts above into the slot counts of a protocol whose pattern is `σ.get`. -/
theorem count_eq_card_filter_get (σ : List Bool) (b : Bool) :
    σ.count b = (Finset.univ.filter fun j : Fin σ.length => σ.get j = b).card :=
  (Fin.card_filter_univ_eq_vector_get_eq_count b ⟨σ, rfl⟩).symm

/-! ### Sanity checks -/

example : alternatingWord 2 = [false, true, false, true] := rfl

example : wordBlocks 2 2 = [false, true, true, false, true, true] := rfl

example : pattern 1 3 = wordBlocks 3 2 := by
  rw [pattern_eq_wordBlocks, Nat.ceilDiv_eq_add_pred_div]

example : greedyFit [false, true, false, true] [true, false] =
    some [none, some true, some false, none] := rfl

example : greedyFit [false, true] [true, true] = none := rfl

end Indefinite.TC
