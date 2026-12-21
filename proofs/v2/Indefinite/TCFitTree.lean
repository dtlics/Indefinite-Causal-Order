import Indefinite.TCTreeOps
import Indefinite.TCWordFit

/-!
# Fitting adaptive trees to a fixed schedule (`TCFitTree`)

Tier C shared module, wave 2.  It imports `TCTreeOps` (tree combinators `graft`, `raise`,
`castTree`, `memGadget`; through it ICO `C6ChoiceCompiler.prepend` and the padding channels of
ICO `AllChannelPadding`, `MemoryEmbedding`, `OraclePadding`) and `TCWordFit` (the schedules
`alternatingWord m = (AB)^m` and `pattern MA MB = (A B^⌈MB/MA⌉)^{2MA}` with their sublist fits).
Its consumer is `TCFitTreeMap` (equality of channels), then `TCCompileTag` and `TCCompile`.

**Paper.**  Section 1 (`sections/intro.tex`, paragraph before the notation): "for lower bounds
we can turn `q` adaptive calls into `q` rounds of `A` then `B` by sending a dummy to the unused
box, or two dummies after halting".  Appendix F (`app:separate`, `sections/unequal.tex`, second
paragraph): use `m = 2M_A` blocks `A B^k` and "fit every adaptive schedule greedily, filling
gaps with dummies".  A dummy call parks the data, calls the box on a fresh `|x₀⟩`, discards the
box output and unparks; for a trace-preserving box it is the identity on the parked state (ICO
`AllChannelPadding.discarded_oracle_identity`).

**Plan.**  Tier C outline Part 5.1, row `TCFitTree` (`dummyCall`, `fitTree σ T`,
`FollowsWord`, `fitTree_follows`, budget `σ.length`), and resolution R4 (one tree fit for both
schedules); source plans lower-bound outline C14 steps 1 and 5 and §5.3 `LCFit`, and
lower-bound appendix outline §2.E [S1](2),(4) and §5.2 `LAppPatternTree`.

## Conventions

* `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`: query register `H`,
  output `O`, budget `q`, input `B`.  `query false` calls box `A`, `query true` box `B`.
* A *word* is a `List Bool` (`false` = `A`, `true` = `B`), as in `TCWordFit`; a *schedule* `σ`
  lists the boxes of the slots of a protocol.  `u <+ σ` is `List.Sublist`.
* The fitted tree runs on the register `X × FitMem X M O`; its boxes are the oracles
  `ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU` (`U ⊗ id`), and those of the
  original tree on `X × M` are `oracleChannel (M := M) U hU`.

## Deviations from the plans (all needed for true statements)

* **Memory.**  `FitMem X M O = M × X ⊕ O` instead of `M × Fin D`.  The summand `M × X` holds
  the memory and the parked data during a dummy call (the plan's `M × Fin D`); the summand `O`
  holds the output of a branch that halts before the end of `σ` while it makes its remaining
  dummy calls ("two dummies after halting").  An `O`-state does not fit into `M × Fin D` in
  general; ICO `PadLabelledCircuit` uses the memory `M ⊕ O` for the same reason.
* **Base points.**  The data register is a general type `X` (consumers take `X = Fin D`), and
  `fitTree` needs `[Nonempty X] [Nonempty M] [Nonempty O]` (the fresh input `x₀` and the base
  points of the retractions).  This is necessary: a one-call gadget `QTree (X × M') (X × M) 1
  (X × M)` ends with a trace-preserving channel into `X × M`, so `X × M` must be nonempty; and a
  branch of a tree on a nonempty register that makes a call cannot end in an empty `O`.  A
  consumer whose memory may be empty first moves to `Option M` with `mapMemory` (`TCTreeOps`),
  which keeps the channel and does not raise the budget.
* **Gadget shape.**  `dummyCall c : QTree (X × FitMem X M O) (X × M) 1 (X × M)` is a one-call
  gadget (input and output the original register), like the real call `memGadget FitMem.ofMem b`
  of `TCTreeOps`.  The fitted tree is assembled from gadgets with `graft`, so its budget is
  `σ.length` definitionally.
* **Fit hypothesis.**  `FitsWord σ T`: every *path word* of `T` (the boxes called along a path
  from the root; the path may stop anywhere, so path words are prefix-closed) is a sublist of
  `σ`.  Prefix closure makes the hypothesis bite also on branchless subtrees (a `node` with an
  empty label type: impossible on a nonempty register, but allowed by the syntax), on which a
  hypothesis about complete branches says nothing.
* **Unconditional following.**  When `σ` runs out at a pending query, the fitted branch stops
  with `exhaustedChannel`; so `fitTree_follows` holds for every `σ`, and under `FitsWord σ T`
  this stop is never reached (`FitsWord.not_nil_query`).
* **Split with `TCFitTreeMap`.**  The gadget identity `dummyGadget_map` (a dummy call is the
  identity) is stated here; the channel equality `fitTree_channel` is `TCFitTreeMap`'s.

## Contents

* `FollowsWord σ T` (inductive): every branch of `T` calls exactly the boxes of `σ`, in order.
  Inversion: `followsWord_stop_iff`, `followsWord_query_iff`, `followsWord_node_iff`.
  Stability: `followsWord_prepend`, `followsWord_liftOne`, `followsWord_raise`,
  `followsWord_castTree`, `followsWord_graft` (the words concatenate), `followsWord_memGadget`.
  Counting: `FollowsWord.boxCalls_le`.
* `PathWord T u` (inductive) and `FitsWord σ T := ∀ u, PathWord T u → u <+ σ`.
  `PathWord.length_le` (at most the budget) and `PathWord.count_le_boxCalls`.  The greedy steps
  `FitsWord.node`, `FitsWord.query_self`, `FitsWord.query_of_ne`, `FitsWord.not_nil_query`,
  `FitsWord.mono`.  The two schedules: `fitsWord_alternatingWord` (`q ≤ m`) and
  `fitsWord_pattern` (`boxCalls ≤ (MA, MB)`, `1 ≤ MA ≤ MB`, any padding word).
* Gadgets on any memory `N`, for `e : C ↪ N`: `parkChannel e : Channel C (X × N)`,
  `unparkChannel e : Channel (X × N) C`, `dummyGadget e c : QTree (X × N) C 1 C`;
  `dummyGadget_map` (identity channel, for all complete Kraus families), `followsWord_dummyGadget`.
* `FitMem X M O` with the embeddings `FitMem.ofMem`, `FitMem.ofPark`, `FitMem.ofOut`;
  `dummyCall` with `dummyCall_map`; `dummyChain σ` (the dummies after halting);
  `exhaustedChannel`; `fitQuery b rest σ` (the greedy fit at a query); and
  `fitTree σ T : QTree (X × FitMem X M O) O σ.length B`, with their equations.
* `followsWord_dummyChain`, `followsWord_fitQuery`, **`fitTree_follows`**, `boxCalls_fitTree_le`.

## Use by later modules

* `TCFitTreeMap`: `fitTree_channel (hT : FitsWord σ T)`:
  `(fitTree σ T).channel (oracleChannel (M := FitMem X M O) U hU) (oracleChannel … V hV) =
  T.channel (oracleChannel (M := M) U hU) (oracleChannel (M := M) V hV)`.  Induction on `T`
  generalizing `σ`: `fitTree_stop` with `tree_prepend_channel` and "the dummy chain is the
  identity" (`dummyChain_cons`, `graft_map`, `dummyGadget_map`); `fitTree_node` with
  `tree_node_channel_congr` and `FitsWord.node`; at `query b after`, induction on `σ`:
  `fitQuery_nil` is excluded by `FitsWord.not_nil_query`; `fitQuery_cons_self` with `graft_map`,
  `memGadget_map` and `FitsWord.query_self`; `fitQuery_cons_of_ne` with `graft_map`,
  `dummyCall_map` and `FitsWord.query_of_ne`.
* `TCCompileTag`, `TCCompile`: `fitTree_follows` (every branch makes exactly the calls of `σ`, so
  ICO's sequential compiler adds no padding and the tag of slot `j` is `σ j`), and the
  hypothesis of `fitTree_channel` from `fitsWord_alternatingWord` (`schedule_exists`,
  `σ = alternatingWord m`) or `fitsWord_pattern` (`exists_protocol`, `σ = pattern MA MB ++ pad`).
-/

open scoped ComplexOrder MatrixOrder Kronecker List
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TC
noncomputable section

/-! ### Trees that follow a word -/

section Follows

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- `FollowsWord σ T`: every branch of `T` calls exactly the boxes of the word `σ`, in order
(`false` = box `A`, `true` = box `B`), and stops only when `σ` is used up.  Branches through a
`node` are all its labels (also those whose Kraus operator vanishes). -/
inductive FollowsWord : List Bool → {q : ℕ} → {B : Type} → [Fintype B] → [DecidableEq B] →
    QTree H O q B → Prop where
  | stop {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (after : Channel B O) :
      FollowsWord [] (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B)
  | query {q : ℕ} (b : Bool) {σ : List Bool} {after : QTree H O q H} :
      FollowsWord σ after → FollowsWord (b :: σ) (ICO.BudgetQueryTree.Tree.query b after)
  | node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L] [DecidableEq B]
      [DecidableEq C] [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
      {σ : List Bool} {next : L → QTree H O q C} :
      (∀ l, FollowsWord σ (next l)) → FollowsWord σ (ICO.BudgetQueryTree.Tree.node I next)

theorem followsWord_stop_iff {σ : List Bool} {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    FollowsWord σ (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B) ↔ σ = [] := by
  refine ⟨fun h => ?_, fun h => by subst h; exact .stop after⟩
  cases h
  rfl

theorem followsWord_query_iff {σ : List Bool} {q : ℕ} (b : Bool) (after : QTree H O q H) :
    FollowsWord σ (ICO.BudgetQueryTree.Tree.query b after) ↔
      ∃ σ', σ = b :: σ' ∧ FollowsWord σ' after := by
  refine ⟨fun h => ?_, fun ⟨σ', hσ, h⟩ => by subst hσ; exact .query b h⟩
  cases h with
  | query _ h => exact ⟨_, rfl, h⟩

theorem followsWord_node_iff {σ : List Bool} {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    FollowsWord σ (ICO.BudgetQueryTree.Tree.node I next) ↔ ∀ l, FollowsWord σ (next l) := by
  refine ⟨fun h => ?_, fun h => .node I h⟩
  cases h with
  | node _ h => exact h

/-- A known channel in front (ICO `prepend`, a node) keeps the word. -/
theorem followsWord_prepend {σ : List Bool} {q : ℕ} {B C : Type} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (Φ : Channel B C) {T : QTree H O q C} (h : FollowsWord σ T) :
    FollowsWord σ (ICO.C6ChoiceCompiler.prepend Φ T) :=
  .node _ fun _ => h

theorem followsWord_liftOne {σ : List Bool} {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree H O q B} (h : FollowsWord σ T) : FollowsWord σ (liftOne T) := by
  induction h with
  | stop after => exact .stop after
  | query b _ ih => exact .query b ih
  | node I _ ih => exact .node I ih

theorem followsWord_raise {σ : List Bool} (j : ℕ) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] {T : QTree H O q B} (h : FollowsWord σ T) : FollowsWord σ (raise j T) := by
  induction j with
  | zero => exact h
  | succ j ih => exact followsWord_liftOne ih

@[simp] theorem followsWord_castTree {σ : List Bool} {q q' : ℕ} (hq : q = q') {B : Type}
    [Fintype B] [DecidableEq B] {T : QTree H O q B} :
    FollowsWord σ (castTree hq T) ↔ FollowsWord σ T := by
  subst hq
  rfl

/-- **Grafting concatenates the words**: if every branch of `g` follows `u` and every branch of
`cont` follows `v`, every branch of `graft g cont` follows `u ++ v`. -/
theorem followsWord_graft {X' : Type} [Fintype X'] [DecidableEq X'] {u v : List Bool} {j : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] {g : QTree H X' j B} {q : ℕ} {cont : QTree H O q X'}
    (hg : FollowsWord u g) (hc : FollowsWord v cont) : FollowsWord (u ++ v) (graft g cont) := by
  induction hg with
  | stop after => exact followsWord_raise _ (followsWord_prepend after hc)
  | query b _ ih => exact .query b ih
  | node I _ ih => exact .node I ih

/-- The real call of `TCTreeOps` (embed, call box `b`, retract) follows the word `[b]`. -/
theorem followsWord_memGadget {A M M' : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] [Nonempty A] [Nonempty M] (ι : M ↪ M')
    (b : Bool) : FollowsWord [b] (memGadget (A := A) ι b) := by
  rw [memGadget_eq ι b inferInstance]
  exact followsWord_prepend _ (.query b (.stop _))

/-- A tree following `σ` calls box `b` at most `σ.count b` times on each path. -/
theorem FollowsWord.boxCalls_le {σ : List Bool} {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree H O q B} (h : FollowsWord σ T) (b : Bool) : boxCalls b T ≤ σ.count b := by
  induction h with
  | stop _ => simp
  | query b' _ ih =>
    rw [boxCalls_query]
    by_cases hb : b' = b
    · subst hb
      rw [if_pos rfl, List.count_cons_self]
      omega
    · rw [if_neg hb, List.count_cons_of_ne hb]
      omega
  | node I _ ih =>
    rw [boxCalls_node]
    exact Finset.sup_le fun l _ => ih l

end Follows

/-! ### Path words and the fit hypothesis -/

section Paths

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- `PathWord T u`: `u` is the word of boxes called along some path of `T` from the root; the
path may stop anywhere (so `PathWord T []` always holds and path words are prefix-closed), and at
a `node` it may take any label. -/
inductive PathWord : {q : ℕ} → {B : Type} → [Fintype B] → [DecidableEq B] → QTree H O q B →
    List Bool → Prop where
  | nil {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B) : PathWord T []
  | query {q : ℕ} (b : Bool) {after : QTree H O q H} {u : List Bool} :
      PathWord after u → PathWord (ICO.BudgetQueryTree.Tree.query b after) (b :: u)
  | node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L] [DecidableEq B]
      [DecidableEq C] [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
      {next : L → QTree H O q C} (l : L) {u : List Bool} :
      PathWord (next l) u → PathWord (ICO.BudgetQueryTree.Tree.node I next) u

/-- `FitsWord σ T`: every path word of `T` is a sublist of the schedule `σ`, i.e. the greedy
online fit of every branch into `σ` succeeds (`greedyFit_isSome_iff`). -/
def FitsWord (σ : List Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : Prop :=
  ∀ u, PathWord T u → u <+ σ

/-- A path makes at most `q` calls in a tree of budget `q`. -/
theorem PathWord.length_le {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] {T : QTree H O q B}
    {u : List Bool} (h : PathWord T u) : u.length ≤ q := by
  induction h with
  | nil _ => exact Nat.zero_le _
  | query _ _ ih => exact Nat.succ_le_succ ih
  | node _ _ _ ih => exact ih

/-- A path calls box `b` at most `boxCalls b T` times. -/
theorem PathWord.count_le_boxCalls {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree H O q B} {u : List Bool} (h : PathWord T u) (b : Bool) :
    u.count b ≤ boxCalls b T := by
  induction h with
  | nil _ => simp
  | query b' _ ih =>
    rw [boxCalls_query]
    by_cases hb : b' = b
    · subst hb
      rw [if_pos rfl, List.count_cons_self]
      omega
    · rw [if_neg hb, List.count_cons_of_ne hb]
      omega
  | node I l _ ih =>
    rw [boxCalls_node]
    exact Finset.le_sup_of_le (Finset.mem_univ l) ih

theorem FitsWord.mono {σ σ' : List Bool} {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree H O q B} (h : FitsWord σ T) (hσ : σ <+ σ') : FitsWord σ' T :=
  fun u hu => (h u hu).trans hσ

/-- At a node, every subtree fits. -/
theorem FitsWord.node {σ : List Bool} {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    {I : ICO.InstrumentCompression.Instrument B C L} {next : L → QTree H O q C}
    (h : FitsWord σ (ICO.BudgetQueryTree.Tree.node I next)) (l : L) : FitsWord σ (next l) :=
  fun u hu => h u (.node I l hu)

/-- Greedy step "serve": the slot `b` serves the pending query `b`. -/
theorem FitsWord.query_self {σ : List Bool} {q : ℕ} {b : Bool} {after : QTree H O q H}
    (h : FitsWord (b :: σ) (ICO.BudgetQueryTree.Tree.query b after)) : FitsWord σ after :=
  fun _ hu => List.cons_sublist_cons.mp (h _ (.query b hu))

/-- Greedy step "dummy": a slot `c ≠ b` is skipped while the query `b` is pending. -/
theorem FitsWord.query_of_ne {σ : List Bool} {q : ℕ} {b c : Bool} {after : QTree H O q H}
    (hcb : c ≠ b) (h : FitsWord (c :: σ) (ICO.BudgetQueryTree.Tree.query b after)) :
    FitsWord σ (ICO.BudgetQueryTree.Tree.query b after) := by
  intro u hu
  cases hu with
  | nil => exact List.nil_sublist σ
  | query _ hu' => exact (cons_sublist_cons_of_ne hcb).mp (h _ (.query _ hu'))

/-- A pending query never meets an empty schedule. -/
theorem FitsWord.not_nil_query {q : ℕ} {b : Bool} {after : QTree H O q H} :
    ¬ FitsWord [] (ICO.BudgetQueryTree.Tree.query b after) := fun h =>
  List.cons_ne_nil b [] (List.sublist_nil.mp (h _ (.query b (.nil after))))

/-- **Theorem 2's schedule** (`intro.tex`, LC C14): a tree of budget `q ≤ m` fits `(AB)^m`. -/
theorem fitsWord_alternatingWord {m q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) (hq : q ≤ m) : FitsWord (alternatingWord m) T :=
  fun _ hu => sublist_alternatingWord (hu.length_le.trans hq)

/-- **Theorem 6's schedule** (`app:separate`, [S1](1)): a tree with at most `MA` calls to `A` and
at most `MB` calls to `B` on each path fits `(A B^⌈MB/MA⌉)^{2MA}`, followed by any padding. -/
theorem fitsWord_pattern {MA MB q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA)
    (hle : MA ≤ MB) (pad : List Bool) : FitsWord (pattern MA MB ++ pad) T :=
  fun _ hu => sublist_pattern_append ((hu.count_le_boxCalls false).trans hA)
    ((hu.count_le_boxCalls true).trans hB) h1 hle pad

end Paths

/-! ### Dummy calls -/

section Gadget

variable {X N C : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N] [Fintype C]
  [DecidableEq C]

/-- Park the state of `C` in the memory `N` (along `e`) and put the oracle register `X` in the
fixed state `|x₀⟩`: `ρ ↦ |x₀⟩⟨x₀| ⊗ e ρ e†` (ICO `pad`, then `queryEmbedChannel`). -/
def parkChannel [Nonempty X] (e : C ↪ N) : Channel C (X × N) :=
  (ICO.AllChannelPadding.queryEmbedChannel (A := X) e).comp
    (ICO.ClassicalDilation.isometryChannel (ICO.OraclePadding.pad (C := C) (Classical.arbitrary X))
      (ICO.OraclePadding.pad_isometry (Classical.arbitrary X)))

/-- Unpark: retract the memory onto the image of `e` (ICO `queryRetraction`, which resets the
complement to a base point), then discard the oracle register (ICO `discardChannel`). -/
def unparkChannel [Nonempty X] [Nonempty C] (e : C ↪ N) : Channel (X × N) C :=
  (ICO.OraclePadding.discardChannel (A := X) (C := C)).comp
    (ICO.MemoryEmbedding.queryRetraction e (Classical.arbitrary X) (Classical.arbitrary C))

/-- A **dummy call** to box `c`: park the state of `C` in the memory, call box `c` on the fresh
oracle register `|x₀⟩`, discard the box output and unpark.  A one-call gadget from `C` to `C`. -/
def dummyGadget [Nonempty X] [Nonempty C] (e : C ↪ N) (c : Bool) : QTree (X × N) C 1 C :=
  ICO.C6ChoiceCompiler.prepend (parkChannel (X := X) e)
    (.query c (.stop (unparkChannel (X := X) e)))

/-- **A dummy call is the identity**, for every complete Kraus family at either box
(`retracted_oracle` and `discarded_oracle_identity`). -/
theorem dummyGadget_map [Nonempty X] [Nonempty C] (e : C ↪ N) (c : Bool) {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (U : I → CMatrix X)
    (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (dummyGadget (X := X) e c).channel (ICO.AllChannelDilation.oracleChannel (M := N) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := N) V hV) =
      Channel.idChannel C := by
  apply channel_ext
  apply LinearMap.ext
  intro ρ
  have hid : (Channel.idChannel C).map ρ = ρ := by
    simp [Channel.idChannel, MatrixMap.ofKraus]
  rw [hid, dummyGadget, tree_prepend_channel, tree_query_channel, tree_stop_channel]
  cases c
  · rw [if_neg Bool.false_ne_true]
    simp only [Channel.comp, LinearMap.comp_apply, parkChannel, unparkChannel,
      ICO.AllChannelPadding.queryEmbedChannel, ICO.ClassicalDilation.isometryChannel_apply,
      ICO.AllChannelDilation.oracleChannel]
    rw [ICO.AllChannelPadding.retracted_oracle,
      ICO.AllChannelPadding.discarded_oracle_identity U hU]
  · rw [if_pos rfl]
    simp only [Channel.comp, LinearMap.comp_apply, parkChannel, unparkChannel,
      ICO.AllChannelPadding.queryEmbedChannel, ICO.ClassicalDilation.isometryChannel_apply,
      ICO.AllChannelDilation.oracleChannel]
    rw [ICO.AllChannelPadding.retracted_oracle,
      ICO.AllChannelPadding.discarded_oracle_identity V hV]

theorem followsWord_dummyGadget [Nonempty X] [Nonempty C] (e : C ↪ N) (c : Bool) :
    FollowsWord [c] (dummyGadget (X := X) e c) :=
  followsWord_prepend _ (.query c (.stop _))

end Gadget

/-! ### The memory of a fitted tree -/

/-- The memory of a fitted tree: the original memory next to a parking register for the data
(`M × X`), or the parked output of a branch that has halted (`O`). -/
abbrev FitMem (X M O : Type) : Type := M × X ⊕ O

section Fit

variable {X M O : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype O]
  [DecidableEq O]

/-- The memory of the original tree, the parking register holding the base point. -/
def FitMem.ofMem [Nonempty X] : M ↪ FitMem X M O :=
  ⟨fun m => Sum.inl (m, Classical.arbitrary X), fun m m' h => by simpa using h⟩

/-- The data and the memory, parked during a dummy call. -/
def FitMem.ofPark : X × M ↪ FitMem X M O :=
  ⟨fun p => Sum.inl (p.2, p.1), fun p p' h => by
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1⟩

/-- The output of a halted branch, parked during its remaining dummy calls. -/
def FitMem.ofOut : O ↪ FitMem X M O :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-! ### The fitted tree -/

/-- A dummy call to box `c` in the middle of a branch (the plan's `dummyCall`): the data and the
memory are parked in `FitMem X M O`. -/
def dummyCall [Nonempty X] [Nonempty M] (c : Bool) :
    QTree (X × FitMem X M O) (X × M) 1 (X × M) :=
  dummyGadget FitMem.ofPark c

theorem dummyCall_map [Nonempty X] [Nonempty M] (c : Bool) {I J : Type} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (dummyCall (O := O) c).channel (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
      Channel.idChannel (X × M) :=
  dummyGadget_map _ c U V hU hV

/-- The dummy calls after halting: one dummy call per remaining letter of the schedule, the
output being parked in `FitMem X M O`. -/
def dummyChain [Nonempty X] [Nonempty O] :
    (σ : List Bool) → QTree (X × FitMem X M O) O σ.length O
  | [] => .stop (Channel.idChannel O)
  | c :: σ => graft (dummyGadget FitMem.ofOut c) (dummyChain σ)

@[simp] theorem dummyChain_nil [Nonempty X] [Nonempty O] :
    dummyChain (X := X) (M := M) (O := O) [] = .stop (Channel.idChannel O) :=
  rfl

@[simp] theorem dummyChain_cons [Nonempty X] [Nonempty O] (c : Bool) (σ : List Bool) :
    dummyChain (X := X) (M := M) (O := O) (c :: σ) =
      graft (dummyGadget FitMem.ofOut c) (dummyChain σ) :=
  rfl

/-- The channel with which a fitted branch stops when the schedule runs out before a pending
query.  It is never reached under `FitsWord` (`FitsWord.not_nil_query`); any channel would do. -/
def exhaustedChannel [Nonempty X] [Nonempty O] : Channel (X × M) O :=
  (unparkChannel (X := X) (FitMem.ofOut (X := X) (M := M) (O := O))).comp
    (parkChannel (X := X) (FitMem.ofPark (X := X) (M := M) (O := O)))

/-- The greedy fit at a pending query `b`: the next slot `c` serves it if `c = b` (a real call,
then `rest` fits the rest of the tree into the rest of the schedule); otherwise it is a dummy
call of box `c` and the query stays pending.  `rest σ'` is the fitted rest of the tree. -/
def fitQuery [Nonempty X] [Nonempty M] [Nonempty O] (b : Bool)
    (rest : (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)) :
    (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)
  | [] => .stop exhaustedChannel
  | c :: σ =>
    if c = b then graft (memGadget (A := X) FitMem.ofMem b) (rest σ)
    else graft (dummyCall c) (fitQuery b rest σ)

/-- **The fitted tree** (`app:separate`: "fit every adaptive schedule greedily, filling gaps
with dummies"): every branch of `fitTree σ T` makes exactly the calls of `σ`, in order
(`fitTree_follows`); its budget is `σ.length`; under `FitsWord σ T` it has the channel of `T`
(`fitTree_channel`, module `TCFitTreeMap`). -/
def fitTree [Nonempty X] [Nonempty M] [Nonempty O] (σ : List Bool) {q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) :
    QTree (X × FitMem X M O) O σ.length B := by
  induction T generalizing σ with
  | stop after => exact ICO.C6ChoiceCompiler.prepend after (dummyChain σ)
  | query b _ ih => exact fitQuery b ih σ
  | node I _ ih => exact .node I fun l => ih l σ

section Equations

variable [Nonempty X] [Nonempty M] [Nonempty O]

@[simp] theorem fitQuery_nil (b : Bool)
    (rest : (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)) :
    fitQuery b rest [] = .stop exhaustedChannel :=
  rfl

@[simp] theorem fitQuery_cons_self (b : Bool)
    (rest : (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)) (σ : List Bool) :
    fitQuery b rest (b :: σ) = graft (memGadget (A := X) FitMem.ofMem b) (rest σ) :=
  if_pos rfl

theorem fitQuery_cons_of_ne {b c : Bool} (hcb : c ≠ b)
    (rest : (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)) (σ : List Bool) :
    fitQuery b rest (c :: σ) = graft (dummyCall c) (fitQuery b rest σ) :=
  if_neg hcb

@[simp] theorem fitTree_stop (σ : List Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    fitTree σ (ICO.BudgetQueryTree.Tree.stop after : QTree (X × M) O q B) =
      ICO.C6ChoiceCompiler.prepend after (dummyChain σ) :=
  rfl

@[simp] theorem fitTree_query (σ : List Bool) {q : ℕ} (b : Bool)
    (after : QTree (X × M) O q (X × M)) :
    fitTree σ (ICO.BudgetQueryTree.Tree.query b after) =
      fitQuery b (fun σ' => fitTree σ' after) σ :=
  rfl

@[simp] theorem fitTree_node (σ : List Bool) {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree (X × M) O q C) :
    fitTree σ (ICO.BudgetQueryTree.Tree.node I next) =
      .node I fun l => fitTree σ (next l) :=
  rfl

end Equations

/-! ### Every branch of the fitted tree follows the schedule -/

theorem followsWord_dummyChain [Nonempty X] [Nonempty O] (σ : List Bool) :
    FollowsWord σ (dummyChain (X := X) (M := M) (O := O) σ) := by
  induction σ with
  | nil => exact .stop _
  | cons c σ ih =>
    rw [dummyChain_cons]
    exact followsWord_graft (followsWord_dummyGadget _ c) ih

theorem followsWord_fitQuery [Nonempty X] [Nonempty M] [Nonempty O] (b : Bool)
    {rest : (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)}
    (hrest : ∀ σ, FollowsWord σ (rest σ)) (σ : List Bool) :
    FollowsWord σ (fitQuery b rest σ) := by
  induction σ with
  | nil => exact .stop _
  | cons c σ ih =>
    by_cases hcb : c = b
    · subst hcb
      rw [fitQuery_cons_self]
      exact followsWord_graft (followsWord_memGadget _ c) (hrest σ)
    · rw [fitQuery_cons_of_ne hcb]
      exact followsWord_graft (followsWord_dummyGadget _ c) ih

/-- **Every branch of the fitted tree makes exactly the calls of `σ`**, in order, for every
schedule `σ` and every tree `T` (LC `fit_follows`, LApp `fitTree_follows`). -/
theorem fitTree_follows [Nonempty X] [Nonempty M] [Nonempty O] (σ : List Bool) {q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) :
    FollowsWord σ (fitTree σ T) := by
  induction T generalizing σ with
  | stop after => exact followsWord_prepend after (followsWord_dummyChain σ)
  | query b _ ih => exact followsWord_fitQuery b ih σ
  | node I _ ih => exact .node I fun l => ih l σ

/-- The fitted tree calls box `b` at most `σ.count b` times on each path. -/
theorem boxCalls_fitTree_le [Nonempty X] [Nonempty M] [Nonempty O] (b : Bool) (σ : List Bool)
    {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) :
    boxCalls b (fitTree σ T) ≤ σ.count b :=
  (fitTree_follows σ T).boxCalls_le b

end Fit

/-! ### Sanity checks -/

example {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {q : ℕ}
    (T : QTree (Fin 3 × M) (Fin 2 × Fin 3) q (Fin 2 × Fin 3)) (m : ℕ) (hq : q ≤ m) :
    FitsWord (alternatingWord m) T ∧
      FollowsWord (alternatingWord m) (fitTree (alternatingWord m) T) :=
  ⟨fitsWord_alternatingWord T hq, fitTree_follows _ T⟩

example {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {q : ℕ}
    (T : QTree (Fin 3 × M) (Fin 2 × Fin 3) q (Fin 2 × Fin 3)) (MA MB : ℕ)
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB) :
    FitsWord (pattern MA MB ++ [true]) T :=
  fitsWord_pattern T hA hB h1 hle [true]

end
end Indefinite.TC
