import Indefinite.TCTreeOpsA
import ICO.AllChannelPadding

/-!
# Operations on adaptive query trees (`TCTreeOps`)

Tier C shared module, wave 1.  It imports `TCTreeOpsA`, its first half split off for size
(constructor equations, budgets, `graft`, `subst`, `mapOut`; imports `TCBase` and ICO
`C6ChoiceCompiler` for `ICO.C6ChoiceCompiler.prepend`), and ICO `AllChannelPadding` (memory
embeddings and their retractions).  Consumers (`TCFitTree`, `LCGadget`, `UBTree`) import
`TCTreeOps` only.

**Paper.**  The circuits are the paper's *ordinary circuits* (Section 1, `sections/intro.tex`,
`sec:results`): known operations, unrestricted memory and an adaptive choice of the next box,
formalised as ICO `BudgetQueryTree.Tree`s.  The paper uses the following tree constructions
without spelling them out.
* Appendix B.4 (`sec:completion`, `sections/force.tex`): "every ordinary query to `E` costs one
  call to the selected box, and the encoding and final decoding cannot increase diamond
  distance".  Each query becomes a one-call gadget (`subst`), the decoding is applied at every
  leaf (`mapOut`) and the encoding in front (ICO `prepend`).
* Section 1 (`sections/intro.tex`, paragraph before the notation): "for lower bounds we can turn
  `q` adaptive calls into `q` rounds of `A` then `B` by sending a dummy to the unused box", and
  Appendix F (`sections/unequal.tex`): "fit every adaptive schedule greedily, filling gaps with
  dummies".  A dummy call or a real call is a gadget spliced in front of the rest of the tree
  (`graft`), the data are parked in a larger memory (`mapMemory`), budgets are padded (`raise`).
* Theorem 5 (Section 4, `sections/ports.tex`) and the proof of Theorem 2: a three-batch circuit
  is an ordinary circuit with `2m + N` calls.  It is a fixed sequence of calls (`lineTree`), cast
  to the budget `2*m + N` (`castTree`).

**Plan.**  Tier C outline Part 5.1, row `TCTreeOps`, and resolution R18; the source
plans lower-bound outline C52 step 1 and §5.3 `LCTreeOps` (`raise`, `graft`, `subst`,
`mapOut`, `mapMemory`) and upper-bound outline §2.11 "Line trees" and §5.2 module 30
(`lineTree`, `boxCalls_lineTree`).  `swapTree` is copied from `Indefinite.LBTree` (l. 78) and
`swapTree_map` from `LBTreeMaps.swapTree_channel_map` (l. 107), since no Tier C module may
import an `LB*` module (master plan Part 1, fact 3).

## Conventions

* `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`: query register `H`,
  output `O`, input `B`, budget `q`.  The budget bounds the calls on every path, because
  `Tree.stop` exists at every budget (`TC.boxCalls_le_budget`).
* `T.channel F G` runs the tree with box `A = F` (`query false`) and box `B = G`
  (`query true`).  `Φ.comp Ψ` applies `Ψ` first.
* Every `…_map` lemma of this file is an equality of `Channel`s (QIT `Channel` has no
  extensionality lemma; `TC.channel_ext` provides one), which is stronger than an equality of
  maps; `rw` with it also works inside `.map`.
* `boxCalls b` of a `node` is a `Finset.sup` over its labels.  ICO `prepend Φ`, for
  `Φ : Channel B C`, is a node labelled by `B × C` (a Kraus decomposition of `Φ`), so it keeps
  `boxCalls` exactly only when `B` and `C` are nonempty: over an empty label set the sup is `0`.
  Hence the `boxCalls` bounds come as unconditional `≤` forms, and as equalities under
  `Nonempty` hypotheses.

## Contents

In `TCTreeOpsA` (the first five items):
* Channel equations of the constructors: `tree_stop_channel`, `tree_query_channel`,
  `tree_node_channel`, `tree_node_channel_congr`, `tree_prepend_channel`; `boxCalls_prepend_le`,
  `boxCalls_prepend`.  Helpers `TCTreeOpsAux.comp_assoc`, `TCTreeOpsAux.comp_adaptiveChannel`.
* Budgets: `liftOne` (one more unit; a copy of ICO `Tree.addOne`), `raise j : q ↦ q + j`,
  `castTree (h : q = q')`, `raiseTo (h : q ≤ q')`.  Channel and `boxCalls` are unchanged
  (`liftOne_map`, `raise_map`, `castTree_map`, `raiseTo_map` and the `boxCalls_…` forms).
* `graft g cont`: run `g : QTree H' X j B`, then feed its output into `cont : QTree H' O q X`;
  budget `q + j`.  `graft_map`: the channel is `cont ∘ g`.
* `subst gA gB T`: replace each call to box `A` (resp. `B`) of `T` by the one-call gadget `gA`
  (resp. `gB`) `: QTree H' H 1 H` on a new query register `H'`; same budget.  `subst_map`: the
  channel is that of `T` with the boxes `gA.channel F G` and `gB.channel F G`.
* `mapOut Dec T`: post-compose every leaf with `Dec`; `mapOut_map`.

In this file:
* `mapMemory ι T`: the same circuit on the larger memory `M'` (`ι : M ↪ M'`), every call wrapped
  as embed, call, retract (`memGadget`, equal to `subst` with these gadgets).  `mapMemory_map`:
  equal channels for all oracles `A ⊗ id`; `simulationError_mapMemory`, `plusError_mapMemory`.
  No element of `M` is needed (if `A × M` is empty, the gadget is the identity of the empty type).
* `lineTree pre steps post`: the fixed sequence `pre`, then for each step `(b, c)` a call to box
  `b` followed by `c`, then `post`; budget `steps.length`.  `lineTree_map` in terms of
  `lineChannel F G pre steps`, a left fold, so that `lineChannel_append` splits a concatenation
  of segments and `lineChannel_comp` moves a channel in front; `boxCalls_lineTree_le` (at most the
  number of steps with box `b`) and `boxCalls_lineTree` (equality, nonempty types).
* `swapTree`: exchange the two boxes; `swapTree_map`, `boxCalls_swapTree`, `swapTree_swapTree`.
* `boxCalls` of each combinator: `boxCalls_liftOne`, `boxCalls_raise`, `boxCalls_castTree`,
  `boxCalls_raiseTo`, `boxCalls_graft_le`, `boxCalls_subst_le`, `boxCalls_mapOut`,
  `boxCalls_memGadget_le`, `boxCalls_memGadget`, `boxCalls_mapMemory_le`, `boxCalls_mapMemory`,
  `boxCalls_lineTree_le`, `boxCalls_lineTree`, `boxCalls_swapTree`.
* Helpers (namespace `TCTreeOpsAux`): `memGadget_eq_stop` (the gadget when `A × M` is empty),
  `graft_prepend` (`graft` commutes with `prepend`, by `rfl`), `boxCalls_graft_memGadget` (with
  nonempty types a grafted gadget adds exactly one call), `count_cons_bool`.

## Use by later modules

* `TCFitTree`: a fitted tree can be built slot by slot from one-call gadgets `QTree H' H 1 H` (a
  real call; a dummy call that parks the data, calls on a fresh `|x₀⟩` and discards) with `graft`,
  so its budget is `σ.length` definitionally (`graft` adds the budgets, `(c :: σ).length` is
  `σ.length + 1`); `graft_map` and the gadget identities give the channel; `mapMemory` changes the
  memory `M ↪ M × Fin D`.
* `LCGadget`: `reduceTree T = prepend Enc (mapOut Dec (subst g g T))`, with `subst_map`,
  `mapOut_map` and `tree_prepend_channel`.
* `UBTree`: `lineTree` of the concatenated segments, `lineTree_map` with `lineChannel_append`
  and `lineChannel_comp`, `boxCalls_lineTree_le`, and `castTree` along `m + N + m = 2*m + N`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TC
noncomputable section

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-! ### Changing the memory -/

section Memory

variable {A M M' : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype M']
  [DecidableEq M']

open Classical in
/-- One call on the larger memory: embed `A × M` into `A × M'` (by `ι` on the memory), call box
`b`, retract.  If `A × M` is empty there is no retraction channel; the gadget is then the
identity of the empty type (such a call is never reached). -/
def memGadget (ι : M ↪ M') (b : Bool) : QTree (A × M') (A × M) 1 (A × M) :=
  if h : Nonempty (A × M) then
    ICO.C6ChoiceCompiler.prepend (ICO.AllChannelPadding.queryEmbedChannel ι)
      (.query b (.stop (ICO.MemoryEmbedding.queryRetraction ι h.some.1 h.some.2)))
  else .stop (Channel.idChannel (A × M))

theorem memGadget_eq (ι : M ↪ M') (b : Bool) (h : Nonempty (A × M)) :
    memGadget (A := A) ι b =
      ICO.C6ChoiceCompiler.prepend (ICO.AllChannelPadding.queryEmbedChannel ι)
        (.query b (.stop (ICO.MemoryEmbedding.queryRetraction ι h.some.1 h.some.2))) := by
  unfold memGadget
  exact dif_pos h

/-- If `A × M` is empty the gadget is the identity of the empty type. -/
theorem TCTreeOpsAux.memGadget_eq_stop (ι : M ↪ M') (b : Bool) (h : ¬ Nonempty (A × M)) :
    memGadget (A := A) ι b = .stop (Channel.idChannel (A × M)) := by
  unfold memGadget
  exact dif_neg h

/-- With oracles `A ⊗ id` the gadget acts as the box `b` on the smaller memory
(`AllChannelPadding.retracted_oracle_map`). -/
theorem memGadget_map (ι : M ↪ M') (b : Bool) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : I → CMatrix A) (V : J → CMatrix A)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (memGadget (A := A) ι b).channel (ICO.AllChannelDilation.oracleChannel (M := M') U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M') V hV) =
      if b then ICO.AllChannelDilation.oracleChannel (M := M) V hV
      else ICO.AllChannelDilation.oracleChannel (M := M) U hU := by
  by_cases h : Nonempty (A × M)
  · rw [memGadget_eq ι b h, tree_prepend_channel, tree_query_channel, tree_stop_channel]
    apply channel_ext
    cases b
    · exact ICO.AllChannelPadding.retracted_oracle_map ι h.some.1 h.some.2 U
    · exact ICO.AllChannelPadding.retracted_oracle_map ι h.some.1 h.some.2 V
  · haveI : IsEmpty (A × M) := not_nonempty_iff.mp h
    apply channel_ext
    refine LinearMap.ext fun X => ?_
    exact Matrix.ext fun i => isEmptyElim i

theorem boxCalls_memGadget_le (b' : Bool) (ι : M ↪ M') (b : Bool) :
    boxCalls b' (memGadget (A := A) ι b) ≤ if b = b' then 1 else 0 := by
  by_cases h : Nonempty (A × M)
  · rw [memGadget_eq ι b h]
    refine (boxCalls_prepend_le b' _ _).trans ?_
    rw [boxCalls_query, boxCalls_stop, Nat.add_zero]
  · rw [TCTreeOpsAux.memGadget_eq_stop ι b h, boxCalls_stop]
    exact Nat.zero_le _

theorem boxCalls_memGadget [Nonempty A] [Nonempty M] (b' : Bool) (ι : M ↪ M') (b : Bool) :
    boxCalls b' (memGadget (A := A) ι b) = if b = b' then 1 else 0 := by
  haveI : Nonempty M' := ⟨ι (Classical.arbitrary M)⟩
  rw [memGadget_eq ι b inferInstance, boxCalls_prepend, boxCalls_query, boxCalls_stop,
    Nat.add_zero]

/-- `graft` commutes with a known channel in front (definitionally). -/
theorem TCTreeOpsAux.graft_prepend {H' X : Type} [Fintype H'] [DecidableEq H'] [Fintype X]
    [DecidableEq X] {j : ℕ} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (Φ : Channel B C) (t : QTree H' X j C) {q : ℕ} (cont : QTree H' O q X) :
    graft (ICO.C6ChoiceCompiler.prepend Φ t) cont =
      ICO.C6ChoiceCompiler.prepend Φ (graft t cont) :=
  rfl

/-- With nonempty types, grafting the gadget of box `b'` in front of `cont` adds exactly one
call to box `b'`. -/
theorem TCTreeOpsAux.boxCalls_graft_memGadget [Nonempty A] [Nonempty M] (b b' : Bool)
    (ι : M ↪ M') {q : ℕ} (cont : QTree (A × M') O q (A × M)) :
    boxCalls b (graft (memGadget (A := A) ι b') cont) =
      (if b' = b then 1 else 0) + boxCalls b cont := by
  haveI : Nonempty M' := ⟨ι (Classical.arbitrary M)⟩
  rw [memGadget_eq ι b' inferInstance, TCTreeOpsAux.graft_prepend, boxCalls_prepend,
    graft_query, boxCalls_query, graft_stop, boxCalls_raise, boxCalls_prepend]

/-- The same circuit on the larger memory `M'`: every call is embedded, made and retracted. -/
def mapMemory (ι : M ↪ M') {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree (A × M) O q B) : QTree (A × M') O q B :=
  subst (memGadget ι false) (memGadget ι true) T

theorem mapMemory_map (ι : M ↪ M') {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree (A × M) O q B) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (U : I → CMatrix A) (V : J → CMatrix A) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (mapMemory ι T).channel (ICO.AllChannelDilation.oracleChannel (M := M') U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M') V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) := by
  rw [mapMemory, subst_map, memGadget_map, memGadget_map]
  all_goals rfl

theorem boxCalls_mapMemory_le (b : Bool) (ι : M ↪ M') {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree (A × M) O q B) : boxCalls b (mapMemory ι T) ≤ boxCalls b T := by
  calc boxCalls b (mapMemory ι T)
      ≤ boxCalls false T * boxCalls b (memGadget (A := A) ι false) +
          boxCalls true T * boxCalls b (memGadget (A := A) ι true) :=
        boxCalls_subst_le b _ _ T
    _ ≤ boxCalls false T * (if false = b then 1 else 0) +
          boxCalls true T * (if true = b then 1 else 0) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl (boxCalls_memGadget_le b ι false))
          (Nat.mul_le_mul le_rfl (boxCalls_memGadget_le b ι true))
    _ = boxCalls b T := by cases b <;> simp

theorem boxCalls_mapMemory [Nonempty A] [Nonempty M] (b : Bool) (ι : M ↪ M') {q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (A × M) O q B) :
    boxCalls b (mapMemory ι T) = boxCalls b T := by
  unfold mapMemory
  induction T with
  | stop after => rfl
  | query b' after ih =>
    rw [subst_query, boxCalls_query, ← ih]
    cases b'
    · exact TCTreeOpsAux.boxCalls_graft_memGadget b false ι _
    · exact TCTreeOpsAux.boxCalls_graft_memGadget b true ι _
  | node I next ih =>
    simp only [subst_node, boxCalls_node, ih]

end Memory

/-- Changing the memory does not change the simulation error. -/
theorem simulationError_mapMemory {d q : ℕ} [NeZero d] {M M' : Type} [Fintype M] [DecidableEq M]
    [Fintype M'] [DecidableEq M'] (ι : M ↪ M')
    (tree : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    simulationError (mapMemory ι tree) A B hA hB = simulationError tree A B hA hB := by
  unfold simulationError
  rw [mapMemory_map]

/-- Changing the memory does not change the plus error. -/
theorem plusError_mapMemory {d q : ℕ} [NeZero d] {M M' : Type} [Fintype M] [DecidableEq M]
    [Fintype M'] [DecidableEq M'] (ι : M ↪ M')
    (tree : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) :
    plusError (mapMemory ι tree) A hA = plusError tree A hA := by
  unfold plusError
  rw [mapMemory_map]

/-! ### Fixed sequences of calls -/

section Line

/-- A fixed sequence of calls: `pre`, then for each step `(b, c)` a call to box `b` followed by
the channel `c`, then `post`.  The budget is the number of steps. -/
def lineTree {B' : Type} [Fintype B'] [DecidableEq B'] (pre : Channel B' H)
    (steps : List (Bool × Channel H H)) (post : Channel H O) : QTree H O steps.length B' := by
  induction steps generalizing B' with
  | nil => exact .stop (post.comp pre)
  | cons s rest ih =>
    exact ICO.C6ChoiceCompiler.prepend pre
      (.query s.1 (ih s.2) : QTree H O (rest.length + 1) H)

@[simp] theorem lineTree_nil {B' : Type} [Fintype B'] [DecidableEq B'] (pre : Channel B' H)
    (post : Channel H O) : lineTree pre [] post = .stop (post.comp pre) :=
  rfl

@[simp] theorem lineTree_cons {B' : Type} [Fintype B'] [DecidableEq B'] (pre : Channel B' H)
    (b : Bool) (c : Channel H H) (rest : List (Bool × Channel H H)) (post : Channel H O) :
    lineTree pre ((b, c) :: rest) post =
      ICO.C6ChoiceCompiler.prepend pre
        (.query b (lineTree c rest post) : QTree H O (rest.length + 1) H) :=
  rfl

/-- The channel of the calls and steps of a line, accumulated from `pre`:
`c_n ∘ box_{b_n} ∘ ⋯ ∘ c_1 ∘ box_{b_1} ∘ pre`, where `box_false = F` and `box_true = G`. -/
def lineChannel {B' : Type} [Fintype B'] [DecidableEq B'] (F G : Channel H H)
    (pre : Channel B' H) (steps : List (Bool × Channel H H)) : Channel B' H :=
  steps.foldl (fun acc s => s.2.comp ((if s.1 then G else F).comp acc)) pre

@[simp] theorem lineChannel_nil {B' : Type} [Fintype B'] [DecidableEq B'] (F G : Channel H H)
    (pre : Channel B' H) : lineChannel F G pre [] = pre :=
  rfl

@[simp] theorem lineChannel_cons {B' : Type} [Fintype B'] [DecidableEq B'] (F G : Channel H H)
    (pre : Channel B' H) (b : Bool) (c : Channel H H) (rest : List (Bool × Channel H H)) :
    lineChannel F G pre ((b, c) :: rest) =
      lineChannel F G (c.comp ((if b then G else F).comp pre)) rest :=
  rfl

theorem lineChannel_append {B' : Type} [Fintype B'] [DecidableEq B'] (F G : Channel H H)
    (pre : Channel B' H) (l₁ l₂ : List (Bool × Channel H H)) :
    lineChannel F G pre (l₁ ++ l₂) = lineChannel F G (lineChannel F G pre l₁) l₂ := by
  simp only [lineChannel, List.foldl_append]

/-- A channel in front of the accumulator stays in front. -/
theorem lineChannel_comp {B'' B' : Type} [Fintype B''] [DecidableEq B''] [Fintype B']
    [DecidableEq B'] (F G : Channel H H) (pre : Channel B' H) (Y : Channel B'' B')
    (steps : List (Bool × Channel H H)) :
    lineChannel F G (pre.comp Y) steps = (lineChannel F G pre steps).comp Y := by
  induction steps generalizing pre with
  | nil => rfl
  | cons s rest ih => exact ih (s.2.comp ((if s.1 then G else F).comp pre))

/-- `(lineTree pre steps post).channel F G = post ∘ c_n ∘ box_{b_n} ∘ ⋯ ∘ c_1 ∘ box_{b_1} ∘ pre`. -/
theorem lineTree_map {B' : Type} [Fintype B'] [DecidableEq B'] (pre : Channel B' H)
    (steps : List (Bool × Channel H H)) (post : Channel H O) (F G : Channel H H) :
    (lineTree pre steps post).channel F G = post.comp (lineChannel F G pre steps) := by
  induction steps generalizing B' with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨b, c⟩ := s
    rw [lineTree_cons, tree_prepend_channel, tree_query_channel, ih, lineChannel_cons,
      lineChannel_comp]
    rfl

/-- The count of a boolean in a list with a given head. -/
theorem TCTreeOpsAux.count_cons_bool (b b' : Bool) (l : List Bool) :
    (b' :: l).count b = (if b' = b then 1 else 0) + l.count b := by
  rw [List.count_cons, Nat.add_comm]
  cases b <;> cases b' <;> rfl

/-- A line calls box `b` at most once per step with box `b` (exactly that often when the types
are nonempty, `boxCalls_lineTree`). -/
theorem boxCalls_lineTree_le (b : Bool) {B' : Type} [Fintype B'] [DecidableEq B']
    (pre : Channel B' H) (steps : List (Bool × Channel H H)) (post : Channel H O) :
    boxCalls b (lineTree pre steps post) ≤ (steps.map Prod.fst).count b := by
  induction steps generalizing B' with
  | nil => exact Nat.zero_le _
  | cons s rest ih =>
    obtain ⟨b', c⟩ := s
    rw [lineTree_cons]
    refine (boxCalls_prepend_le b pre _).trans ?_
    rw [boxCalls_query]
    refine (Nat.add_le_add_left (ih c) _).trans (le_of_eq ?_)
    exact (TCTreeOpsAux.count_cons_bool b b' (rest.map Prod.fst)).symm

theorem boxCalls_lineTree (b : Bool) {B' : Type} [Fintype B'] [DecidableEq B'] [Nonempty B']
    [Nonempty H] (pre : Channel B' H) (steps : List (Bool × Channel H H)) (post : Channel H O) :
    boxCalls b (lineTree pre steps post) = (steps.map Prod.fst).count b := by
  induction steps generalizing B' with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨b', c⟩ := s
    rw [lineTree_cons, boxCalls_prepend, boxCalls_query, ih c]
    exact (TCTreeOpsAux.count_cons_bool b b' (rest.map Prod.fst)).symm

end Line

/-! ### Exchanging the boxes -/

/-- Exchange the two boxes (copied from `Indefinite.LBTree.swapTree`). -/
def swapTree {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B) :
    QTree H O q B := by
  induction T with
  | stop after => exact .stop after
  | query b _ ih => exact .query (!b) ih
  | node I _ ih => exact .node I ih

@[simp] theorem swapTree_stop {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    swapTree (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B) = .stop after :=
  rfl

@[simp] theorem swapTree_query {q : ℕ} (b : Bool) (after : QTree H O q H) :
    swapTree (ICO.BudgetQueryTree.Tree.query b after) = .query (!b) (swapTree after) :=
  rfl

@[simp] theorem swapTree_node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    swapTree (ICO.BudgetQueryTree.Tree.node I next) = .node I (fun l => swapTree (next l)) :=
  rfl

/-- The box swap (`LBTreeMaps.swapTree_channel_map`, at the level of channels). -/
@[simp] theorem swapTree_map {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B)
    (F G : Channel H H) : (swapTree T).channel F G = T.channel G F := by
  induction T with
  | stop after => rfl
  | query b after ih =>
    rw [swapTree_query, tree_query_channel, tree_query_channel, ih]
    cases b <;> rfl
  | node I next ih =>
    rw [swapTree_node]
    exact tree_node_channel_congr I ih

@[simp] theorem boxCalls_swapTree (b : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : boxCalls b (swapTree T) = boxCalls (!b) T := by
  induction T with
  | stop after => rfl
  | query b' after ih =>
    rw [swapTree_query, boxCalls_query, boxCalls_query, ih]
    cases b <;> cases b' <;> rfl
  | node I next ih =>
    simp only [swapTree_node, boxCalls_node, ih]

@[simp] theorem swapTree_swapTree {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : swapTree (swapTree T) = T := by
  induction T with
  | stop after => rfl
  | query b after ih =>
    rw [swapTree_query, swapTree_query, ih, Bool.not_not]
  | node I next ih =>
    simp only [swapTree_node, ih]


end
end Indefinite.TC
