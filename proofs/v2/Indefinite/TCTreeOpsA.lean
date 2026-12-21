import Indefinite.TCBase
import ICO.C6ChoiceCompiler

/-!
# Operations on adaptive query trees, part A (`TCTreeOpsA`)

First half of the Tier C shared module `TCTreeOps` (wave 1), split off for size.  Consumers
import `TCTreeOps`, whose docstring describes the whole module (paper passages, plan sections,
conventions, use by `TCFitTree`, `LCGadget`, `UBTree`).  This part imports `TCBase` and ICO
`C6ChoiceCompiler` (for `ICO.C6ChoiceCompiler.prepend`, a known channel in front of a tree).

**Paper.**  Appendix B.4 (`sec:completion`, `sections/force.tex`): "every ordinary query to `E`
costs one call to the selected box, and the encoding and final decoding cannot increase diamond
distance": each query becomes a one-call gadget (`subst`) and the decoding is applied at every
leaf (`mapOut`).  Section 1 (`sections/intro.tex`: "sending a dummy to the unused box") and
Appendix F (`sections/unequal.tex`: "filling gaps with dummies"): a gadget is spliced in front of
the rest of a tree (`graft`), and budgets are padded (`raise`).

**Plan.**  Tier C outline Part 5.1, row `TCTreeOps`, and resolution R18;
lower-bound outline C52 step 1 and §5.3 `LCTreeOps` (`raise`, `graft`, `subst`, `mapOut`).

## Conventions

* `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`: query register `H`,
  output `O`, input `B`, budget `q` (a bound on the calls of every path).
* `T.channel F G` runs the tree with box `A = F` (`query false`) and box `B = G`
  (`query true`); `Φ.comp Ψ` applies `Ψ` first.
* Every `…_map` lemma is an equality of `Channel`s (via `TC.channel_ext`).
* `boxCalls b` of a `node` is a `Finset.sup` over its labels; ICO `prepend Φ` (`Φ : Channel B C`)
  is a node labelled by `B × C`, so it keeps `boxCalls` exactly only when `B` and `C` are
  nonempty (`boxCalls_prepend_le`, `boxCalls_prepend`).

## Contents

* Helpers `TCTreeOpsAux.comp_assoc` and `TCTreeOpsAux.comp_adaptiveChannel` (post-composition
  commutes with an adaptive channel).
* Channel equations of the constructors: `tree_stop_channel`, `tree_query_channel`,
  `tree_node_channel`, `tree_node_channel_congr`, `tree_prepend_channel`.
* Budgets: `liftOne`, `raise`, `castTree`, `raiseTo`, with their `_map` and `boxCalls_` lemmas.
* `graft g cont` (budget `q + j`), `graft_map`, `boxCalls_graft_le`.
* `subst gA gB T` (one-call gadgets `QTree H' H 1 H`), `subst_map`, `boxCalls_subst_le`.
* `mapOut Dec T`, `mapOut_map`, `boxCalls_mapOut`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TC
noncomputable section

/-! ### Helpers on channels -/

namespace TCTreeOpsAux

/-- Composition of channels is associative, definitionally. -/
theorem comp_assoc {a b c e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype e] [DecidableEq e]
    (Φ : Channel c e) (Ψ : Channel b c) (Ξ : Channel a b) :
    (Φ.comp Ψ).comp Ξ = Φ.comp (Ψ.comp Ξ) :=
  rfl

/-- Post-composing every branch of an adaptive channel with `Ψ` post-composes the adaptive
channel with `Ψ`. -/
theorem comp_adaptiveChannel {a b c e L : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype e] [DecidableEq e] [Fintype L]
    [DecidableEq L] (Ψ : Channel c e) (I : ICO.InstrumentCompression.Instrument a b L)
    (f : L → Channel b c) :
    ICO.InstrumentCompression.adaptiveChannel I (fun l => Ψ.comp (f l)) =
      Ψ.comp (ICO.InstrumentCompression.adaptiveChannel I f) := by
  apply channel_ext
  refine LinearMap.ext fun X => ?_
  change ICO.InstrumentCompression.adaptiveMap I (fun l => Ψ.comp (f l)) X =
    Ψ.map (ICO.InstrumentCompression.adaptiveMap I f X)
  rw [ICO.InstrumentCompression.adaptiveMap_apply, ICO.InstrumentCompression.adaptiveMap_apply,
    map_sum]
  rfl

end TCTreeOpsAux

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-! ### The channel of a tree, constructor by constructor -/

@[simp] theorem tree_stop_channel {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) (F G : Channel H H) :
    (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B).channel F G = after :=
  rfl

@[simp] theorem tree_query_channel {q : ℕ} (b : Bool) (after : QTree H O q H)
    (F G : Channel H H) :
    (ICO.BudgetQueryTree.Tree.query b after).channel F G =
      (after.channel F G).comp (if b then G else F) :=
  rfl

theorem tree_node_channel {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C)
    (F G : Channel H H) :
    (ICO.BudgetQueryTree.Tree.node I next).channel F G =
      ICO.InstrumentCompression.adaptiveChannel I (fun l => (next l).channel F G) :=
  rfl

/-- The channel of a node only depends on the channels of its subtrees (which may have other
query registers, budgets and boxes). -/
theorem tree_node_channel_congr {H' : Type} [Fintype H'] [DecidableEq H'] {q q' : ℕ}
    {B C L : Type} [Fintype B] [Fintype C] [Fintype L] [DecidableEq B] [DecidableEq C]
    [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
    {next : L → QTree H O q C} {next' : L → QTree H' O q' C} {F G : Channel H H}
    {F' G' : Channel H' H'} (h : ∀ l, (next l).channel F G = (next' l).channel F' G') :
    (ICO.BudgetQueryTree.Tree.node I next).channel F G =
      (ICO.BudgetQueryTree.Tree.node I next').channel F' G' :=
  congrArg (ICO.InstrumentCompression.adaptiveChannel I) (funext h)

/-- ICO `prepend` (a known channel in front of a tree), at the level of channels. -/
theorem tree_prepend_channel {B C : Type} [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] (Φ : Channel B C) {q : ℕ} (T : QTree H O q C) (F G : Channel H H) :
    (ICO.C6ChoiceCompiler.prepend Φ T).channel F G = (T.channel F G).comp Φ :=
  channel_ext (ICO.C6ChoiceCompiler.prepend_map Φ T F G)

/-- `prepend Φ` is a node labelled by `B × C`; it never adds calls. -/
theorem boxCalls_prepend_le (b : Bool) {B C : Type} [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] (Φ : Channel B C) {q : ℕ} (T : QTree H O q C) :
    boxCalls b (ICO.C6ChoiceCompiler.prepend Φ T) ≤ boxCalls b T := by
  show Finset.univ.sup (fun _ : B × C => boxCalls b T) ≤ boxCalls b T
  exact Finset.sup_le fun _ _ => le_rfl

/-- With nonempty types, `prepend Φ` keeps the calls exactly. -/
theorem boxCalls_prepend (b : Bool) {B C : Type} [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] [Nonempty B] [Nonempty C] (Φ : Channel B C) {q : ℕ} (T : QTree H O q C) :
    boxCalls b (ICO.C6ChoiceCompiler.prepend Φ T) = boxCalls b T := by
  show Finset.univ.sup (fun _ : B × C => boxCalls b T) = boxCalls b T
  exact Finset.sup_const Finset.univ_nonempty _

/-! ### Budgets -/

/-- The same tree, with the budget raised by one (a copy of ICO `Tree.addOne`). -/
def liftOne {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B) :
    QTree H O (q + 1) B := by
  induction T with
  | stop after => exact .stop after
  | query b _ ih => exact .query b ih
  | node I _ ih => exact .node I ih

@[simp] theorem liftOne_stop {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    liftOne (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B) = .stop after :=
  rfl

@[simp] theorem liftOne_query {q : ℕ} (b : Bool) (after : QTree H O q H) :
    liftOne (ICO.BudgetQueryTree.Tree.query b after) = .query b (liftOne after) :=
  rfl

@[simp] theorem liftOne_node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    liftOne (ICO.BudgetQueryTree.Tree.node I next) = .node I (fun l => liftOne (next l)) :=
  rfl

@[simp] theorem liftOne_map {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B)
    (F G : Channel H H) : (liftOne T).channel F G = T.channel F G := by
  induction T with
  | stop after => rfl
  | query b after ih =>
    rw [liftOne_query, tree_query_channel, tree_query_channel, ih]
  | node I next ih =>
    rw [liftOne_node]
    exact tree_node_channel_congr I ih

@[simp] theorem boxCalls_liftOne (b : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : boxCalls b (liftOne T) = boxCalls b T := by
  induction T with
  | stop after => rfl
  | query b' after ih =>
    simp only [liftOne_query, boxCalls_query, ih]
  | node I next ih =>
    simp only [liftOne_node, boxCalls_node, ih]

/-- The same tree, with the budget raised by `j` (iterate `liftOne`). -/
def raise {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (j : ℕ) (T : QTree H O q B) :
    QTree H O (q + j) B := by
  induction j with
  | zero => exact T
  | succ j R => exact liftOne R

@[simp] theorem raise_zero {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : raise 0 T = T :=
  rfl

theorem raise_succ (j : ℕ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : raise (j + 1) T = liftOne (raise j T) :=
  rfl

@[simp] theorem raise_map (j : ℕ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B)
    (F G : Channel H H) : (raise j T).channel F G = T.channel F G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [raise_succ, liftOne_map, ih]

@[simp] theorem boxCalls_raise (b : Bool) (j : ℕ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : boxCalls b (raise j T) = boxCalls b T := by
  induction j with
  | zero => rfl
  | succ j ih => rw [raise_succ, boxCalls_liftOne, ih]

/-- Transport a tree along an equality of budgets. -/
def castTree {q q' : ℕ} (h : q = q') {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : QTree H O q' B :=
  h ▸ T

@[simp] theorem castTree_rfl {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : castTree rfl T = T :=
  rfl

@[simp] theorem castTree_map {q q' : ℕ} (h : q = q') {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) (F G : Channel H H) : (castTree h T).channel F G = T.channel F G := by
  subst h
  rfl

@[simp] theorem boxCalls_castTree (b : Bool) {q q' : ℕ} (h : q = q') {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree H O q B) : boxCalls b (castTree h T) = boxCalls b T := by
  subst h
  rfl

/-- Raise the budget to any larger value. -/
def raiseTo {q q' : ℕ} (h : q ≤ q') {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : QTree H O q' B :=
  castTree (by omega) (raise (q' - q) T)

@[simp] theorem raiseTo_map {q q' : ℕ} (h : q ≤ q') {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) (F G : Channel H H) : (raiseTo h T).channel F G = T.channel F G := by
  rw [raiseTo, castTree_map, raise_map]

@[simp] theorem boxCalls_raiseTo (b : Bool) {q q' : ℕ} (h : q ≤ q') {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree H O q B) : boxCalls b (raiseTo h T) = boxCalls b T := by
  rw [raiseTo, boxCalls_castTree, boxCalls_raise]

/-! ### Grafting: run a tree, then continue with another one -/

section Graft

variable {H' X : Type} [Fintype H'] [DecidableEq H'] [Fintype X] [DecidableEq X]

/-- Run `g` (input `B`, output `X`), then feed its output into `cont` (input `X`); both use the
query register `H'`.  The budgets add: `q + j`. -/
def graft {j : ℕ} {B : Type} [Fintype B] [DecidableEq B] (g : QTree H' X j B) {q : ℕ}
    (cont : QTree H' O q X) : QTree H' O (q + j) B := by
  induction g with
  | stop after => exact raise _ (ICO.C6ChoiceCompiler.prepend after cont)
  | query b _ ih => exact .query b ih
  | node I _ ih => exact .node I ih

@[simp] theorem graft_stop {j : ℕ} {B : Type} [Fintype B] [DecidableEq B] (after : Channel B X)
    {q : ℕ} (cont : QTree H' O q X) :
    graft (ICO.BudgetQueryTree.Tree.stop after : QTree H' X j B) cont =
      raise j (ICO.C6ChoiceCompiler.prepend after cont) :=
  rfl

@[simp] theorem graft_query {j : ℕ} (b : Bool) (after : QTree H' X j H') {q : ℕ}
    (cont : QTree H' O q X) :
    graft (ICO.BudgetQueryTree.Tree.query b after) cont = .query b (graft after cont) :=
  rfl

@[simp] theorem graft_node {j : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H' X j C) {q : ℕ}
    (cont : QTree H' O q X) :
    graft (ICO.BudgetQueryTree.Tree.node I next) cont = .node I (fun l => graft (next l) cont) :=
  rfl

/-- The channel of a graft is the composite: first `g`, then `cont`. -/
theorem graft_map {j : ℕ} {B : Type} [Fintype B] [DecidableEq B] (g : QTree H' X j B) {q : ℕ}
    (cont : QTree H' O q X) (F G : Channel H' H') :
    (graft g cont).channel F G = (cont.channel F G).comp (g.channel F G) := by
  induction g with
  | stop after =>
    rw [graft_stop, raise_map, tree_prepend_channel, tree_stop_channel]
  | query b after ih =>
    rw [graft_query, tree_query_channel, ih, tree_query_channel, TCTreeOpsAux.comp_assoc]
  | node I next ih =>
    rw [graft_node, tree_node_channel, tree_node_channel,
      ← TCTreeOpsAux.comp_adaptiveChannel]
    exact congrArg (ICO.InstrumentCompression.adaptiveChannel I) (funext ih)

/-- On every path of a graft, the calls of a path of `g` are followed by those of a path of
`cont`. -/
theorem boxCalls_graft_le (b : Bool) {j : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (g : QTree H' X j B) {q : ℕ} (cont : QTree H' O q X) :
    boxCalls b (graft g cont) ≤ boxCalls b g + boxCalls b cont := by
  induction g with
  | stop after =>
    rw [graft_stop, boxCalls_raise, boxCalls_stop, Nat.zero_add]
    exact boxCalls_prepend_le b after cont
  | query b' after ih =>
    rw [graft_query, boxCalls_query, boxCalls_query, Nat.add_assoc]
    exact Nat.add_le_add_left ih _
  | node I next ih =>
    simp only [graft_node, boxCalls_node]
    refine Finset.sup_le fun l _ => (ih l).trans ?_
    exact Nat.add_le_add_right
      (Finset.le_sup (f := fun l => boxCalls b (next l)) (Finset.mem_univ l)) _

end Graft

/-! ### Substituting a gadget for every call -/

section Subst

variable {H' : Type} [Fintype H'] [DecidableEq H']

/-- Replace each call to box `A` (`query false`) of `T` by the gadget `gA`, and each call to box
`B` (`query true`) by `gB`.  A gadget is a tree of budget `1` on the new query register `H'`
from `H` to `H`, so the budget of `T` is kept. -/
def subst (gA gB : QTree H' H 1 H) {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O k B) : QTree H' O k B := by
  induction T with
  | stop after => exact .stop after
  | query b _ ih => exact graft (if b then gB else gA) ih
  | node I _ ih => exact .node I ih

@[simp] theorem subst_stop (gA gB : QTree H' H 1 H) {k : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (after : Channel B O) :
    subst gA gB (ICO.BudgetQueryTree.Tree.stop after : QTree H O k B) = .stop after :=
  rfl

@[simp] theorem subst_query (gA gB : QTree H' H 1 H) {k : ℕ} (b : Bool) (after : QTree H O k H) :
    subst gA gB (ICO.BudgetQueryTree.Tree.query b after) =
      graft (if b then gB else gA) (subst gA gB after) :=
  rfl

@[simp] theorem subst_node (gA gB : QTree H' H 1 H) {k : ℕ} {B C L : Type} [Fintype B]
    [Fintype C] [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O k C) :
    subst gA gB (ICO.BudgetQueryTree.Tree.node I next) =
      .node I (fun l => subst gA gB (next l)) :=
  rfl

/-- The substituted tree is the original tree run with the gadgets as boxes. -/
theorem subst_map (gA gB : QTree H' H 1 H) {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O k B) (F G : Channel H' H') :
    (subst gA gB T).channel F G = T.channel (gA.channel F G) (gB.channel F G) := by
  induction T with
  | stop after => rfl
  | query b after ih =>
    rw [subst_query, graft_map, ih, tree_query_channel]
    cases b <;> rfl
  | node I next ih =>
    rw [subst_node]
    exact tree_node_channel_congr I ih

/-- Each call to box `A` of a path of `T` costs at most `boxCalls b gA` calls to box `b`, and
each call to box `B` at most `boxCalls b gB`. -/
theorem boxCalls_subst_le (b : Bool) (gA gB : QTree H' H 1 H) {k : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree H O k B) :
    boxCalls b (subst gA gB T) ≤
      boxCalls false T * boxCalls b gA + boxCalls true T * boxCalls b gB := by
  induction T with
  | stop after => exact Nat.zero_le _
  | query b' after ih =>
    rw [subst_query, boxCalls_query, boxCalls_query]
    refine (boxCalls_graft_le b _ _).trans ?_
    have hX : boxCalls b (if b' = true then gB else gA) ≤
        (if b' = false then 1 else 0) * boxCalls b gA +
          (if b' = true then 1 else 0) * boxCalls b gB := by
      cases b' <;> simp
    refine (Nat.add_le_add hX ih).trans (le_of_eq ?_)
    ring
  | node I next ih =>
    simp only [subst_node, boxCalls_node]
    refine Finset.sup_le fun l _ => (ih l).trans ?_
    exact Nat.add_le_add
      (Nat.mul_le_mul (Finset.le_sup (f := fun l => boxCalls false (next l))
        (Finset.mem_univ l)) le_rfl)
      (Nat.mul_le_mul (Finset.le_sup (f := fun l => boxCalls true (next l))
        (Finset.mem_univ l)) le_rfl)

end Subst

/-! ### Post-composing the output -/

section MapOut

variable {O' : Type} [Fintype O'] [DecidableEq O']

/-- Post-compose every leaf of `T` with the channel `Dec`. -/
def mapOut (Dec : Channel O O') {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) : QTree H O' q B := by
  induction T with
  | stop after => exact .stop (Dec.comp after)
  | query b _ ih => exact .query b ih
  | node I _ ih => exact .node I ih

@[simp] theorem mapOut_stop (Dec : Channel O O') {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    mapOut Dec (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B) = .stop (Dec.comp after) :=
  rfl

@[simp] theorem mapOut_query (Dec : Channel O O') {q : ℕ} (b : Bool) (after : QTree H O q H) :
    mapOut Dec (ICO.BudgetQueryTree.Tree.query b after) = .query b (mapOut Dec after) :=
  rfl

@[simp] theorem mapOut_node (Dec : Channel O O') {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    mapOut Dec (ICO.BudgetQueryTree.Tree.node I next) =
      .node I (fun l => mapOut Dec (next l)) :=
  rfl

theorem mapOut_map (Dec : Channel O O') {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree H O q B) (F G : Channel H H) :
    (mapOut Dec T).channel F G = Dec.comp (T.channel F G) := by
  induction T with
  | stop after => rfl
  | query b after ih =>
    rw [mapOut_query, tree_query_channel, ih, tree_query_channel, TCTreeOpsAux.comp_assoc]
  | node I next ih =>
    rw [mapOut_node, tree_node_channel, tree_node_channel,
      ← TCTreeOpsAux.comp_adaptiveChannel]
    exact congrArg (ICO.InstrumentCompression.adaptiveChannel I) (funext ih)

@[simp] theorem boxCalls_mapOut (b : Bool) (Dec : Channel O O') {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree H O q B) : boxCalls b (mapOut Dec T) = boxCalls b T := by
  induction T with
  | stop after => rfl
  | query b' after ih =>
    simp only [mapOut_query, boxCalls_query, ih]
  | node I next ih =>
    simp only [mapOut_node, boxCalls_node, ih]

end MapOut

end
end Indefinite.TC
