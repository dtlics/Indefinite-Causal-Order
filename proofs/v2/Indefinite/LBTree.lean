import Indefinite.HiddenMeasurement

/-!
# Ordinary lower bounds (blueprint), part 1: operations on query trees

First file of the blueprint for `Indefinite.OrdinaryLowerBound` (Theorem 3, ordinary part, and
the two lower bounds of Appendix I).  Every blueprint declaration lives in `Indefinite.OLB`.

**Positions.**  In a tree of budget `q`, a call `Tree.query b after` with
`after : Tree H O k H` sits at *position* `k`, the budget left after the call.  Every position of
a tree of budget `q` is `< q`, and positions strictly decrease along a path, so the calls on one
path sit at distinct positions.  A *pattern* is a finset `s : Finset ℕ` of positions: "pad to
`q` calls and condition on the positions at which a measurement takes place" (Section 5.2).
Unused positions are harmless: the expansions of `Indefinite.LBExpand` sum over all subsets of
`[0, q)`.

* `liftTree t` : the same circuit with the budget raised by one;
* `pruneTree keep t` : delete the call at position `k` with label `b` whenever
  `keep k b = false` (a deleted call acts as the identity channel); `keepFirst s` keeps every
  call to the second box and the calls to the first box at the positions of `s`;
* `relabelTree lab t` : the call at position `k` with label `b` gets the label `lab k b`;
  `swapTree` exchanges the two boxes, `firstOnly` sends every call to the first box, and
  `coinTree c` calls the second box exactly at the positions of `c`.

What the operations do to the circuit is in `Indefinite.LBTreeMaps`.

The equation lemmas are proved (`rfl`); the other lemmas are routine inductions on the tree
(`induction t with | stop .. | query .. | node ..`, using `Tree.query_map` and, for `node`,
`ICO.InstrumentCompression.adaptiveMap`; `firstCalls` of a `node` is a `Finset.sup`).
Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so the namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-! ### The operations -/

/-- The same circuit, with the budget raised by one. -/
def liftTree {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    QTree H O (q + 1) B := by
  induction t with
  | stop after => exact .stop after
  | query b _ ih => exact .query b ih
  | node I _ ih => exact .node I ih

/-- Delete the call at position `k` with label `b` whenever `keep k b = false`; a deleted call
acts as the identity (`liftTree` keeps the budget). -/
def pruneTree (keep : ℕ → Bool → Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (t : QTree H O q B) : QTree H O q B := by
  induction t with
  | stop after => exact .stop after
  | @query k b _ ih => exact if keep k b then .query b ih else liftTree ih
  | node I _ ih => exact .node I ih

/-- Keep every call to the second box (`b = true`) and the calls to the first box at the
positions of `s`. -/
def keepFirst (s : Finset ℕ) (k : ℕ) (b : Bool) : Bool := b || decide (k ∈ s)

/-- Give the call at position `k` with label `b` the label `lab k b`. -/
def relabelTree (lab : ℕ → Bool → Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (t : QTree H O q B) : QTree H O q B := by
  induction t with
  | stop after => exact .stop after
  | @query k b _ ih => exact .query (lab k b) ih
  | node I _ ih => exact .node I ih

/-- Exchange the two boxes. -/
def swapTree {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    QTree H O q B :=
  relabelTree (fun _ b => !b) t

/-- Send every call to the first box. -/
def firstOnly {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    QTree H O q B :=
  relabelTree (fun _ _ => false) t

/-- Call the second box exactly at the positions of `c` (the coin outcomes "second device"),
and the first box at all other positions. -/
def coinTree (c : Finset ℕ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    QTree H O q B :=
  relabelTree (fun k _ => decide (k ∈ c)) t

/-! ### Equation lemmas -/

section Equations

variable {B C L : Type} [Fintype B] [Fintype C] [Fintype L] [DecidableEq B] [DecidableEq C]
  [DecidableEq L]

@[simp] theorem liftTree_stop {q : ℕ} (after : Channel B O) :
    liftTree (.stop after : QTree H O q B) = .stop after := rfl

@[simp] theorem liftTree_query {k : ℕ} (b : Bool) (after : QTree H O k H) :
    liftTree (.query b after) = .query b (liftTree after) := rfl

@[simp] theorem liftTree_node {q : ℕ} (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → QTree H O q C) :
    liftTree (.node I next) = .node I (fun l => liftTree (next l)) := rfl

@[simp] theorem pruneTree_stop (keep : ℕ → Bool → Bool) {q : ℕ} (after : Channel B O) :
    pruneTree keep (.stop after : QTree H O q B) = .stop after := rfl

@[simp] theorem pruneTree_query (keep : ℕ → Bool → Bool) {k : ℕ} (b : Bool)
    (after : QTree H O k H) :
    pruneTree keep (.query b after) =
      if keep k b then .query b (pruneTree keep after)
      else liftTree (pruneTree keep after) := rfl

@[simp] theorem pruneTree_node (keep : ℕ → Bool → Bool) {q : ℕ}
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    pruneTree keep (.node I next) = .node I (fun l => pruneTree keep (next l)) := rfl

@[simp] theorem relabelTree_stop (lab : ℕ → Bool → Bool) {q : ℕ} (after : Channel B O) :
    relabelTree lab (.stop after : QTree H O q B) = .stop after := rfl

@[simp] theorem relabelTree_query (lab : ℕ → Bool → Bool) {k : ℕ} (b : Bool)
    (after : QTree H O k H) :
    relabelTree lab (.query b after) = .query (lab k b) (relabelTree lab after) := rfl

@[simp] theorem relabelTree_node (lab : ℕ → Bool → Bool) {q : ℕ}
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    relabelTree lab (.node I next) = .node I (fun l => relabelTree lab (next l)) := rfl

@[simp] theorem firstCalls_stop {q : ℕ} (after : Channel B O) :
    firstCalls (.stop after : QTree H O q B) = 0 := rfl

@[simp] theorem firstCalls_query {k : ℕ} (b : Bool) (after : QTree H O k H) :
    firstCalls (.query b after) = (if b then 0 else 1) + firstCalls after := rfl

@[simp] theorem firstCalls_node {q : ℕ} (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → QTree H O q C) :
    firstCalls (.node I next) = Finset.univ.sup (fun l => firstCalls (next l)) := rfl

end Equations

/-! ### Structural lemmas -/

/-- A channel is determined by its map (the other fields are propositions). -/
private theorem channel_eq_of_map_eq {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {F F' : Channel a b} (h : F.map = F'.map) : F = F' := by
  obtain ⟨m, cp, tp, mp⟩ := F
  obtain ⟨m', cp', tp', mp'⟩ := F'
  change m = m' at h
  subst h
  rfl

/-- The map of a `node` is the sum over the outcomes of the continuations after the branch
maps (definitional). -/
private theorem node_channel_map {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C)
    (F G : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.node I next : QTree H O q B).channel F G).map =
      ∑ l, ((next l).channel F G).map.comp (ICO.InstrumentCompression.branchMap I l) := rfl

/-- Congruence for `node` in the continuations. -/
private theorem node_congr {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) {f g : L → QTree H O q C}
    (h : ∀ l, f l = g l) :
    (ICO.BudgetQueryTree.Tree.node I f : QTree H O q B) = .node I g := by
  rw [funext h]

/-- The output channel of a tree only depends on the maps of the two boxes. -/
theorem channel_map_congr {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B)
    {F F' G G' : Channel H H} (hF : F.map = F'.map) (hG : G.map = G'.map) :
    (t.channel F G).map = (t.channel F' G').map := by
  rw [channel_eq_of_map_eq hF, channel_eq_of_map_eq hG]

/-- Raising the budget does not change the circuit. -/
theorem liftTree_channel_map {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B)
    (F G : Channel H H) : ((liftTree t).channel F G).map = (t.channel F G).map := by
  induction t with
  | stop after => rfl
  | query b after ih =>
    rw [liftTree_query, ICO.BudgetQueryTree.Tree.query_map,
      ICO.BudgetQueryTree.Tree.query_map, ih]
  | node I next ih =>
    rw [liftTree_node, node_channel_map, node_channel_map]
    exact Finset.sum_congr rfl fun l _ => by rw [ih l]

theorem firstCalls_liftTree {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    firstCalls (liftTree t) = firstCalls t := by
  induction t with
  | stop after => rfl
  | query b after ih => rw [liftTree_query, firstCalls_query, firstCalls_query, ih]
  | node I next ih =>
    rw [liftTree_node, firstCalls_node, firstCalls_node]
    simp only [ih]

/-- `pruneTree keep t` only depends on `keep` at the positions `< q` (the hypothesis must be
carried through the induction: the subtree of a call at position `k` has budget `k`). -/
theorem pruneTree_congr {keep keep' : ℕ → Bool → Bool} {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (t : QTree H O q B) (h : ∀ k < q, keep k = keep' k) :
    pruneTree keep t = pruneTree keep' t := by
  revert h
  induction t with
  | stop after => intro _; rfl
  | @query k b after ih =>
    intro h
    rw [pruneTree_query, pruneTree_query, h k (Nat.lt_add_one k),
      ih (fun j hj => h j (by omega))]
  | node I next ih =>
    intro h
    rw [pruneTree_node, pruneTree_node]
    exact node_congr I fun l => ih l h

/-- `relabelTree lab t` only depends on `lab` at the positions `< q`. -/
theorem relabelTree_congr {lab lab' : ℕ → Bool → Bool} {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (t : QTree H O q B) (h : ∀ k < q, lab k = lab' k) :
    relabelTree lab t = relabelTree lab' t := by
  revert h
  induction t with
  | stop after => intro _; rfl
  | @query k b after ih =>
    intro h
    rw [relabelTree_query, relabelTree_query, h k (Nat.lt_add_one k),
      ih (fun j hj => h j (by omega))]
  | node I next ih =>
    intro h
    rw [relabelTree_node, relabelTree_node]
    exact node_congr I fun l => ih l h

/-- The position `k` does not occur in a tree of budget `k` (`pruneTree_congr`). -/
theorem pruneTree_keepFirst_insert_self {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (s : Finset ℕ) (t : QTree H O k B) :
    pruneTree (keepFirst (insert k s)) t = pruneTree (keepFirst s) t := by
  refine pruneTree_congr t fun j hj => ?_
  funext b
  simp [keepFirst, Finset.mem_insert, Nat.ne_of_lt hj]

/-- The position `k` does not occur in a tree of budget `k` (`relabelTree_congr`). -/
theorem coinTree_insert_self {k : ℕ} {B : Type} [Fintype B] [DecidableEq B] (c : Finset ℕ)
    (t : QTree H O k B) : coinTree (insert k c) t = coinTree c t := by
  unfold coinTree
  refine relabelTree_congr t fun j hj => ?_
  funext b
  simp [Finset.mem_insert, Nat.ne_of_lt hj]

end
end OLB
end Indefinite
