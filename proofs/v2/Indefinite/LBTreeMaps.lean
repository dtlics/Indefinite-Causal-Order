import Indefinite.LBTree

/-!
# Ordinary lower bounds (blueprint), part 1b: what the tree operations do to the circuit

* `firstCalls_pruneTree_keepFirst_le(_card)` : after pruning to the pattern `s`, every path calls
  the first box at most `|s|` times;
* `relabelTree_channel_map_same`, `swapTree_channel_map`, `firstOnly_channel_map` : relabelling the
  calls (same boxes; the box swap; merging two equal boxes);
* `channel_map_eq_of_firstCalls_eq_zero` : a tree that never calls the first box ignores it.

All proofs are inductions on the tree (`Tree.query_map`; for `node`, the node map
`ICO.InstrumentCompression.adaptiveMap` only depends on the maps of the subtrees, and
`firstCalls` of a node is a `Finset.sup`, `Finset.sup_le`, `Finset.sup_eq_bot_iff`).
Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- After pruning to the pattern `s`, every path calls the first box at most `|s ∩ [0,q)|`
times (the first-box calls on a path sit at distinct positions of `s`). -/
theorem firstCalls_pruneTree_keepFirst_le (s : Finset ℕ) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (t : QTree H O q B) :
    firstCalls (pruneTree (keepFirst s) t) ≤ (s.filter (· < q)).card := by
  induction t with
  | stop _ => exact Nat.zero_le _
  | @query k b after ih =>
    have hsub : s.filter (· < k) ⊆ s.filter (· < k + 1) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hmono := Finset.card_le_card hsub
    rw [pruneTree_query]
    by_cases hkeep : keepFirst s k b = true
    · rw [if_pos hkeep]
      cases b with
      | true =>
        show 0 + firstCalls (pruneTree (keepFirst s) after) ≤ _
        omega
      | false =>
        have hk : k ∈ s := by simpa [keepFirst] using hkeep
        have hlt : (s.filter (· < k)).card < (s.filter (· < k + 1)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset hsub]
          exact ⟨k, by simp [hk], by simp⟩
        show 1 + firstCalls (pruneTree (keepFirst s) after) ≤ _
        omega
    · rw [if_neg hkeep, firstCalls_liftTree]
      exact ih.trans hmono
  | node _ _ ih =>
    rw [pruneTree_node, firstCalls_node]
    exact Finset.sup_le (fun l _ => ih l)

/-- For a pattern `s ⊆ [0,q)`: at most `|s|` first-box calls on every path. -/
theorem firstCalls_pruneTree_keepFirst_le_card {s : Finset ℕ} {q : ℕ} (hs : s ⊆ Finset.range q)
    {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    firstCalls (pruneTree (keepFirst s) t) ≤ s.card := by
  have hfilter : s.filter (· < q) = s :=
    Finset.filter_true_of_mem (fun x hx => Finset.mem_range.mp (hs hx))
  have h := firstCalls_pruneTree_keepFirst_le s t
  rwa [hfilter] at h

/-- The map of a `node` only depends on the maps of its subtrees. -/
private theorem node_channel_map_congr {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) {next next' : L → QTree H O q C}
    {F G F' G' : Channel H H}
    (h : ∀ l, ((next l).channel F G).map = ((next' l).channel F' G').map) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel F G).map =
      ((ICO.BudgetQueryTree.Tree.node I next').channel F' G').map := by
  show (∑ l, ((next l).channel F G).map.comp (ICO.InstrumentCompression.branchMap I l)) =
    ∑ l, ((next' l).channel F' G').map.comp (ICO.InstrumentCompression.branchMap I l)
  exact Finset.sum_congr rfl (fun l _ => by rw [h l])

/-- Relabelling: if each relabelled call (boxes `F`, `G`) acts as the original call does with the
boxes `F'`, `G'`, then the relabelled tree with `F`, `G` is the tree with `F'`, `G'`. -/
private theorem relabelTree_channel_map_of (lab : ℕ → Bool → Bool) {F G F' G' : Channel H H}
    (h : ∀ k b, (if lab k b then G else F).map = (if b then G' else F').map)
    {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B) :
    ((relabelTree lab t).channel F G).map = (t.channel F' G').map := by
  induction t with
  | stop _ => rfl
  | @query k b _ ih =>
    rw [relabelTree_query, ICO.BudgetQueryTree.Tree.query_map,
      ICO.BudgetQueryTree.Tree.query_map, ih, h k b]
  | node I _ ih =>
    rw [relabelTree_node]
    exact node_channel_map_congr I ih

/-- With the same channel in both boxes the labels do not matter. -/
theorem relabelTree_channel_map_same (lab : ℕ → Bool → Bool) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (t : QTree H O q B) (F : Channel H H) :
    ((relabelTree lab t).channel F F).map = (t.channel F F).map := by
  exact relabelTree_channel_map_of lab (fun _ _ => by simp only [ite_self]) t

/-- The box swap. -/
theorem swapTree_channel_map {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B)
    (F G : Channel H H) : ((swapTree t).channel F G).map = (t.channel G F).map := by
  exact relabelTree_channel_map_of (fun _ b => !b) (fun _ b => by cases b <;> rfl) t

/-- Merging the boxes: a tree whose two boxes are the same channel `F` is the tree that only
calls the first box, with any second box. -/
theorem firstOnly_channel_map {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (t : QTree H O q B)
    (F G : Channel H H) : ((firstOnly t).channel F G).map = (t.channel F F).map := by
  exact relabelTree_channel_map_of (fun _ _ => false) (fun _ b => by cases b <;> rfl) t

/-- A tree that never calls the first box does not depend on it. -/
theorem channel_map_eq_of_firstCalls_eq_zero {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (t : QTree H O q B) (h : firstCalls t = 0) (F F' G : Channel H H) :
    (t.channel F G).map = (t.channel F' G).map := by
  induction t with
  | stop _ => rfl
  | query b after ih =>
    cases b with
    | false =>
      have h1 : 1 + firstCalls after = 0 := h
      omega
    | true =>
      have h0 : firstCalls after = 0 := by
        have h1 : 0 + firstCalls after = 0 := h
        omega
      show (after.channel F G).map.comp G.map = (after.channel F' G).map.comp G.map
      rw [ih h0]
  | node I next ih =>
    have h' : ∀ l, firstCalls (next l) = 0 := by
      intro l
      have hle : firstCalls (next l) ≤ Finset.univ.sup (fun l => firstCalls (next l)) :=
        Finset.le_sup (f := fun l => firstCalls (next l)) (Finset.mem_univ l)
      have h2 : Finset.univ.sup (fun l => firstCalls (next l)) = 0 := h
      omega
    exact node_channel_map_congr I (fun l => ih l (h' l))

end
end OLB
end Indefinite
