import Indefinite.OrdinaryCircuit

/-!
# Lemma 7 blueprint: absorbing the calls to a fixed second box

For `hidden_measurement_fixed` the second box is a fixed channel `N`.  Replacing every call
`query true` by an instrument node with Kraus operators `N_j ⊗ 1_M` (followed by the absorbed
subtree) and keeping the calls `query false` gives a tree whose budget is the largest number of
first-box calls on a path (`firstCount`, the same recursion as `firstCalls`).  Budgets of
subtrees are raised to a common value with `raise_exists` (a `stop` is allowed at any budget,
nodes keep the budget and a query lowers it by one).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.HM

noncomputable section

/-- The largest number of calls to the first box on a path (same recursion as `firstCalls`). -/
def firstCount {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O] {q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] (tree : ICO.BudgetQueryTree.Tree H O q B) : ℕ := by
  induction tree with
  | stop _ => exact 0
  | query b _ ih => exact (if b then 0 else 1) + ih
  | node _ _ ih => exact Finset.univ.sup ih

/-! ### Unfolding lemmas for the tree semantics and for `firstCount` (private helpers) -/

/-- The channel of an instrument node is the adaptive map of the channels of its children. -/
private theorem node_channel_map {H O B C L : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] {q : ℕ} (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → ICO.BudgetQueryTree.Tree H O q C) (first second : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel first second).map =
      ICO.InstrumentCompression.adaptiveMap I (fun l => (next l).channel first second) :=
  rfl

/-- A call to the second box applies `second`, then the rest of the tree. -/
private theorem query_true_map {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] {q : ℕ} (after : ICO.BudgetQueryTree.Tree H O q H)
    (first second : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.query true after).channel first second).map =
      (after.channel first second).map.comp second.map :=
  rfl

/-- A call to the first box applies `first`, then the rest of the tree. -/
private theorem query_false_map {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] {q : ℕ} (after : ICO.BudgetQueryTree.Tree H O q H)
    (first second : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.query false after).channel first second).map =
      (after.channel first second).map.comp first.map :=
  rfl

/-- A call to the second box is not counted by `firstCount`. -/
private theorem firstCount_query_true {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] {q : ℕ} (after : ICO.BudgetQueryTree.Tree H O q H) :
    firstCount (ICO.BudgetQueryTree.Tree.query true after) = firstCount after :=
  Nat.zero_add (firstCount after)

/-- A call to the first box is counted once by `firstCount`. -/
private theorem firstCount_query_false {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] {q : ℕ} (after : ICO.BudgetQueryTree.Tree H O q H) :
    firstCount (ICO.BudgetQueryTree.Tree.query false after) = 1 + firstCount after :=
  rfl

/-- `firstCount` of an instrument node is the largest count of its children. -/
private theorem firstCount_node {H O B C L : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] {q : ℕ} (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → ICO.BudgetQueryTree.Tree H O q C) :
    firstCount (ICO.BudgetQueryTree.Tree.node I next) =
      Finset.univ.sup (fun l => firstCount (next l)) :=
  rfl

/-- Raising the budget of a tree does not change its channel. -/
theorem raise_exists {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype B] [DecidableEq B] {n m : ℕ} (hnm : n ≤ m) (tree : ICO.BudgetQueryTree.Tree H O n B) :
    ∃ t' : ICO.BudgetQueryTree.Tree H O m B, ∀ first second : Channel H H,
      (t'.channel first second).map = (tree.channel first second).map := by
  induction tree generalizing m with
  | stop after => exact ⟨ICO.BudgetQueryTree.Tree.stop after, fun _ _ => rfl⟩
  | query b after ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, ht⟩ := @ih m' (by omega)
    refine ⟨ICO.BudgetQueryTree.Tree.query b t, fun first second => ?_⟩
    rw [ICO.BudgetQueryTree.Tree.query_map, ICO.BudgetQueryTree.Tree.query_map, ht]
  | node I next ih =>
    choose t ht using fun l => @ih l m hnm
    refine ⟨ICO.BudgetQueryTree.Tree.node I t, fun first second => ?_⟩
    simp only [node_channel_map, ICO.InstrumentCompression.adaptiveMap, ht]

/-- The absorption for a tree with an arbitrary input space `B` (the induction behind
`absorb_exists`).  Every call `query true` (to the fixed box `N`) becomes an instrument node with
Kraus operators `N_j ⊗ 1_M` whose children are all the absorbed subtree; the calls `query false`
are kept.  The resulting tree has budget `firstCount tree` and, whatever its two boxes are, the
same channel as `tree` with second box `N`. -/
private theorem absorb_gen {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] {J : Type} [Fintype J] [DecidableEq J] (N : J → CMatrix (Fin d))
    (hN : ∑ j, (N j)ᴴ * N j = 1) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) :
    ∃ t' : ICO.BudgetQueryTree.Tree (Fin d × M) O (firstCount tree) B,
      ∀ first second : Channel (Fin d × M) (Fin d × M),
        (t'.channel first second).map =
          (tree.channel first (ICO.AllChannelDilation.oracleChannel (M := M) N hN)).map := by
  induction tree with
  | stop after => exact ⟨ICO.BudgetQueryTree.Tree.stop after, fun _ _ => rfl⟩
  | query b after ih =>
    obtain ⟨t, ht⟩ := ih
    cases b with
    | false =>
      obtain ⟨t2, ht2⟩ := raise_exists (n := firstCount after + 1)
        (m := firstCount (ICO.BudgetQueryTree.Tree.query false after))
        (by rw [firstCount_query_false]; omega) (ICO.BudgetQueryTree.Tree.query false t)
      refine ⟨t2, fun first second => ?_⟩
      rw [ht2, query_false_map, query_false_map, ht]
    | true =>
      obtain ⟨t2, ht2⟩ := raise_exists (n := firstCount after)
        (m := firstCount (ICO.BudgetQueryTree.Tree.query true after))
        (firstCount_query_true after).ge
        (ICO.BudgetQueryTree.Tree.node
          (⟨fun j => Matrix.kronecker (N j) (1 : CMatrix M),
            ICO.AllChannelDilation.oracle_complete (M := M) N hN⟩ :
            ICO.InstrumentCompression.Instrument (Fin d × M) (Fin d × M) J)
          (fun _ => t))
      refine ⟨t2, fun first second => ?_⟩
      rw [ht2, query_true_map, node_channel_map]
      apply LinearMap.ext
      intro X
      rw [ICO.InstrumentCompression.adaptiveMap_apply, LinearMap.comp_apply]
      simp only [ht]
      rw [← map_sum]
      rfl
  | node I next ih =>
    rw [firstCount_node]
    choose t ht using ih
    have hle : ∀ l, firstCount (next l) ≤ Finset.univ.sup (fun l => firstCount (next l)) :=
      fun l => Finset.le_sup (f := fun l => firstCount (next l)) (Finset.mem_univ l)
    choose t2 ht2 using fun l => raise_exists (hle l) (t l)
    refine ⟨ICO.BudgetQueryTree.Tree.node I t2, fun first second => ?_⟩
    simp only [node_channel_map, ICO.InstrumentCompression.adaptiveMap, ht2, ht]

/-- Calls to a fixed second box are absorbed into known circuit operations. -/
theorem absorb_exists {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    {J : Type} [Fintype J] [DecidableEq J] (N : J → CMatrix (Fin d))
    (hN : ∑ j, (N j)ᴴ * N j = 1) :
    ∃ t' : ICO.BudgetQueryTree.Tree (Fin d × M) O (firstCount tree) PUnit,
      ∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
        (hK : ∑ i, (K i)ᴴ * K i = 1),
        circuitState t' K K hK hK = circuitState tree K N hK hN := by
  obtain ⟨t', ht'⟩ := absorb_gen N hN tree
  refine ⟨t', ?_⟩
  intro I _ _ K hK
  unfold circuitState
  rw [ht']

end

end Indefinite.HM
