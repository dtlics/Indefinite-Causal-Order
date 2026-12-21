import Indefinite.LBTree

/-!
# Ordinary lower bounds (blueprint), part 2: expanding a noisy box over measurement patterns

"Pad the circuit to `q` calls and condition on the positions `L ⊆ [q]` at which a measurement
takes place" (Section 5.2).  If the first box is `(1-p) id + p A`, every call to it is replaced by
the identity or by `A`; the call at position `k` uses `A` iff `k ∈ s`, and the pattern `s` has
weight `p^|s| (1-p)^(q-|s|)`.  Likewise a box `(1-r) A + r B` used in both slots expands over the
coin patterns `c ⊆ [q]` (positions answered by `B`).

* `patternWeight p q s = p^|s| (1-p)^(q-|s|)`, summing to `1` over `s ⊆ [0,q)`, with mean size
  `∑ w(s) |s| = p q`;
* `channel_map_expand_first`, `channel_map_expand_coin` : the two expansions, as identities of
  linear maps (no positivity is used: both are polynomial identities in `p`, resp. `r`).

Proof plan for the expansions: induction on the tree.  `stop`: `sum_patternWeight`.  `query`:
`Tree.query_map`, `sum_powerset_range_succ` to split the patterns of `[0,k+1)` into `s` and
`insert k s` with `s ⊆ [0,k)`, `patternWeight_succ` / `patternWeight_succ_insert`,
`pruneTree_keepFirst_insert_self` / `coinTree_insert_self` to drop the position `k` from the
pattern of the subtree, `liftTree_channel_map`, and bilinearity of `LinearMap.comp`.  `node`: the
node map is `∑ l, (next l).map ∘ₗ branchMap I l` (`ICO.InstrumentCompression.adaptiveMap`);
exchange the two finite sums.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

/-! ### Pattern weights -/

/-- Weight of the measurement pattern `s` among `q` padded calls, each measuring independently
with probability `p`. -/
def patternWeight (p : ℝ) (q : ℕ) (s : Finset ℕ) : ℝ := p ^ s.card * (1 - p) ^ (q - s.card)

theorem patternWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (q : ℕ) (s : Finset ℕ) :
    0 ≤ patternWeight p q s := by
  exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.2 hp.2) _)

/-- The weights form a probability distribution on the patterns `s ⊆ [0,q)`
(`Finset.sum_pow_mul_eq_add_pow`). -/
theorem sum_patternWeight (p : ℝ) (q : ℕ) :
    ∑ s ∈ (Finset.range q).powerset, patternWeight p q s = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.range q)
  have h1 : p + (1 - p) = 1 := by ring
  rw [Finset.card_range, h1, one_pow] at h
  exact h

/-! Private copies of the splitting lemmas below, used for the binomial mean. -/

private theorem sum_powerset_range_succ_aux {β : Type*} [AddCommMonoid β] (k : ℕ)
    (f : Finset ℕ → β) :
    ∑ s ∈ (Finset.range (k + 1)).powerset, f s =
      ∑ s ∈ (Finset.range k).powerset, (f s + f (insert k s)) := by
  rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self,
    Finset.sum_add_distrib]

private theorem patternWeight_succ_aux (p : ℝ) {k : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range k) :
    patternWeight p (k + 1) s = (1 - p) * patternWeight p k s := by
  have hc : s.card ≤ k := by simpa using Finset.card_le_card hs
  unfold patternWeight
  rw [show k + 1 - s.card = (k - s.card) + 1 by omega, pow_succ]
  ring

private theorem patternWeight_succ_insert_aux (p : ℝ) {k : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range k) :
    patternWeight p (k + 1) (insert k s) = p * patternWeight p k s := by
  have hk : k ∉ s := fun h => Finset.notMem_range_self (hs h)
  unfold patternWeight
  rw [Finset.card_insert_of_notMem hk, show k + 1 - (s.card + 1) = k - s.card by omega, pow_succ]
  ring

/-- The mean number of measuring calls is `p q` (binomial mean; e.g. induction on `q` with
`sum_powerset_range_succ`). -/
theorem sum_patternWeight_mul_card (p : ℝ) (q : ℕ) :
    ∑ s ∈ (Finset.range q).powerset, patternWeight p q s * (s.card : ℝ) = p * q := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [sum_powerset_range_succ_aux]
    have h : ∀ s ∈ (Finset.range k).powerset,
        patternWeight p (k + 1) s * (s.card : ℝ) +
            patternWeight p (k + 1) (insert k s) * ((insert k s).card : ℝ) =
          patternWeight p k s * (s.card : ℝ) + p * patternWeight p k s := by
      intro s hs
      have hs' : s ⊆ Finset.range k := Finset.mem_powerset.1 hs
      have hk : k ∉ s := fun h => Finset.notMem_range_self (hs' h)
      rw [patternWeight_succ_aux p hs', patternWeight_succ_insert_aux p hs',
        Finset.card_insert_of_notMem hk]
      push_cast
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih, ← Finset.mul_sum, sum_patternWeight]
    push_cast
    ring

/-- Patterns of `[0,k+1)` are the patterns `s` of `[0,k)` and the patterns `insert k s`
(`Finset.range_succ`, `Finset.sum_powerset_insert`). -/
theorem sum_powerset_range_succ {β : Type*} [AddCommMonoid β] (k : ℕ) (f : Finset ℕ → β) :
    ∑ s ∈ (Finset.range (k + 1)).powerset, f s =
      ∑ s ∈ (Finset.range k).powerset, (f s + f (insert k s)) := by
  exact sum_powerset_range_succ_aux k f

theorem patternWeight_succ (p : ℝ) {k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range k) :
    patternWeight p (k + 1) s = (1 - p) * patternWeight p k s := by
  exact patternWeight_succ_aux p hs

theorem patternWeight_succ_insert (p : ℝ) {k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range k) :
    patternWeight p (k + 1) (insert k s) = p * patternWeight p k s := by
  exact patternWeight_succ_insert_aux p hs

/-! ### The two expansions -/

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-! Private helpers: composition with a finite sum, and the one-step equations of the circuit
channel and of the tree operations. -/

private theorem sum_comp_aux {R M N P ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P] (S : Finset ι)
    (f : ι → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ i ∈ S, f i).comp g = ∑ i ∈ S, (f i).comp g := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

private theorem query_map_false_aux {k : ℕ} (after : QTree H O k H) (F G : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.query false after).channel F G).map =
      (after.channel F G).map.comp F.map := rfl

private theorem query_map_true_aux {k : ℕ} (after : QTree H O k H) (F G : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.query true after).channel F G).map =
      (after.channel F G).map.comp G.map := rfl

private theorem node_map_aux {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C)
    (F G : Channel H H) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel F G).map =
      ∑ l, ((next l).channel F G).map.comp (ICO.InstrumentCompression.branchMap I l) := rfl

private theorem pruneTree_query_of_true {keep : ℕ → Bool → Bool} {k : ℕ} {b : Bool}
    (h : keep k b = true) (after : QTree H O k H) :
    pruneTree keep (.query b after) = .query b (pruneTree keep after) := by
  rw [pruneTree_query, if_pos h]

private theorem pruneTree_query_of_false {keep : ℕ → Bool → Bool} {k : ℕ} {b : Bool}
    (h : keep k b = false) (after : QTree H O k H) :
    pruneTree keep (.query b after) = liftTree (pruneTree keep after) := by
  rw [pruneTree_query, if_neg (by simp [h])]

private theorem coinTree_stop_aux (c : Finset ℕ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) : coinTree c (.stop after : QTree H O q B) = .stop after := rfl

private theorem coinTree_query_aux (c : Finset ℕ) {k : ℕ} (b : Bool) (after : QTree H O k H) :
    coinTree c (.query b after) = .query (decide (k ∈ c)) (coinTree c after) := rfl

private theorem coinTree_node_aux (c : Finset ℕ) {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    coinTree c (.node I next) = .node I (fun l => coinTree c (next l)) := rfl

/-- **Expansion of the first box over measurement patterns.**  If the first box is
`(1-p) id + p A`, the circuit is the `patternWeight`-mixture over `s ⊆ [0,q)` of the pruned
circuits in which the first box is `A` and only the first-box calls at the positions of `s`
remain. -/
theorem channel_map_expand_first {p : ℝ} {F G A : Channel H H}
    (hF : F.map = (1 - p) • LinearMap.id + p • A.map) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (t : QTree H O q B) :
    (t.channel F G).map =
      ∑ s ∈ (Finset.range q).powerset,
        patternWeight p q s • ((pruneTree (keepFirst s) t).channel A G).map := by
  induction t with
  | stop after =>
    simp only [pruneTree_stop, ICO.BudgetQueryTree.Tree.stop_map]
    rw [← Finset.sum_smul, sum_patternWeight, one_smul]
  | @query k b after ih =>
    rw [sum_powerset_range_succ]
    cases b with
    | false =>
      rw [query_map_false_aux, ih, sum_comp_aux]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hs' : s ⊆ Finset.range k := Finset.mem_powerset.1 hs
      have hk : k ∉ s := fun h => Finset.notMem_range_self (hs' h)
      have h1 : keepFirst s k false = false := by simp [keepFirst, hk]
      have h2 : keepFirst (insert k s) k false = true := by simp [keepFirst]
      rw [patternWeight_succ p hs', patternWeight_succ_insert p hs',
        pruneTree_query_of_false h1, pruneTree_query_of_true h2,
        pruneTree_keepFirst_insert_self, liftTree_channel_map, query_map_false_aux, hF,
        LinearMap.smul_comp, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul,
        LinearMap.comp_id, smul_add, smul_smul, smul_smul,
        mul_comm (patternWeight p k s) (1 - p), mul_comm (patternWeight p k s) p]
    | true =>
      rw [query_map_true_aux, ih, sum_comp_aux]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hs' : s ⊆ Finset.range k := Finset.mem_powerset.1 hs
      have h1 : keepFirst s k true = true := rfl
      have h2 : keepFirst (insert k s) k true = true := rfl
      rw [patternWeight_succ p hs', patternWeight_succ_insert p hs',
        pruneTree_query_of_true h1, pruneTree_query_of_true h2,
        pruneTree_keepFirst_insert_self, query_map_true_aux, ← add_smul, LinearMap.smul_comp]
      congr 1
      ring
  | node I next ih =>
    rw [node_map_aux]
    simp only [pruneTree_node, node_map_aux, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [ih l, sum_comp_aux]
    exact Finset.sum_congr rfl (fun s _ => LinearMap.smul_comp _ _ _)

/-- **Expansion of a two-outcome box used in both slots over coin patterns.**  If the box is
`(1-r) A + r A'`, the circuit is the `patternWeight r q`-mixture over `c ⊆ [0,q)` of the circuits
whose call at position `k` is answered by `A'` if `k ∈ c` and by `A` otherwise. -/
theorem channel_map_expand_coin {r : ℝ} {F A A' : Channel H H}
    (hF : F.map = (1 - r) • A.map + r • A'.map) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (t : QTree H O q B) :
    (t.channel F F).map =
      ∑ c ∈ (Finset.range q).powerset, patternWeight r q c • ((coinTree c t).channel A A').map := by
  induction t with
  | stop after =>
    simp only [coinTree_stop_aux, ICO.BudgetQueryTree.Tree.stop_map]
    rw [← Finset.sum_smul, sum_patternWeight, one_smul]
  | @query k b after ih =>
    rw [sum_powerset_range_succ]
    have hq : ((ICO.BudgetQueryTree.Tree.query b after).channel F F).map =
        (after.channel F F).map.comp F.map := by
      cases b <;> rfl
    rw [hq, ih, sum_comp_aux]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have hc' : c ⊆ Finset.range k := Finset.mem_powerset.1 hc
    have hk : k ∉ c := fun h => Finset.notMem_range_self (hc' h)
    rw [patternWeight_succ r hc', patternWeight_succ_insert r hc', coinTree_query_aux,
      coinTree_query_aux, coinTree_insert_self, decide_eq_false hk,
      decide_eq_true (Finset.mem_insert_self k c), query_map_false_aux, query_map_true_aux, hF,
      LinearMap.smul_comp, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul,
      smul_add, smul_smul, smul_smul, mul_comm (patternWeight r k c) (1 - r),
      mul_comm (patternWeight r k c) r]
  | node I next ih =>
    rw [node_map_aux]
    simp only [coinTree_node_aux, node_map_aux, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [ih l, sum_comp_aux]
    exact Finset.sum_congr rfl (fun c _ => LinearMap.smul_comp _ _ _)

end
end OLB
end Indefinite
