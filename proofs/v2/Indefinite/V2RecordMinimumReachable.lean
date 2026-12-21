import Indefinite.V2RecordMinimumPaths
import Indefinite.V2RecordMinimumSeparate

/-!
# Worst-case budgets on histories with positive probability

A word records the boxes used up to any point in a branch. The trace of
the unnormalized state at that point is the probability of that history.
One can impose a path cap only on histories occurring with positive
probability for some input and some promised pair. Cutting off excess
calls gives the same channels under the promise, with the cap enforced
on every syntactic path. The cut is independent of the unknown channels.
-/

set_option autoImplicit false

open Matrix QIT ICO.InstrumentCompression
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2
noncomputable section

section Trees

variable {H O B D : Type} [Fintype H] [Fintype O] [Fintype B] [Fintype D]
  [DecidableEq H] [DecidableEq O] [DecidableEq B] [DecidableEq D] {q : ℕ}

/-- From a subnormalized input, follow a single history to a prefix with
strictly positive trace. The same initial state is used along the history. -/
inductive ReachableWord (F G : Channel H H) :
    {q : ℕ} → {B : Type} → [Fintype B] → [DecidableEq B] →
    QTree H O q B → CMatrix B → List Bool → Prop where
  | nil {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (T : QTree H O q B)
      {X : CMatrix B} (h : 0 < X.trace.re) : ReachableWord F G T X []
  | query {q : ℕ} (b : Bool) {after : QTree H O q H} {X : CMatrix H} {u : List Bool} :
      ReachableWord F G after ((if b then G else F).map X) u →
      ReachableWord F G (.query b after) X (b :: u)
  | node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
      [DecidableEq B] [DecidableEq C] [DecidableEq L] (I : Instrument B C L)
      {next : L → QTree H O q C} (l : L) {X : CMatrix B} {u : List Bool} :
      ReachableWord F G (next l) (branchMap I l X) u →
      ReachableWord F G (.node I next) X u

theorem ReachableWord.path {F G : Channel H H} {T : QTree H O q B}
    {X : CMatrix B} {u : List Bool} (h : ReachableWord F G T X u) : TC.PathWord T u := by
  induction h with
  | nil T _ => exact .nil T
  | query b _ ih => exact .query b ih
  | node I l _ ih => exact .node I l ih

/-- A completely positive history map with zero success probability on all
states vanishes as a linear map, hence also in the presence of a reference. -/
theorem historyMap_eq_zero {Φ : MatrixMap D B} (hcp : MatrixMap.IsCompletelyPositive Φ)
    (h : ∀ ρ : State D, (Φ ρ.matrix).trace.re ≤ 0) : Φ = 0 := by
  have hsum : (MatrixMap.choi Φ).trace =
      ∑ i : D, (Φ (QIT.Classical.basisState i).matrix).trace := by
    simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply,
      MatrixMap.choi, QIT.Classical.basisState_matrix]
  have hle : (MatrixMap.choi Φ).trace.re ≤ 0 := by
    rw [hsum, Complex.re_sum]
    exact Finset.sum_nonpos (fun i _ => h (QIT.Classical.basisState i))
  have hz : MatrixMap.choi Φ = 0 := by
    by_contra hn
    exact hle.not_gt (State.posSemidef_trace_pos_of_ne_zero hcp hn)
  apply MatrixMap.choi_inj
  rw [hz]
  rfl

/-- Pruning at a forbidden query is uniform in the two unknown oracles.
The arbitrary completely positive map Φ describes a previous history. -/
theorem prune_forbidden_queries (D : Type) [Fintype D] [DecidableEq D]
    (T : QTree H O q B) (P : List Bool → Prop) (hP : P []) :
    ∃ S : QTree H O q B, (∀ u, TC.PathWord S u → P u) ∧
      ∀ (F G : Channel H H) (Φ : MatrixMap D B), MatrixMap.IsCompletelyPositive Φ →
        (∀ (ρ : State D) u, ReachableWord F G T (Φ ρ.matrix) u → P u) →
        ∀ X, (S.channel F G).map (Φ X) = (T.channel F G).map (Φ X) := by
  classical
  induction T generalizing P with
  | stop after =>
    refine ⟨.stop after, ?_, fun _ _ _ _ _ _ => rfl⟩
    intro u hu
    cases hu
    exact hP
  | query b after ih =>
    by_cases hp : P [b]
    · obtain ⟨S, hs, he⟩ := ih (fun u => P (b :: u)) hp
      refine ⟨.query b S, ?_, ?_⟩
      · intro u hu
        cases hu with
        | nil => exact hP
        | query _ hu => exact hs _ hu
      · intro F G Φ hcp h X
        let C := if b then G else F
        exact he F G (C.map.comp Φ)
          (MatrixMap.isCompletelyPositive_comp _ _ C.completelyPositive hcp)
          (fun ρ _ hu => h ρ _ (.query b hu)) X
    · let stop := after.channel (Channel.idChannel H) (Channel.idChannel H)
      refine ⟨.stop stop, ?_, ?_⟩
      · intro u hu
        cases hu
        exact hP
      · intro F G Φ hcp h X
        have hz : Φ = 0 := historyMap_eq_zero hcp (by
          intro ρ
          apply le_of_not_gt
          intro hpos
          apply hp
          apply h ρ [b]
          apply ReachableWord.query
          apply ReachableWord.nil
          rwa [(if b then G else F).tracePreserving])
        rw [hz, LinearMap.zero_apply, map_zero, map_zero]
  | node I next ih =>
    choose S hs he using fun l => ih l P hP
    refine ⟨.node I S, ?_, ?_⟩
    · intro u hu
      cases hu with
      | nil => exact hP
      | node _ l hu => exact hs l _ hu
    · intro F G Φ hcp h X
      rw [TC.tree_node_channel, TC.tree_node_channel]
      change adaptiveMap I (fun l => (S l).channel F G) (Φ X) =
        adaptiveMap I (fun l => (next l).channel F G) (Φ X)
      rw [adaptiveMap_apply, adaptiveMap_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : MatrixMap.IsCompletelyPositive (branchMap I l) :=
        MatrixMap.ofKraus_completelyPositive _
      have heq := he l F G ((branchMap I l).comp Φ)
        (MatrixMap.isCompletelyPositive_comp _ _ hc hcp)
        (fun ρ _ hu => h ρ _ (.node I l hu)) X
      rw [LinearMap.comp_apply, branchMap_apply] at heq
      exact heq

end Trees

variable {d q MA MB : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- Some control-target state reaches this word with positive probability on
the indicated pair. Private oracle records are summed out by each channel. -/
def reachableOnPair (T : Simulator d q M) (A B : Box d) (u : List Bool) : Prop :=
  ∃ ρ : State (ControlTarget d), ReachableWord
    (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M)) T ρ.matrix u

/-- A single replacement simulator satisfies the syntax restriction everywhere
and has exactly the same half-diamond error on every promised pair. -/
theorem restrict_paths_on_promise (T : Simulator d q M) (R : Box d → Box d → Prop)
    (P : List Bool → Prop) (hP : P [])
    (h : ∀ A B, R A B → ∀ u, reachableOnPair T A B u → P u) :
    ∃ S : Simulator d q M, (∀ u, TC.PathWord S u → P u) ∧
      ∀ A B, R A B → channelError S A B = channelError T A B := by
  obtain ⟨S, hs, he⟩ := prune_forbidden_queries (ControlTarget d) T P hP
  refine ⟨S, hs, ?_⟩
  intro A B hAB
  let F := A.prod (Channel.idChannel M)
  let G := B.prod (Channel.idChannel M)
  have heq : S.channel F G = T.channel F G := by
    apply TC.channel_ext
    apply LinearMap.ext
    intro X
    let I := Channel.idChannel (ControlTarget d)
    have hstep := he F G I.map I.completelyPositive (by
      intro ρ u hu
      rw [show I.map ρ.matrix = ρ.matrix from TC.idChannel_map_apply _] at hu
      exact h A B hAB u ⟨ρ, hu⟩) X
    rwa [show I.map X = X from TC.idChannel_map_apply _] at hstep
  unfold channelError
  rw [heq]

/-- Even when the total cap is imposed only on positive-probability histories
for the input and channels used, the minimum query cost is unchanged. -/
theorem simulationQueryCost_le_iff_reachable {ε : ℝ} :
    simulationQueryCost d ε ≤ ↑q ↔
      ∃ (k : ℕ) (N : Type) (_ : Fintype N) (_ : DecidableEq N) (T : Simulator d k N),
        (∀ A B u, reachableOnPair T A B u → u.length ≤ q) ∧
        ∀ A B : Box d, channelError T A B ≤ ε := by
  rw [simulationQueryCost_le_iff_paths]
  constructor
  · rintro ⟨k, N, _, _, T, hlen, hT⟩
    exact ⟨k, N, inferInstance, inferInstance, T,
      fun _ _ u hu => hlen u (Exists.choose_spec hu).path, hT⟩
  · rintro ⟨k, N, _, _, T, hlen, hT⟩
    obtain ⟨S, hs, he⟩ := restrict_paths_on_promise T (fun _ _ => True)
      (fun u => u.length ≤ q) (Nat.zero_le _) (fun A B _ => hlen A B)
    exact ⟨k, N, inferInstance, inferInstance, S, hs,
      fun A B => (he A B trivial).trans_le (hT A B)⟩

/-- Counts of the two boxes can also be bounded on reachable histories.
The whole set of achievable worst-case errors is unchanged. -/
theorem separateBudgetErrors_iff_reachable {e : ℝ} :
    e ∈ separateBudgetErrors d MA MB ↔
      ∃ (k : ℕ) (N : Type) (_ : Fintype N) (_ : DecidableEq N) (T : Simulator d k N),
        (∀ A B u, reachableOnPair T A B u → u.count false ≤ MA ∧ u.count true ≤ MB) ∧
        e = simulationWorstCaseError T := by
  constructor
  · rintro ⟨k, N, _, _, T, hA, hB, rfl⟩
    refine ⟨k, N, inferInstance, inferInstance, T, ?_, rfl⟩
    rintro A B u ⟨ρ, hu⟩
    exact ⟨(hu.path.count_le_boxCalls false).trans hA,
      (hu.path.count_le_boxCalls true).trans hB⟩
  · rintro ⟨k, N, _, _, T, hlen, rfl⟩
    obtain ⟨S, hs, he⟩ := restrict_paths_on_promise T (fun _ _ => True)
      (fun u => u.count false ≤ MA ∧ u.count true ≤ MB)
      ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun A B _ => hlen A B)
    refine ⟨k, N, inferInstance, inferInstance, S,
      (boxCalls_le_iff_paths S false).mpr (fun u hu => (hs u hu).1),
      (boxCalls_le_iff_paths S true).mpr (fun u hu => (hs u hu).2), ?_⟩
    have heq : ∀ A B, channelError S A B = channelError T A B :=
      fun A B => he A B trivial
    simp only [simulationWorstCaseError, heq]

end
end Indefinite.V2
