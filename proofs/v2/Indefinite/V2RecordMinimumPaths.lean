import Indefinite.V2RecordMinimum
import Indefinite.TCFitTree

/-!
# Pathwise interpretation of the query minimum

Every path may end early. The words here include all choices of classical
outcome labels in the ordinary circuit and all prefixes of those words.
-/

set_option autoImplicit false

open QIT
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2
noncomputable section

section Trees

variable {H O B : Type} [Fintype H] [Fintype O] [Fintype B]
  [DecidableEq H] [DecidableEq O] [DecidableEq B] {q r : ℕ}

/-- A tree whose every word has at most r calls can be given budget r,
preserving its channel for both arbitrary oracles and its individual caps. -/
theorem recost_of_path_lengths (T : QTree H O q B)
    (h : ∀ u, TC.PathWord T u → u.length ≤ r) :
    ∃ S : QTree H O r B, (∀ F G, S.channel F G = T.channel F G) ∧
      ∀ b, TC.boxCalls b S = TC.boxCalls b T := by
  induction T generalizing r with
  | stop after => exact ⟨.stop after, fun _ _ => rfl, fun _ => rfl⟩
  | query b after ih =>
    cases r with
    | zero =>
      have hbad := h [b] (.query b (.nil after))
      simp at hbad
    | succ r =>
      have hrest : ∀ u, TC.PathWord after u → u.length ≤ r :=
        fun u hu => Nat.le_of_succ_le_succ (h (b :: u) (.query b hu))
      obtain ⟨S, hS, hc⟩ := ih hrest
      refine ⟨.query b S, ?_, ?_⟩
      · intro F G
        rw [TC.tree_query_channel, TC.tree_query_channel, hS]
      · intro a
        rw [TC.boxCalls_query, TC.boxCalls_query, hc]
  | node I next ih =>
    choose S hS hc using fun l => ih l (r := r) (fun u hu => h u (.node I l hu))
    refine ⟨.node I S, ?_, ?_⟩
    · intro F G
      exact TC.tree_node_channel_congr I (fun l => hS l F G)
    · intro b
      rw [TC.boxCalls_node, TC.boxCalls_node]
      simp_rw [hc]

/-- The separate cap for either box is exactly equivalent to the corresponding
bound on every path. They need not have a common maximizing path. -/
theorem boxCalls_le_iff_paths (T : QTree H O q B) (b : Bool) :
    TC.boxCalls b T ≤ r ↔ ∀ u, TC.PathWord T u → u.count b ≤ r := by
  refine ⟨fun h _ hu => (hu.count_le_boxCalls b).trans h, ?_⟩
  induction T generalizing r with
  | stop after => exact fun _ => Nat.zero_le _
  | query a after ih =>
    intro h
    rw [TC.boxCalls_query]
    by_cases he : a = b
    · subst a
      rw [if_pos rfl]
      cases r with
      | zero =>
        have hbad := h [b] (.query b (.nil after))
        simp at hbad
      | succ r =>
        rw [Nat.add_comm]
        apply Nat.succ_le_succ
        apply ih
        intro u hu
        have hs := h (b :: u) (.query b hu)
        rw [List.count_cons_self] at hs
        exact Nat.le_of_succ_le_succ hs
    · rw [if_neg he, zero_add]
      apply ih
      intro u hu
      have hs := h (a :: u) (.query a hu)
      rw [List.count_cons_of_ne he] at hs
      exact hs
  | node I next ih =>
    intro h
    rw [TC.boxCalls_node]
    exact Finset.sup_le (fun l _ => ih l (fun u hu => h u (.node I l hu)))

end Trees

variable {d q : ℕ} [NeZero d] {ε : ℝ}

/-- The minimum compares with the actual path lengths of trees even when the
declared budget k is larger. The simulator is still chosen before both boxes. -/
theorem simulationQueryCost_le_iff_paths :
    simulationQueryCost d ε ≤ ↑q ↔
      ∃ (k : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M) (T : Simulator d k M),
        (∀ u, TC.PathWord T u → u.length ≤ q) ∧
        ∀ A B : Box d, channelError T A B ≤ ε := by
  rw [simulationQueryCost_le_iff]
  constructor
  · rintro ⟨M, _, _, T, hT⟩
    exact ⟨q, M, inferInstance, inferInstance, T, fun _ hu => hu.length_le, hT⟩
  · rintro ⟨k, M, _, _, T, hlen, hT⟩
    obtain ⟨S, hS, _⟩ := recost_of_path_lengths T hlen
    refine ⟨M, inferInstance, inferInstance, S, fun A B => ?_⟩
    unfold channelError
    rw [hS]
    exact hT A B

/-- At a finite minimum a path of the minimum length exists in every feasible
tree carrying that budget. Thus the numerical cap cannot contain slack. -/
theorem simulationQueryCost_path_attained (h : simulationQueryCost d ε = ↑q)
    {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M)
    (hT : ∀ A B : Box d, channelError T A B ≤ ε) :
    ∃ u, TC.PathWord T u ∧ u.length = q := by
  cases q with
  | zero => exact ⟨[], .nil T, rfl⟩
  | succ q =>
    by_contra hn
    have hlen : ∀ u, TC.PathWord T u → u.length ≤ q := by
      intro u hu
      have hne : u.length ≠ q + 1 := fun he => hn ⟨u, hu, he⟩
      have hle := hu.length_le
      omega
    have hsmall : simulationQueryCost d ε ≤ ↑q :=
      simulationQueryCost_le_iff_paths.mpr
        ⟨q + 1, M, inferInstance, inferInstance, T, hlen, hT⟩
    rw [h, Nat.cast_le] at hsmall
    omega

end
end Indefinite.V2
