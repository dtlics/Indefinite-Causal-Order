import Indefinite.QueryCost
import Indefinite.TDWrappers
import Indefinite.TCTreeOpsA
import Indefinite.UBTheorems
import Indefinite.V2Interface

/-!
# The minimum worst-case query cost of ordinary switch simulation

The budget is shared by the two boxes. The simulator, including its memory,
is fixed before the pair of channels. An infeasible accuracy has cost infinity.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.V2
noncomputable section

/-- One adaptive ordinary circuit under a total path cap works for every pair. -/
def simulationFeasible (d : ℕ) [NeZero d] (ε : ℝ) (q : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (T : Simulator d q M),
    ∀ A B : Box d, channelError T A B ≤ ε

/-- The paper's Q_ε(d), valued in the extended natural numbers. -/
def simulationQueryCost (d : ℕ) [NeZero d] (ε : ℝ) : WithTop ℕ := by
  classical
  exact if h : ∃ q, simulationFeasible d ε q then ↑(Nat.find h) else ⊤

variable {d q q' : ℕ} [NeZero d] {ε ε' : ℝ}

/-- The all-channel quantifier is equivalent to testing every complete Kraus family. -/
theorem simulation_all_channels_iff {M : Type} [Fintype M] [DecidableEq M]
    (T : Simulator d q M) (ε : ℝ) :
    (∀ A B : Box d, channelError T A B ≤ ε) ↔
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError T A B hA hB ≤ ε := by
  have h := promise_iff T (fun _ _ => True) ε
  constructor
  · intro hT I J _ _ _ _ A B hA hB
    exact h.mp (fun X Y _ => hT X Y) A B hA hB trivial
  · intro hT A B
    exact h.mpr (fun X Y hX hY _ => hT X Y hX hY) A B trivial

/-- Extra budget and looser tolerance preserve feasibility without adding calls. -/
theorem simulationFeasible.mono (h : simulationFeasible d ε q) (hq : q ≤ q')
    (he : ε ≤ ε') : simulationFeasible d ε' q' := by
  obtain ⟨M, _, _, T, hT⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨M, inferInstance, inferInstance, TC.raise j T, fun A B => ?_⟩
  unfold channelError
  rw [TC.raise_map]
  exact (hT A B).trans he

/-- A finite value is attained by an ordinary circuit at the least feasible cap. -/
theorem simulationQueryCost_minimum (h : ∃ k, simulationFeasible d ε k) :
    ∃ q : ℕ, simulationQueryCost d ε = ↑q ∧ IsLeast {k | simulationFeasible d ε k} q := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩
  unfold simulationQueryCost
  rw [dif_pos h]

/-- Precisely the achievable query caps lie above the extended-natural minimum. -/
theorem simulationQueryCost_le_iff :
    simulationQueryCost d ε ≤ ↑q ↔ simulationFeasible d ε q := by
  by_cases h : ∃ k, simulationFeasible d ε k
  · obtain ⟨m, hm, hmin⟩ := simulationQueryCost_minimum h
    rw [hm, Nat.cast_le]
    exact ⟨fun hmq => simulationFeasible.mono hmin.1 hmq le_rfl, fun hq => hmin.2 hq⟩
  · have hn : ¬simulationFeasible d ε q := fun hq => h ⟨q, hq⟩
    simp [simulationQueryCost, h, hn]

theorem simulationQueryCost_eq_top_iff :
    simulationQueryCost d ε = ⊤ ↔ ¬ ∃ q, simulationFeasible d ε q := by
  by_cases h : ∃ q, simulationFeasible d ε q <;> simp [simulationQueryCost, h]

/-- Theorem 1. No finite ordinary circuit gives exact universal simulation. -/
theorem simulationQueryCost_zero (hd : 2 ≤ d) : simulationQueryCost d 0 = ⊤ := by
  apply simulationQueryCost_eq_top_iff.mpr
  rintro ⟨q, M, _, _, T, hT⟩
  exact TD.no_zero_error_full hd T ((simulation_all_channels_iff T 0).mp hT)

/-- At the excluded endpoint, measuring the control uses only two calls. -/
theorem simulationQueryCost_half (d : ℕ) [NeZero d] :
    simulationQueryCost d (1 / 2) ≤ ↑(2 : ℕ) := by
  apply simulationQueryCost_le_iff.mpr
  refine ⟨Fin 2, inferInstance, inferInstance, measureControlTree d,
    (simulation_all_channels_iff _ _).mpr ?_⟩
  intro I J _ _ _ _ A B hA hB
  exact measureControl_error A B hA hB

/-- An absolute upper bound for the cap of a fixed simulator, independent of ε₀. -/
theorem simulationFeasible_upper (d : ℕ) [NeZero d] (he : 0 < ε) (hlt : ε < 1 / 2) :
    ∃ q : ℕ, simulationFeasible d ε q ∧
      (q : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) := by
  obtain ⟨q, M, _, _, T, hq, hT⟩ := UB.simulation_upper_bound_explicit d ε he hlt
  exact ⟨q, ⟨M, inferInstance, inferInstance, T, (simulation_all_channels_iff T ε).mpr hT⟩, hq⟩

/-- For every positive tolerance there is a least feasible ordinary circuit budget. -/
theorem simulationQueryCost_finite (d : ℕ) [NeZero d] (he : 0 < ε) :
    ∃ q : ℕ, simulationQueryCost d ε = ↑q ∧ IsLeast {k | simulationFeasible d ε k} q := by
  apply simulationQueryCost_minimum
  rcases lt_or_ge ε (1 / 2) with hlt | hge
  · obtain ⟨q, hq, _⟩ := simulationFeasible_upper d he hlt
    exact ⟨q, hq⟩
  · exact ⟨2, (simulationQueryCost_le_iff.mp (simulationQueryCost_half d)).mono le_rfl hge⟩

/-- Theorem 2. For the entire interval (0, ε₀] the same positive lower constant
works in every dimension d ≥ 2. The upper constant 70 is absolute. -/
theorem simulationQueryCost_bounds (ε₀ : ℝ) (_h₀ : 0 < ε₀) (h₁ : ε₀ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ q : ℕ, simulationQueryCost d ε = ↑q ∧ IsLeast {k | simulationFeasible d ε k} q ∧
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) := by
  obtain ⟨c, hc, hlower⟩ := simulation_lower_bound (1 / 2 - ε₀) (sub_pos.mpr h₁)
  refine ⟨c, hc, ?_⟩
  intro d _ hd ε he hle
  obtain ⟨r, hr, hu⟩ := simulationFeasible_upper d he (hle.trans_lt h₁)
  obtain ⟨q, hq, hmin⟩ := simulationQueryCost_minimum (d := d) (ε := ε) ⟨r, hr⟩
  refine ⟨q, hq, hmin, ?_, le_trans (Nat.cast_le.mpr (hmin.2 hr)) hu⟩
  obtain ⟨M, _, _, T, hT⟩ := hmin.1
  exact hlower d hd ε he (by linarith) T ((simulation_all_channels_iff T ε).mp hT)

end
end Indefinite.V2
