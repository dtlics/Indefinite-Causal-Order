import Indefinite.V2RecordMinimum

/-!
# The minimax error at separate query budgets

The supremum ranges over all ordered pairs of channels for the same circuit.
The infimum ranges over finite adaptive circuits obeying both path caps.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.V2
noncomputable section

variable {d q MA MB : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- Worst-case half-diamond error for one fixed ordinary simulator. -/
def simulationWorstCaseError (T : Simulator d q M) : ℝ :=
  sSup {e : ℝ | ∃ A B : Box d, e = channelError T A B}

theorem channelError_le_worstCase (T : Simulator d q M) (A B : Box d) :
    channelError T A B ≤ simulationWorstCaseError T := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨X, Y, rfl⟩
    exact TC.diamond_le_one _ _
  · exact ⟨A, B, rfl⟩

theorem simulationWorstCaseError_le_iff (T : Simulator d q M) (ε : ℝ) :
    simulationWorstCaseError T ≤ ε ↔ ∀ A B : Box d, channelError T A B ≤ ε := by
  refine ⟨fun h A B => (channelError_le_worstCase T A B).trans h, ?_⟩
  intro h
  let I : Box d := Channel.idChannel (Fin d)
  apply csSup_le
  · exact ⟨_, I, I, rfl⟩
  · rintro _ ⟨A, B, rfl⟩
    exact h A B

theorem simulationWorstCaseError_mem_unitInterval (T : Simulator d q M) :
    simulationWorstCaseError T ∈ Set.Icc (0 : ℝ) 1 := by
  let I : Box d := Channel.idChannel (Fin d)
  have hn : 0 ≤ channelError T I I := TC.diamond_nonneg _ _
  exact ⟨hn.trans (channelError_le_worstCase T I I),
    (simulationWorstCaseError_le_iff T 1).mpr (fun _ _ => TC.diamond_le_one _ _)⟩

/-- The same feasible caps as in the minimum definition, expressed using a supremum. -/
theorem simulationFeasible_iff_worstCase (ε : ℝ) :
    simulationFeasible d ε q ↔
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (T : Simulator d q N),
        simulationWorstCaseError T ≤ ε := by
  simp only [simulationFeasible, simulationWorstCaseError_le_iff]

/-- Achieved worst-case errors under the two separate caps. The auxiliary
total cap q is arbitrary, allowing different branches to stop at different times. -/
def separateBudgetErrors (d MA MB : ℕ) [NeZero d] : Set ℝ :=
  {e | ∃ (q : ℕ) (N : Type) (_ : Fintype N) (_ : DecidableEq N) (T : Simulator d q N),
    TC.boxCalls false T ≤ MA ∧ TC.boxCalls true T ≤ MB ∧ e = simulationWorstCaseError T}

/-- The optimal worst-case error in Theorem 3. -/
def simulationMinimaxError (d MA MB : ℕ) [NeZero d] : ℝ :=
  sInf (separateBudgetErrors d MA MB)

theorem separateBudgetErrors_nonempty (d MA MB : ℕ) [NeZero d] :
    (separateBudgetErrors d MA MB).Nonempty := by
  let T : Simulator d 0 Unit := .stop (Channel.idChannel (ControlTarget d))
  exact ⟨simulationWorstCaseError T, 0, Unit, inferInstance, inferInstance, T,
    Nat.zero_le MA, Nat.zero_le MB, rfl⟩

theorem separateBudgetErrors_bddBelow (d MA MB : ℕ) [NeZero d] :
    BddBelow (separateBudgetErrors d MA MB) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, N, _, _, T, _, _, rfl⟩
  exact (simulationWorstCaseError_mem_unitInterval T).1

theorem simulationMinimaxError_le (T : Simulator d q M)
    (hA : TC.boxCalls false T ≤ MA) (hB : TC.boxCalls true T ≤ MB) :
    simulationMinimaxError d MA MB ≤ simulationWorstCaseError T :=
  csInf_le (separateBudgetErrors_bddBelow d MA MB)
    ⟨q, M, inferInstance, inferInstance, T, hA, hB, rfl⟩

theorem le_simulationMinimaxError_iff (x : ℝ) :
    x ≤ simulationMinimaxError d MA MB ↔
      ∀ {k : ℕ} {N : Type} [Fintype N] [DecidableEq N] (T : Simulator d k N),
        TC.boxCalls false T ≤ MA → TC.boxCalls true T ≤ MB → x ≤ simulationWorstCaseError T := by
  constructor
  · intro h k N _ _ T hA hB
    exact h.trans (simulationMinimaxError_le T hA hB)
  · intro h
    apply le_csInf (separateBudgetErrors_nonempty d MA MB)
    rintro _ ⟨k, N, _, _, T, hA, hB, rfl⟩
    exact h T hA hB

/-- Theorem 3. Both constants are absolute and the optimizing operation is
the infimum of the worst-case half-diamond error over eligible circuits. -/
theorem simulationMinimaxError_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
        c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
          simulationMinimaxError d MA MB ∧
        simulationMinimaxError d MA MB ≤
          C * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  obtain ⟨c, hc, hlower⟩ := TC.separate_budgets_lower'
  obtain ⟨C, hupper⟩ := TC.separate_budgets_upper'
  refine ⟨c, max C 1, hc, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro d MA MB _ hd hMA hAB
  constructor
  · apply (le_simulationMinimaxError_iff _).mpr
    intro k N _ _ T hA hB
    obtain ⟨I, J, _, _, _, _, A, B, hK, hL, hbad⟩ := hlower d MA MB hd hMA hAB T hA hB
    exact hbad.trans ((simulation_all_channels_iff T (simulationWorstCaseError T)).mp
      (channelError_le_worstCase T) A B hK hL)
  · obtain ⟨k, N, _, _, T, hA, hB, hT⟩ := hupper d MA MB hd hMA hAB
    refine (simulationMinimaxError_le T hA hB).trans ?_
    have hW := (simulationWorstCaseError_le_iff T _).mpr ((simulation_all_channels_iff T _).mpr hT)
    refine hW.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (le_min zero_le_one (by positivity))

end
end Indefinite.V2
