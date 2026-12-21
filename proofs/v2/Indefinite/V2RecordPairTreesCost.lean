import Indefinite.V2RecordPairTrees
import Indefinite.V2RecordPairTreesMinimum

/-!
# Comparing the least budgets for two-device strategies

An adaptive tree determines a normalized pair law at its original call cap.
Once repeated block switches are realized by such trees, the least adaptive
budget lies between the two previously established minima.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.V2
noncomputable section

/-- The readout uses one tree and the same estimator for all fixed bases. -/
def PairSwitchTree.estimates {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (T : PairSwitchTree d M O q PUnit)
    (z : MetricChoice) (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (est : O → ℝ) : Prop :=
  ∀ U V : Basis d,
    2 / 3 ≤ ∑ o ∈ Finset.univ.filter (fun o => |est o - value z U V| ≤ η),
      ((T.channel (promiseDephasingChannel p hp U)
        (promiseDephasingChannel p hp V)).map 1 o o).re

/-- Feasibility counts the maximum number of calls on one branch. -/
def pairTreeFeasible (z : MetricChoice) (d : ℕ) (p η : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (q : ℕ) : Prop :=
  ∃ (M O : Type) (_ : Fintype M) (_ : DecidableEq M) (_ : Fintype O) (_ : DecidableEq O)
    (T : PairSwitchTree d M O q PUnit) (est : O → ℝ), T.estimates z p η hp est

/-- Passing to the multilinear extension preserves exactly the success predicate. -/
theorem PairSwitchTree.estimates_iff_toPairLaw {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] (T : PairSwitchTree d M O q PUnit)
    (z : MetricChoice) (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (est : O → ℝ) :
    T.estimates z p η hp est ↔ T.toPairLaw.estimates z p η est := by
  unfold PairSwitchTree.estimates PairLaw.estimates
  apply forall_congr'
  intro U
  apply forall_congr'
  intro V
  rw [← promiseDephasingChannel_map p hp U, ← promiseDephasingChannel_map p hp V]
  simp only [toPairLaw_out]

theorem pairTreeFeasible.to_pair {z : MetricChoice} {d q : ℕ} [NeZero d]
    {p η : ℝ} {hp : p ∈ Set.Icc (0 : ℝ) 1} (h : pairTreeFeasible z d p η hp q) :
    pairEstimationFeasible z d p η q := by
  obtain ⟨M, O, hM, dM, hO, dO, T, est, hest⟩ := h
  exact ⟨O, hO, T.toPairLaw, est, (T.estimates_iff_toPairLaw z p η hp est).mp hest⟩

/-- The original two extrema also bound the least adaptive budget when
repeated block trials are implemented without increasing their call count. -/
theorem two_device_adaptive_minima (z : MetricChoice) {d : ℕ} [NeZero d]
    {p η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hsep : separated z d η)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ q, blockEstimationFeasible z d p η q → pairTreeFeasible z d p η ⟨hp0.le, hp1⟩ q) :
    ∃ q qAdaptive qBlock : ℕ, IsLeast {k | pairEstimationFeasible z d p η k} q ∧
      IsLeast {k | pairTreeFeasible z d p η ⟨hp0.le, hp1⟩ k} qAdaptive ∧
      IsLeast {k | blockEstimationFeasible z d p η k} qBlock ∧
      1 / (3 * p) ≤ (q : ℝ) ∧ q ≤ qAdaptive ∧ qAdaptive ≤ qBlock ∧
      (qBlock : ℝ) ≤ pairEstimateUpperCost z η p := by
  classical
  obtain ⟨q, qBlock, hq, hB, hlo, _, hhi⟩ :=
    two_device_estimation_minima z hη0 hη1 hsep hp0 hp1
  have hex : ∃ k, pairTreeFeasible z d p η ⟨hp0.le, hp1⟩ k := ⟨qBlock, h qBlock hB.1⟩
  refine ⟨q, Nat.find hex, qBlock, hq, ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩,
    hB, hlo, hq.2 (Nat.find_spec hex).to_pair, Nat.find_min' hex (h qBlock hB.1), hhi⟩

/-- Corollary 20 with the ordinary adaptive lower bound and the order of
the three least query budgets under a call-preserving implementation. -/
theorem corollary20_adaptive_call_bounds (z : MetricChoice) {d : ℕ} [NeZero d]
    {p η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hsep : separated z d η)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ q, blockEstimationFeasible z d p η q → pairTreeFeasible z d p η ⟨hp0.le, hp1⟩ q) :
    OrdinaryEstimateTarget z ∧
    ∃ q qAdaptive qBlock : ℕ, IsLeast {k | pairEstimationFeasible z d p η k} q ∧
      IsLeast {k | pairTreeFeasible z d p η ⟨hp0.le, hp1⟩ k} qAdaptive ∧
      IsLeast {k | blockEstimationFeasible z d p η k} qBlock ∧
      1 / (3 * p) ≤ (q : ℝ) ∧ q ≤ qAdaptive ∧ qAdaptive ≤ qBlock ∧
      (qBlock : ℝ) ≤ pairEstimateUpperCost z η p :=
  ⟨ordinary_estimate_lower_bound z, two_device_adaptive_minima z hη0 hη1 hsep hp0 hp1 h⟩

end
end Indefinite.V2
