import Indefinite.V2TwoDeviceEstimate

/-!
# Least budgets for two-device estimation

For each accuracy and noise rate, fix the readout before either unknown basis.
We compare all normalized multilinear pair laws with an explicit family of
repeated switches of two blocks. Each trial spends both block lengths.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment ICO.SwitchSampling

namespace Indefinite.V2
noncomputable section

/-- One estimator and one finite-output law work for every pair of bases. -/
def PairLaw.estimates {d q : ℕ} {O : Type} [Fintype O] (P : PairLaw d q O)
    (z : MetricChoice) (p η : ℝ) (est : O → ℝ) : Prop :=
  ∀ U V : Basis d, 2 / 3 ≤ ∑ o ∈ Finset.univ.filter (fun o => |est o - value z U V| ≤ η),
    (P.out (fun _ => (promiseDephasing p (U : CMatrix (Fin d)),
      promiseDephasing p (V : CMatrix (Fin d)))) o).re

/-- Feasible budgets in the class of all normalized pair laws. -/
def pairEstimationFeasible (z : MetricChoice) (d : ℕ) (p η : ℝ) (q : ℕ) : Prop :=
  ∃ (O : Type) (_ : Fintype O) (P : PairLaw d q O) (est : O → ℝ), P.estimates z p η est

/-- Feasible budgets for repetitions of a physical switch with equal block lengths. -/
def blockEstimationFeasible (z : MetricChoice) (d : ℕ) [NeZero d] (p η : ℝ) (q : ℕ) : Prop :=
  ∃ (m r : ℕ) (est : (Fin r → Bool) → ℝ),
    q = 2 * r * m ∧ (blockSwitch_to_pairLaw d m r).estimates z p η est

theorem blockEstimationFeasible.to_pair {z : MetricChoice} {d q : ℕ} [NeZero d] {p η : ℝ}
    (h : blockEstimationFeasible z d p η q) : pairEstimationFeasible z d p η q := by
  obtain ⟨m, r, est, rfl, hest⟩ := h
  exact ⟨Fin r → Bool, inferInstance, blockSwitch_to_pairLaw d m r, est, hest⟩

/-- The explicit physical budget bound for MED² and MED, respectively. -/
def pairEstimateUpperCost (z : MetricChoice) (η p : ℝ) : ℝ :=
  4 * (23 / (match z with | .squared => η ^ 2 | .root => η ^ 4) + 1) / p

/-- For the upper bound the actual law can be fixed to the switched-block experiment.
The proof uses its event equality for complete Kraus families. -/
theorem blockEstimationFeasible.witness (z : MetricChoice) {d : ℕ} [NeZero d]
    {p η : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) :
    ∃ (r : ℕ) (est : (Fin r → Bool) → ℝ),
      ((2 * r * blockLength p : ℕ) : ℝ) ≤
        pairEstimateUpperCost z η p ∧
      (blockSwitch_to_pairLaw d (blockLength p) r).estimates z p η est := by
  obtain ⟨r, Q, E, P, est, _, hcost, _, _, _, hphys⟩ :=
    switch_estimate_upper_bound (d := d) z hp0 hp1 hη
  refine ⟨r, est, hcost, ?_⟩
  intro U V
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  let K := promiseDephasingKraus p (U : CMatrix (Fin d))
  let L := promiseDephasingKraus p (V : CMatrix (Fin d))
  have hK := promiseDephasingKraus_complete hp U
  have hL := promiseDephasingKraus_complete hp V
  have hKU := ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d))
  have hLV := ofKraus_promiseDephasingKraus hp (V : CMatrix (Fin d))
  let S : Finset (Fin r → Bool) :=
    Finset.univ.filter fun ω => |est ω - value z U V| ≤ η
  have h := hphys U V K L hK hL hKU hLV
  obtain ⟨h₁, h₂⟩ := blockSwitch_to_pairLaw_prob_eq d (blockLength p) r K L hK hL S
  rw [← hKU, ← hLV, h₁, h₂]
  exact le_trans h.2 (le_of_eq h.1.symm)

/-- The least cap over pair laws is bounded below by the all-identity obstruction.
Even the least cap restricted to repeated block switches meets the upper bound. -/
theorem two_device_estimation_minima (z : MetricChoice) {d : ℕ} [NeZero d]
    {p η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hsep : separated z d η)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ q qBlock : ℕ, IsLeast {k | pairEstimationFeasible z d p η k} q ∧
      IsLeast {k | blockEstimationFeasible z d p η k} qBlock ∧
      1 / (3 * p) ≤ (q : ℝ) ∧ q ≤ qBlock ∧
      (qBlock : ℝ) ≤ pairEstimateUpperCost z η p := by
  classical
  obtain ⟨r, est, hcost, hest⟩ :=
    blockEstimationFeasible.witness (d := d) z hp0 hp1 hη0
  have hblock : blockEstimationFeasible z d p η (2 * r * blockLength p) :=
    ⟨blockLength p, r, est, rfl, hest⟩
  have hB : ∃ k, blockEstimationFeasible z d p η k := ⟨_, hblock⟩
  have hP : ∃ k, pairEstimationFeasible z d p η k := ⟨_, hblock.to_pair⟩
  refine ⟨Nat.find hP, Nat.find hB, ⟨Nat.find_spec hP, fun _ hk => Nat.find_min' hP hk⟩,
    ⟨Nat.find_spec hB, fun _ hk => Nat.find_min' hB hk⟩, ?_, ?_, ?_⟩
  · obtain ⟨O, hO, P, readout, hPest⟩ := Nat.find_spec hP
    exact pair_estimate_lower_bound z η hη0 hη1 d hsep p hp0 hp1 P readout hPest
  · exact Nat.find_min' hP (Nat.find_spec hB).to_pair
  · exact le_trans (Nat.cast_le.mpr (Nat.find_min' hB hblock)) hcost

/-- Corollary 20, including the universal adaptive ordinary lower bound.
The constant in the ordinary bound depends only on the metric and accuracy. -/
theorem corollary20_call_bounds (z : MetricChoice) :
    OrdinaryEstimateTarget z ∧
    ∀ (η : ℝ), 0 < η → η < 1 / 2 →
      ∀ (d : ℕ) [NeZero d], separated z d η →
        ∀ (p : ℝ), 0 < p → p ≤ 1 →
          ∃ q qBlock : ℕ, IsLeast {k | pairEstimationFeasible z d p η k} q ∧
            IsLeast {k | blockEstimationFeasible z d p η k} qBlock ∧
            1 / (3 * p) ≤ (q : ℝ) ∧ q ≤ qBlock ∧
            (qBlock : ℝ) ≤ pairEstimateUpperCost z η p :=
  ⟨ordinary_estimate_lower_bound z,
    fun _ hη0 hη1 _ _ hsep _ hp0 hp1 => two_device_estimation_minima z hη0 hη1 hsep hp0 hp1⟩

end
end Indefinite.V2
