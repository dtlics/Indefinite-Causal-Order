import Indefinite.V2RecordPairTreesTrial
import Indefinite.V2RecordPairTreesCost

/-!
# Corollary 20 in the adaptive two-device block-switch model

The repeated experiment embeds with its original call cap. Every event
has the same probability before and after the implementation. The three
minima share bounds with constants independent of dimension and noise.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable ICO.SwitchExperiment

namespace Indefinite.V2
noncomputable section

/-- The sequential implementation preserves the whole classical outcome law
of the product experiment, for any two fixed channels. -/
theorem pairTrialTree_event {d : ℕ} [NeZero d] (m r : ℕ) (A B : Box d)
    (S : Finset (Fin r → Bool)) :
    (∑ ω ∈ S, (((pairTrialTree d m r).channel A B).map 1 ω ω).re) =
      ∑ ω ∈ S, ((blockSwitch_to_pairLaw d m r).out (fun _ => (A.map, B.map)) ω).re := by
  have h := (blockSwitch_to_pairLaw_prob_eq d m r A.kraus B.kraus
    (TC.kraus_complete_of_channel A) (TC.kraus_complete_of_channel B) S).1
  rw [← A.map_eq_ofKraus, ← B.map_eq_ofKraus] at h
  have hout : ((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out fun k =>
      Sum.elim (fun _ => A.map) (fun _ => B.map) k.2) =
      NoiseExtrasAux.tensorPi fun _ : Fin r => PairTrial.oneState m A B := by
    have he : (blockTrialProcess (n := Fin d) m).out
        (fun i => Sum.elim (fun _ => A.map) (fun _ => B.map) i) =
        PairTrial.oneState m A B := by
      rw [PairTrial.oneState, fullSwitchChannelSum_map, channelPow_map, channelPow_map]
      exact ProcessBoundAux.blockOut_apply m
        (fun i => Sum.elim (fun _ => A.map) (fun _ => B.map) i)
    change (NoiseExtrasAux.tensorPi fun _ : Fin r => (blockTrialProcess m).out
      (fun i => Sum.elim (fun _ => A.map) (fun _ => B.map) i)) = _
    rw [he]
  rw [h, hout, NoiseExtrasAux.trace_tensorPi_mul_eventEffect, Complex.re_sum]
  exact Finset.sum_congr rfl fun ω _ => congrArg Complex.re (pairTrialTree_out m r A B ω)

/-- One tree on the same budget works for every unknown pair of bases. -/
theorem blockEstimationFeasible.to_tree {z : MetricChoice} {d q : ℕ} [NeZero d]
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : blockEstimationFeasible z d p η q) : pairTreeFeasible z d p η hp q := by
  obtain ⟨m, r, est, rfl, hest⟩ := h
  rw [show 2 * r * m = (m + m) * r by ring]
  refine ⟨PUnit, Fin r → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    pairTrialTree d m r, est, ?_⟩
  intro U V
  rw [pairTrialTree_event, promiseDephasingChannel_map, promiseDephasingChannel_map]
  exact hest U V

/-- Corollary 20 for an arbitrary adaptive choice of switches and physical
device routes. The concrete upper bound also holds for independent trials.
The adaptive ordinary lower bound has a constant depending only on the
fixed accuracy and the selected metric. -/
theorem corollary20 (z : MetricChoice) :
    OrdinaryEstimateTarget z ∧
    ∀ (η : ℝ), 0 < η → η < 1 / 2 →
      ∀ (d : ℕ) [NeZero d], separated z d η →
        ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1),
          ∃ q qAdaptive qBlock : ℕ, IsLeast {k | pairEstimationFeasible z d p η k} q ∧
            IsLeast {k | pairTreeFeasible z d p η ⟨hp0.le, hp1⟩ k} qAdaptive ∧
            IsLeast {k | blockEstimationFeasible z d p η k} qBlock ∧
            1 / (3 * p) ≤ (q : ℝ) ∧ q ≤ qAdaptive ∧ qAdaptive ≤ qBlock ∧
            (qBlock : ℝ) ≤ pairEstimateUpperCost z η p := by
  refine ⟨ordinary_estimate_lower_bound z, ?_⟩
  intro η hη0 hη1 d _ hd p hp0 hp1
  exact two_device_adaptive_minima z hη0 hη1 hd hp0 hp1
    (fun _ h => h.to_tree ⟨hp0.le, hp1⟩)

end
end Indefinite.V2
