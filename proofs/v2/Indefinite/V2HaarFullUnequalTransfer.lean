import Indefinite.V2HaarFullTransfer
import Indefinite.V2HaarUnequalCompress
import Indefinite.V2HaarUnequalContinuity

/-!
# Haar measurement on the long input list and the pooled output list

The shorter input list uses the inverse on earlier unsampled input wires.
The path tests act on the entire returned control space. All four Pauli
coefficients and all three output matrices use one common record.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT Filter
open scoped Matrix.Norms.Elementwise Topology

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)

/-- One mask, including the transferred inverse on the short list. -/
def cook (θ : ℝ) (b : Fin P.L → Bool) (y : Inputs k P.L) : Coeff k P :=
  Full.sandwich P S (rawRef b y.1) (rawOut P b y.1)
    (rawTests P S (Haar.Unequal.weights P.pattern θ b y))

/-- Sum over all masks before taking the expectation of the directions. -/
def kernel (θ a : ℝ) (x : Draws k P.L) : Coeff k P :=
  ∑ b : Fin P.L → Bool, cook P S θ b (inputs P.pattern a b x)

/-- The path-only tests under the joint Haar law. -/
def tests (i₀ : TC.Dat k) : Coeff k P :=
  ∫ x, kernel P S (cs.lam / HP.β) HP.a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)

theorem tests_eq (i₀ i₁ : TC.Dat k) : tests P S HP i₀ = tests P S HP i₁ := by
  unfold tests
  rw [unitLaw_eq i₀ i₁]

section Finite

variable (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
  (hc : P.CountLE HP.m HP.ℓ)

local notation "W₀" => LApp.highWeightData P S HP des hk hlam hc

private def branch (r : SampleSeq P.L des) : Coeff k P :=
  Full.sandwich P S (rawRef (mask des r) (dirs des r)) (rawOut P (mask des r) (dirs des r))
    (rawTests P S (recordWeights W₀ r))

private theorem branch_eq (r : SampleSeq P.L des) :
    Full.sandwich P S ((W₀).sampRefEnv r) ((W₀).sampOut r) (rawTests P S (recordWeights W₀ r)) =
      recMass des r • branch P S HP des hk hlam hc r := by
  unfold LC.WeightData.sampOut LC.WeightData.sampRefEnv
  rw [Haar.Unequal.sampled_env P S HP des hk hlam hc r,
    finiteOut_eq_mass P des r, finiteRef_eq_mass des r]
  exact Full.sandwich_scale (recMass_nonneg des r) _ _ _

private theorem branch_pickRec (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    branch P S HP des hk hlam hc (pickRec des b j) =
      cook P S (cs.lam / HP.β) b (inputs P.pattern HP.a b (fun i => des.g (j i))) := by
  unfold branch cook
  rw [mask_pickRec, rawRef_pickRec, rawOut_pickRec, Haar.Unequal.recordWeights_pickRec]
  rfl

/-- The finite design law of this very kernel is the path-only short-list construction. -/
theorem design_kernel_eq_weight :
    (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      kernel P S (cs.lam / HP.β) HP.a (fun i => des.g (j i))) = Full.ofWeight W₀ := by
  symm
  rw [Full.ofWeight_eq_records]
  trans ∑ r : SampleSeq P.L des, recMass des r • branch P S HP des hk hlam hc r
  · exact Finset.sum_congr rfl (fun r _ => branch_eq P S HP des hk hlam hc r)
  rw [sum_pickRec des]
  simp only [branch_pickRec, kernel]

end Finite

theorem continuous_cook (θ : ℝ) (b : Fin P.L → Bool) : Continuous (cook P S θ b) := by
  unfold cook
  exact Full.continuous_sandwich P S ((continuous_rawRef b).comp continuous_fst)
    ((continuous_rawOut P b).comp continuous_fst)
    ((continuous_rawTests P S).comp (Haar.Unequal.continuous_weights P.pattern θ b))

theorem stronglyMeasurable_kernel (θ a : ℝ) : StronglyMeasurable (kernel P S θ a) :=
  stronglyMeasurable_branchKernel (cook P S θ) P.pattern a (continuous_cook P S θ)

section Analytic

variable (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 8)

include hc hlam in
theorem exists_kernel_bound :
    ∃ B : ℝ, ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖kernel P S (cs.lam / HP.β) HP.a x‖ ≤ B :=
  exists_branchKernel_bound (cook P S (cs.lam / HP.β)) P.pattern HP (length_bound P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β))

include hc hlam in
theorem integrable_kernel (i₀ : TC.Dat k) :
    Integrable (kernel P S (cs.lam / HP.β) HP.a)
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branchKernel (cook P S (cs.lam / HP.β)) P.pattern HP (length_bound P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β)) i₀

include hc hlam in
theorem integrable_cook (i₀ : TC.Dat k) (b : Fin P.L → Bool) :
    Integrable (fun x => cook P S (cs.lam / HP.β) b (inputs P.pattern HP.a b x))
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branch (cook P S (cs.lam / HP.β)) P.pattern HP (length_bound P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β)) i₀ b

include hc hlam in
theorem tests_eq_sum (i₀ : TC.Dat k) :
    tests P S HP i₀ =
      ∑ b, ∫ x, cook P S (cs.lam / HP.β) b (inputs P.pattern HP.a b x)
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) :=
  integral_branchKernel_eq_sum (cook P S (cs.lam / HP.β)) P.pattern HP (length_bound P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β)) i₀

end Analytic

variable (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

/-- Genuine finite designs approximate the complete Haar test simultaneously in all coordinates. -/
theorem tests_design_tendsto :
    ∃ des : ℕ → Design (TC.Dat k), Tendsto
      (fun n => Full.ofWeight (LApp.highWeightData P S HP (des n) hk hlam hc))
      atTop (𝓝 (tests P S HP i₀)) := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP hc hlam
  obtain ⟨des, hd⟩ := exists_design_approx i₀
    (stronglyMeasurable_kernel P S (cs.lam / HP.β) HP.a) B hb
  refine ⟨des, hd.congr' (Eventually.of_forall fun n => ?_)⟩
  exact design_kernel_eq_weight P S HP (des n) hk hlam hc

theorem tests_mem_closed {T : Set (Coeff k P)} (hs : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      Full.ofWeight (LApp.highWeightData P S HP des hk hlam hc) ∈ T) :
    tests P S HP i₀ ∈ T := by
  obtain ⟨des, ht⟩ := tests_design_tendsto P S HP hk hlam hc i₀
  exact hs.mem_of_tendsto ht (Eventually.of_forall fun n => hd (des n))

theorem tests_mem_closure :
    tests P S HP i₀ ∈ closure (Set.range fun des : Design (TC.Dat k) =>
      Full.ofWeight (LApp.highWeightData P S HP des hk hlam hc)) :=
  tests_mem_closed P S HP hk hlam hc i₀ isClosed_closure
    (fun des => subset_closure ⟨des, rfl⟩)

theorem tests_mem_hull :
    tests P S HP i₀ ∈ closedConvexHull ℝ (Set.range fun des : Design (TC.Dat k) =>
      Full.ofWeight (LApp.highWeightData P S HP des hk hlam hc)) :=
  tests_mem_closed P S HP hk hlam hc i₀ isClosed_closedConvexHull
    (fun des => subset_closedConvexHull ⟨des, rfl⟩)

end

end Indefinite.LApp.Haar.Full.Unequal
