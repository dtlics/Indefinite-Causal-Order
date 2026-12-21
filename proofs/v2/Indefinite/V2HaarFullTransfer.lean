import Indefinite.V2HaarFullDefs
import Indefinite.V2HaarDeterministicTests

/-!
# Exact Haar transfer for the control-independent path projectors

Each complete record uses a single set of filters for the three observable
coefficients and the four derivative coefficients. The latter are unchanged
when the returned-control restriction is removed. The former are compressed
with a path projection on the target and identity on the returned control.
The joint finite design approximation therefore applies to all seven
coefficients at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT Filter

namespace Indefinite.LApp.Haar.Full

noncomputable section

section Records

open LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : TC.Sectors k D} {p : ℝ}

/-- The path-only coefficients expand over the original records, with no
selection on the returned control. -/
theorem ofWeight_eq_records (W : WeightData S p P) :
    ofWeight W =
      ∑ r, sandwich P S (W.sampRefEnv r) (W.sampOut r) (rawTests P S (recordWeights W r)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [ofWeight, Prod.fst_sum, sandwich]
    rw [WeightData.compressOut, Finset.mul_sum]
    rfl
  · simp only [ofWeight, Prod.snd_sum, Prod.fst_sum, sandwich]
    rw [WeightData.compressOut, Finset.mul_sum]
    rfl
  · simp only [ofWeight, Prod.snd_sum, Prod.fst_sum, sandwich]
    rw [WeightData.compressOut, Finset.mul_sum]
    rfl
  · simpa only [Prod.snd_sum, Coeff.ofWeight, ofWeight, sandwich, Haar.sandwich] using
      congrArg (fun x : Coeff k P => x.2.2.2) (Haar.ofWeight_eq_records W)

theorem sandwich_scale {u : ℝ} (hu : 0 ≤ u) (R : CMatrix (RefEnv2 P.L k))
    (O : CMatrix (OmegaOut2 P k)) (T : Coeff k P) :
    sandwich P S ((Real.sqrt u : ℂ) • R) ((Real.sqrt u : ℂ) • O) T =
      u • sandwich P S R O T := by
  simp only [sandwich, scale_pair hu, Matrix.mul_smul, Prod.smul_mk]
  rfl

end Records

section Finite

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
  (hc : P.CountLE HP.m HP.ℓ)

local notation "W₀" => Sampled.highWeightData P S HP des hk hlam hc

private def branch (r : SampleSeq P.L des) : Coeff k P :=
  sandwich P S (rawRef (mask des r) (dirs des r)) (rawOut P (mask des r) (dirs des r))
      (rawTests P S (recordWeights W₀ r))

private theorem branch_eq (r : SampleSeq P.L des) :
    sandwich P S ((W₀).sampRefEnv r) ((W₀).sampOut r) (rawTests P S (recordWeights W₀ r)) =
      recMass des r • branch P S HP des hk hlam hc r := by
  unfold LC.WeightData.sampOut LC.WeightData.sampRefEnv
  rw [sampled_env P S HP des hk hlam hc r, finiteOut_eq_mass P des r, finiteRef_eq_mass des r]
  exact sandwich_scale (recMass_nonneg des r) _ _ _

private theorem branch_pickRec (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    branch P S HP des hk hlam hc (pickRec des b j) =
      cook P S b (inputs P.pattern HP.a b (fun i => des.g (j i))) := by
  unfold branch cook
  rw [mask_pickRec, rawRef_pickRec, rawOut_pickRec, recordWeights_pickRec]
  rfl

/-- Averaging the compression kernel over independent finite design draws
gives exactly the actual sampled test operators for that design. -/
theorem design_kernel_eq_weight :
    (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      kernel P S HP.a (fun i => des.g (j i))) = ofWeight W₀ := by
  symm
  rw [ofWeight_eq_records]
  trans ∑ r : SampleSeq P.L des, recMass des r • branch P S HP des hk hlam hc r
  · exact Finset.sum_congr rfl (fun r _ => branch_eq P S HP des hk hlam hc r)
  rw [sum_pickRec des]
  simp only [branch_pickRec, kernel]

end Finite

section Continuity

open LC
variable {k D : ℕ} {X : Type*} [TopologicalSpace X]
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

theorem continuous_sandwich {R : X → CMatrix (RefEnv2 P.L k)}
    {O : X → CMatrix (OmegaOut2 P k)} {T : X → Coeff k P}
    (hr : Continuous R) (ho : Continuous O) (ht : Continuous T) :
    Continuous (fun x => sandwich P S (R x) (O x) (T x)) := by
  unfold sandwich
  refine Continuous.prodMk (continuous_const.mul (continuous_compress ho ht.fst))
    (Continuous.prodMk (continuous_const.mul (continuous_compress ho ht.snd.fst))
    (Continuous.prodMk (continuous_const.mul (continuous_compress ho ht.snd.snd.fst))
    (Haar.continuous_sandwich P S hr ho ht).snd.snd.snd))

/-- With the mask and protocol fixed the seven branch coefficients depend
continuously on the observed directions and already computed filters. -/
theorem continuous_cook (b : Fin P.L → Bool) : Continuous (cook P S b) := by
  unfold cook
  exact continuous_sandwich P S ((continuous_rawRef b).comp continuous_fst)
    ((continuous_rawOut P b).comp continuous_fst) ((continuous_rawTests P S).comp (continuous_weights b))

end Continuity

open scoped Matrix.Norms.Elementwise Topology
attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D)

/-- Measurability includes the reset at the filter threshold. -/
theorem stronglyMeasurable_kernel (a : ℝ) : StronglyMeasurable (kernel P S a) :=
  stronglyMeasurable_branchKernel (cook P S) P.pattern a (continuous_cook P S)

/-- Uniform boundedness of the joint kernel on normalized directions. -/
theorem exists_kernel_bound {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) :
    ∃ B : ℝ, ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖kernel P S HP.a x‖ ≤ B :=
  exists_branchKernel_bound (cook P S) P.pattern HP hL hlam (continuous_cook P S)

/-- All seven full coefficients are Bochner integrable. -/
theorem integrable_kernel {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) :
    Integrable (kernel P S HP.a) (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branchKernel (cook P S) P.pattern HP hL hlam (continuous_cook P S) i₀

/-- Every individual mask defines an integrable compressed test. -/
theorem integrable_cook {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) (b : Fin P.L → Bool) :
    Integrable (fun x => cook P S b (inputs P.pattern HP.a b x))
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branch (cook P S) P.pattern HP hL hlam (continuous_cook P S) i₀ b

/-- The compressed coefficients can equivalently be integrated separately on
each branch of the classical measurement and then summed over the mask. -/
theorem integral_kernel_eq_sum {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) :
    (∫ x, kernel P S HP.a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) =
      ∑ b, ∫ x, cook P S b (inputs P.pattern HP.a b x)
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) :=
  integral_branchKernel_eq_sum (cook P S) P.pattern HP hL hlam (continuous_cook P S) i₀

variable {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

include hlam hc in
theorem tests_integrable :
    Integrable (kernel P S HP.a) (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_kernel P S HP (length_bound P HP hc) hlam i₀

/-- The continuous test is the limit of the actual finite sampled tests. -/
theorem tests_design_tendsto :
    ∃ des : ℕ → Design (TC.Dat k), Tendsto
      (fun n => ofWeight (Sampled.highWeightData P S HP (des n) hk hlam hc))
      atTop (𝓝 (tests P S HP.a i₀)) := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP (length_bound P HP hc) hlam
  obtain ⟨des, hd⟩ := exists_design_approx i₀ (stronglyMeasurable_kernel P S HP.a) B hb
  refine ⟨des, hd.congr' (Eventually.of_forall fun n => ?_)⟩
  exact design_kernel_eq_weight P S HP (des n) hk hlam hc

/-- All closed constraints on the finite sampled tests pass to the exact
continuous measurement, even when the constraints are nonlinear. -/
theorem tests_mem_closed {T : Set (Coeff k P)} (hs : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      ofWeight (Sampled.highWeightData P S HP des hk hlam hc) ∈ T) :
    tests P S HP.a i₀ ∈ T := by
  obtain ⟨des, ht⟩ := tests_design_tendsto P S HP hk hlam hc i₀
  exact hs.mem_of_tendsto ht (Eventually.of_forall fun n => hd (des n))

/-- Membership in the closure of the finite realizations themselves. -/
theorem tests_mem_closure :
    tests P S HP.a i₀ ∈ closure (Set.range fun des : Design (TC.Dat k) =>
      ofWeight (Sampled.highWeightData P S HP des hk hlam hc)) :=
  tests_mem_closed P S HP hk hlam hc i₀ isClosed_closure
    (fun des => subset_closure ⟨des, rfl⟩)

/-- The closed convex hull formulation follows from the stronger closure result. -/
theorem tests_mem_hull :
    tests P S HP.a i₀ ∈ closedConvexHull ℝ (Set.range fun des : Design (TC.Dat k) =>
      ofWeight (Sampled.highWeightData P S HP des hk hlam hc)) :=
  tests_mem_closed P S HP hk hlam hc i₀ isClosed_closedConvexHull
    (fun des => subset_closedConvexHull ⟨des, rfl⟩)

end

end Indefinite.LApp.Haar.Full
