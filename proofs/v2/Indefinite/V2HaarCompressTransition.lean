import Indefinite.V2HaarCompressT
import Indefinite.V2HaarCompressJoint
import Indefinite.V2HaarCompressTTests
import Indefinite.V2HaarCookT
import Indefinite.V2HaarHaarTransfer
import Indefinite.V2HaarResponseT

/-!
The phase circuit agrees with the real part of the input correlation under
the actual Haar law. The proof transfers a joint identity, keeping the
directions used by the phase circuit and by the input test identical.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

local instance tContinuousENorm {k L : ℕ} : ContinuousENorm (TCoeff k L) :=
  SeminormedAddGroup.toContinuousENorm

include hlam hc in
theorem integrable_inputTests :
    Integrable (kernelT k P.pattern HP.a)
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branchKernel (cookT (k := k)) P.pattern HP (length_bound P HP hc) hlam
    (continuous_cookT (k := k)) i₀


/-- Joint constraints for the seven compressed tests and the input test
can be transferred with the same sample. -/
theorem joint_mem_of_design (f : Draws k P.L → Coeff k P)
    (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)
    {T : Set (Coeff k P × TCoeff k P.L)} (hconv : Convex ℝ T) (hclosed : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      (designAvg des f, tOfWeight (Sampled.highWeightData P S HP des hk hlam hc)) ∈ T) :
    ((∫ x, f x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)), inputTests P HP.a i₀) ∈ T := by
  have ht : StronglyMeasurable (kernelT k P.pattern HP.a) :=
    stronglyMeasurable_branchKernel (cookT (k := k)) P.pattern HP.a (continuous_cookT (k := k))
  obtain ⟨C, hC⟩ := exists_branchKernel_bound (cookT (k := k)) P.pattern HP
    (length_bound P HP hc) hlam (continuous_cookT (k := k))
  refine integral_pair_mem_of_design i₀ f hf B hb (kernelT k P.pattern HP.a) ht C hC
    hconv hclosed ?_
  intro des
  exact (congrArg (fun t => (designAvg des f, t) ∈ T)
    (design_kernelT_eq_weight P S HP des hk hlam hc)).mpr (hd des)

theorem joint_mem {T : Set (Coeff k P × TCoeff k P.L)} (hconv : Convex ℝ T)
    (hclosed : IsClosed T)
    (hd : ∀ des : Design (TC.Dat k),
      let W := Sampled.highWeightData P S HP des hk hlam hc
      (Coeff.ofWeight W, tOfWeight W) ∈ T) :
    (tests P S HP.a i₀, inputTests P HP.a i₀) ∈ T := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP (length_bound P HP hc) hlam
  refine joint_mem_of_design P S HP hk hlam hc i₀ (kernel P S HP.a)
    (stronglyMeasurable_kernel P S HP.a) B hb hconv hclosed ?_
  intro des
  unfold designAvg
  rw [design_kernel_eq_weight P S HP des hk hlam hc]
  exact hd des

/-- A closed equality on the joint experiment passes to the Haar integrals.
Here f can be either choice of input tests at the second box. -/
theorem transition_eq_ET_of_design
    (f : Draws k P.L → Coeff k P) (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)
    (hd : ∀ des : Design (TC.Dat k), Coeff.transition S HP.p
        (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) • f (fun i => des.g (j i))) =
      (Sampled.highWeightData P S HP des hk hlam hc).ET.re) :
    Coeff.transition S HP.p (∫ x, f x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) =
      (ET P S HP.p (inputTests P HP.a i₀)).re := by
  obtain ⟨hconv, hclosed⟩ := transition_set P S HP.p
  exact joint_mem_of_design P S HP hk hlam hc i₀ f hf B hb hconv hclosed (fun des => hd des)

include hk hlam hc in
/-- Identification of the phase transition with the literal sampled input
correlation for the common two-list measurement. -/
theorem transition_eq_ET :
    Coeff.transition S HP.p (tests P S HP.a i₀) = (ET P S HP.p (inputTests P HP.a i₀)).re := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP (length_bound P HP hc) hlam
  refine transition_eq_ET_of_design P S HP hk hlam hc i₀ (kernel P S HP.a)
    (stronglyMeasurable_kernel P S HP.a) B hb ?_
  intro des
  rw [design_kernel_eq_weight P S HP des hk hlam hc]
  exact Coeff.transition_ofWeight _ HP.p_pos (lt_of_le_of_lt HP.p_le_half (by norm_num))

/-- The same input correlation applies to the transferred inverse at B.
The inserted operator is supported only on A slots. -/
theorem transition_eq_ET_of_transferred
    (f : Draws k P.L → Coeff k P) (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)
    (hd : ∀ des : Design (TC.Dat k),
        (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) • f (fun i => des.g (j i))) =
      Coeff.ofWeight (highWeightData P S HP des hk hlam hc)) :
    Coeff.transition S HP.p (∫ x, f x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) =
      (ET P S HP.p (inputTests P HP.a i₀)).re := by
  refine transition_eq_ET_of_design P S HP hk hlam hc i₀ f hf B hb ?_
  intro des
  rw [hd des, Coeff.transition_ofWeight _ HP.p_pos (lt_of_le_of_lt HP.p_le_half (by norm_num)),
    transferred_ET_eq_sampled P S HP des hk hlam hc]

end

end Indefinite.LApp.Haar
