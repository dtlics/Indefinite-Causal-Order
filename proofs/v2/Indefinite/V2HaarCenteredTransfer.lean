import Indefinite.V2HaarCenteredCore
import Indefinite.V2HaarCenteredKernel
import Indefinite.V2HaarHaarTransfer

/-!
# Centering for the literal Haar slot coefficients

The continuous record includes all directions and a common mask. Use the
finite-design reduction on the joint vector of slot coefficients and tests,
before either norm is applied. The linear slot identities hold without any
accuracy assumption.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2400000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

attribute [local instance] coeffContinuousENorm slotsContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (des : Design (TC.Dat k)) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
  (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

local notation "W₀" => Sampled.highWeightData P S HP des hk hlam hc

private def branchSlotU (r : SampleSeq P.L des) : USlots k P.L := fun H t =>
  (rawRef (mask des r) (dirs des r))ᴴ * rawSlotU P (recordWeights W₀ r) H t *
    rawRef (mask des r) (dirs des r)

private theorem branchSlotU_eq (r : SampleSeq P.L des) :
    (fun H t => ((W₀).sampRefEnv r)ᴴ * rawSlotU P (recordWeights W₀ r) H t * (W₀).sampRefEnv r) =
      recMass des r • branchSlotU P S HP des hk hlam hc r := by
  funext H t
  unfold LC.WeightData.sampRefEnv
  rw [sampled_env P S HP des hk hlam hc r, finiteRef_eq_mass des r]
  exact scale_pair (recMass_nonneg des r) _ _

private theorem branchSlotU_pickRec (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    branchSlotU P S HP des hk hlam hc (pickRec des b j) =
      cookSlotU P b (inputs P.pattern HP.a b (fun i => des.g (j i))) := by
  funext H t
  unfold branchSlotU cookSlotU
  rw [mask_pickRec, rawRef_pickRec, recordWeights_pickRec]
  rfl

theorem design_kernelSlotU_eq_BU :
    (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      kernelSlotU P HP.a (fun i => des.g (j i))) = (W₀).BU := by
  symm
  rw [BU_eq_records]
  trans ∑ r : SampleSeq P.L des, recMass des r • branchSlotU P S HP des hk hlam hc r
  · exact Finset.sum_congr rfl (fun r _ => branchSlotU_eq P S HP des hk hlam hc r)
  rw [sum_pickRec des]
  simp only [branchSlotU_pickRec, kernelSlotU, branchKernel]

include hk hlam hc in
/-- The U coefficients obtained by integrating each slot satisfy all the
backward test conditions and recover the actual compressed observables. -/
theorem centeredU_tests :
    CenteredU S HP.p (tests P S HP.a i₀) (slotTests P HP.a i₀) := by
  let f := kernel P S HP.a
  let g := kernelSlotU (k := k) P HP.a
  let U := CenteredU.space P S HP.p
  have hL := length_bound P HP hc
  have hf : StronglyMeasurable f := stronglyMeasurable_kernel P S HP.a
  have hg : StronglyMeasurable g :=
    stronglyMeasurable_branchKernel (cookSlotU P) P.pattern HP.a (continuous_cookSlotU P)
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP hL hlam
  obtain ⟨C, hC⟩ := exists_branchKernel_bound (cookSlotU P) P.pattern HP hL hlam
    (continuous_cookSlotU P)
  have hpair : ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖(f x, g x)‖ ≤ max B C :=
    fun x hx => max_le_max (hb x hx) (hC x hx)
  have ht := integral_mem_of_design i₀ (fun x => (f x, g x)) (hf.prodMk hg) (max B C)
    hpair U.convex (CenteredU.closed P S HP.p)
  have hr := ht (fun d => by
    change CenteredU S HP.p (∑ j : Fin P.L × Bool → Fin d.K, (∏ i, d.w (j i)) •
      (f (fun i => d.g (j i)), g (fun i => d.g (j i)))).1
      (∑ j : Fin P.L × Bool → Fin d.K, (∏ i, d.w (j i)) •
      (f (fun i => d.g (j i)), g (fun i => d.g (j i)))).2
    simp only [f, g, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
    rw [design_kernel_eq_weight P S HP d hk hlam hc, design_kernelSlotU_eq_BU P S HP d hk hlam hc]
    exact CenteredU.finite _ (LC.highP_mem_Icc HP))
  rw [integral_pair (tests_integrable P S HP hlam hc i₀)
    (integrable_slotTests P HP hL hlam i₀)] at hr
  exact hr

end
end Indefinite.LApp.Haar
