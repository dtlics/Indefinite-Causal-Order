import Indefinite.V2HaarFullUnequalTransfer

/-!
# Agreement on the marked observable with both control values retained

Changing the filter at the shorter list leaves the marked score and its full
variation intact. The G coefficient also agrees. The proof compares each mask
and record directly before applying the Haar integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

private def pick (k : ℕ) : Coeff k P →L[ℝ]
    CMatrix (LC.OmegaOut2 P k) × (LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)) ×
      (LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x.MW, x.BL, x.BGsum)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem pick_sandwich (R : CMatrix (LC.RefEnv2 P.L k)) (O : CMatrix (LC.OmegaOut2 P k))
    {X Y : Coeff k P} (hm : X.MW = Y.MW) (hw : X.BL = Y.BL) (hg : X.BGsum = Y.BGsum) :
    pick P k (sandwich P S R O X) = pick P k (sandwich P S R O Y) := by
  let F := fun (u : CMatrix (LC.OmegaOut2 P k)) (w g : LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)) =>
    (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (Full.ctrlBotProj S) * (Oᴴ * u * O),
      (fun H => Rᴴ * w H * R), (fun H => Rᴴ * g H * R))
  change F X.MW X.BL X.BGsum = F Y.MW Y.BL Y.BGsum
  rw [hm, hw, hg]

private theorem pick_cook (θ : ℝ) (b : Fin P.L → Bool) (y : Inputs k P.L) :
    pick P k (cook P S θ b y) = pick P k (Full.cook P S b y) := by
  let z := Haar.Unequal.weights P.pattern θ b y
  let z₀ := Haar.weights b y
  have hj (s : Fin P.L) (hs : P.pattern s = false) :
      Weights.jRef z s = Weights.jRef z₀ s := by
    simp only [Weights.jRef, z, z₀, Haar.Unequal.weights, hs, ↓reduceIte]
  have hm : mark P S z = mark P S z₀ := by
    unfold mark
    apply Finset.sum_congr rfl
    intro s hs
    rw [hj s (Finset.mem_filter.mp hs).2]
  have hw : (rawTests P S z).BL = (rawTests P S z₀).BL := by
    funext H
    dsimp only [Coeff.BL, Coeff.BGsum, rawTests]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rw [varW, varW, hj s hs]
    · rfl
  have hg : (rawTests P S z).BGsum = (rawTests P S z₀).BGsum := by
    funext H
    dsimp only [Coeff.BL, Coeff.BGsum, rawTests]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rw [varG, varG, hj s hs]
      rfl
    · rfl
  exact pick_sandwich P S (rawRef b y.1) (rawOut P b y.1)
    (X := rawTests P S z) (Y := rawTests P S z₀) hm hw hg

private theorem pick_kernel (θ a : ℝ) (x : Draws k P.L) :
    pick P k (kernel P S θ a x) = pick P k (Full.kernel P S a x) := by
  rw [kernel, Full.kernel, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ => pick_cook P S θ b _

private theorem pick_spec {X Y : Coeff k P} (he : pick P k X = pick P k Y) :
    X.MW = Y.MW ∧ X.BL = Y.BL ∧ X.BGsum = Y.BGsum := by
  change (X.MW, X.BL, X.BGsum) = (Y.MW, Y.BL, Y.BGsum) at he
  simpa only [Prod.mk.injEq] using he

/-- Exact equality of the unaffected observable and coefficients for every direction record. -/
theorem kernel_mark_agreement (θ a : ℝ) (x : Draws k P.L) :
    let X := kernel P S θ a x
    let Y := Full.kernel P S a x
    X.MW = Y.MW ∧ X.BL = Y.BL ∧ X.BGsum = Y.BGsum :=
  pick_spec P (pick_kernel P S θ a x)

private theorem pick_scores (p : ℝ) {X Y : Coeff k P} (he : pick P k X = pick P k Y) :
    Full.aStar S p X = Full.aStar S p Y ∧ Full.normW S p X = Full.normW S p Y ∧ X.DG S p = Y.DG S p := by
  obtain ⟨hm, hw, hg⟩ := pick_spec P he
  have hd : X.DW S p = Y.DW S p := by
    funext θ
    rw [Coeff.DW, Coeff.DW, hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [Full.aStar, Full.aStar, hm]
  · rw [Full.normW, Full.normW, hm, hd]
  · funext θ
    rw [Coeff.DG, Coeff.DG, hg]

/-- The marked score, W norm, and G derivative agree for the same sampled inputs. -/
theorem mark_agreement {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) (p : ℝ) :
    let X := tests P S HP i₀
    let Y := Full.tests P S HP.a i₀
    Full.aStar S p X = Full.aStar S p Y ∧ Full.normW S p X = Full.normW S p Y ∧ X.DG S p = Y.DG S p := by
  refine pick_scores P S p ?_
  refine ((pick P k).integral_comp_comm (integrable_kernel P S HP hc hlam i₀)).symm.trans ?_
  refine Eq.trans ?_ ((pick P k).integral_comp_comm (Full.tests_integrable P S HP hlam hc i₀))
  exact integral_congr_ae (Filter.Eventually.of_forall (pick_kernel P S _ _))

end

end Indefinite.LApp.Haar.Full.Unequal
