import Indefinite.V2HaarTransfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
A joint closed convex constraint passes to a pair of compressed integrals
when it holds for the two tests evaluated on the same design.
-/

set_option autoImplicit false
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I E F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem integral_pair_mem_of_design (i₀ : ι)
    (f : (I → ι → ℂ) → E) (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)
    (g : (I → ι → ℂ) → F) (hg : StronglyMeasurable g) (C : ℝ)
    (hc : ∀ x, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖g x‖ ≤ C)
    {T : Set (E × F)} (hconv : Convex ℝ T) (hclosed : IsClosed T)
    (hd : ∀ des : Design ι, (designAvg des f, designAvg des g) ∈ T) :
    ((∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀)),
      (∫ x, g x ∂Measure.pi (fun _ : I => unitLaw i₀))) ∈ T := by
  rw [← integral_pair (integrable_unitLaw i₀ hf B hb) (integrable_unitLaw i₀ hg C hc)]
  refine integral_mem_of_design i₀ (fun x => (f x, g x)) (hf.prodMk hg) (max B C)
    (fun x hx => max_le_max (hb x hx) (hc x hx)) hconv hclosed ?_
  intro des
  have hpair : (∑ j : I → Fin des.K, (∏ i, des.w (j i)) •
      (f (fun i => des.g (j i)), g (fun i => des.g (j i)))) =
      (designAvg des f, designAvg des g) := by
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      designAvg]
  rw [hpair]
  exact hd des

end

end Indefinite.LApp.Haar
