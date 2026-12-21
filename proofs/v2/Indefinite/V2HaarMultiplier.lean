import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Outcome-wise operators on the sample space

A measurable family of bounded operators with an almost-everywhere uniform
bound acts pointwise on square-integrable sections. A finite family of
matrix-valued functions acts independently on each discrete branch.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Instrument

noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The hypotheses needed for pointwise application to define an operator on L². -/
structure Admissible (μ : Measure X) (F : X → E →L[ℂ] E) : Prop where
  meas : AEStronglyMeasurable F μ
  bound : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C

namespace Admissible

variable {μ : Measure X} {F : X → E →L[ℂ] E} (hF : Admissible μ F)

include hF in
theorem memLp (f : Lp E 2 μ) : MemLp (fun x => F x (f x)) 2 μ := by
  obtain ⟨C, hC⟩ := hF.bound
  have hc : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((Lp.memLp f).norm.const_mul C).mono'
    (hc.comp_aestronglyMeasurable (hF.meas.prodMk (Lp.aestronglyMeasurable f))) ?_
  filter_upwards [hC] with x hx
  exact ((F x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg (f x)))

/-- The operator induced by the measurable family F. -/
noncomputable def multiplier : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (hF.memLp f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hF.memLp (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hF.memLp f).toLp _) ((hF.memLp g).toLp _),
          (hF.memLp f).coeFn_toLp, (hF.memLp g).coeFn_toLp,
          Lp.coeFn_add f g] with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₂ h₅ ⊢
        rw [h₁, h₂, h₃, h₄, h₅, map_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hF.memLp (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hF.memLp f).toLp _),
          (hF.memLp f).coeFn_toLp, Lp.coeFn_smul c f] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, Pi.smul_apply] at h₂ h₄ ⊢
        rw [h₁, h₂, h₃, h₄, map_smul] }
    hF.bound.choose
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hF.memLp f).coeFn_toLp, hF.bound.choose_spec] with x hx hC
      rw [hx]
      exact ((F x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))

theorem multiplier_apply (f : Lp E 2 μ) :
    (hF.multiplier f : X → E) =ᵐ[μ] fun x => F x (f x) :=
  (hF.memLp f).coeFn_toLp

end Admissible

variable {B Ω : Type*} [Fintype B] [Fintype Ω]

/-- Apply one matrix independently in each discrete branch. -/
private noncomputable def branchMap (A : B → Matrix Ω Ω ℂ) :
    EuclideanSpace ℂ (B × Ω) →ₗ[ℂ] EuclideanSpace ℂ (B × Ω) where
  toFun u := WithLp.toLp 2 (fun p => (A p.1 *ᵥ fun i => u (p.1, i)) p.2)
  map_add' u v := by
    ext p
    change (A p.1 *ᵥ ((fun i => u (p.1, i)) + (fun i => v (p.1, i)))) p.2 = _
    rw [Matrix.mulVec_add]
    rfl
  map_smul' c u := by
    ext p
    change (A p.1 *ᵥ (c • fun i => u (p.1, i))) p.2 = _
    rw [Matrix.mulVec_smul]
    rfl

/-- The block diagonal operator depends continuously and linearly on the branch matrices. -/
noncomputable def blocks : (B → Matrix Ω Ω ℂ) →L[ℂ]
    (EuclideanSpace ℂ (B × Ω) →L[ℂ] EuclideanSpace ℂ (B × Ω)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (branchMap A).toContinuousLinearMap
    map_add' := fun A C => by
      ext u p
      change ((A p.1 + C p.1) *ᵥ fun i => u (p.1, i)) p.2 = _
      rw [Matrix.add_mulVec]
      rfl
    map_smul' := fun c A => by
      ext u p
      change ((c • A p.1) *ᵥ fun i => u (p.1, i)) p.2 = _
      rw [Matrix.smul_mulVec]
      rfl }

theorem blocks_apply (A : B → Matrix Ω Ω ℂ) (u : EuclideanSpace ℂ (B × Ω)) :
    blocks A u = WithLp.toLp 2 (fun p => (A p.1 *ᵥ fun i => u (p.1, i)) p.2) := rfl

end

end Indefinite.LApp.Haar.Instrument
