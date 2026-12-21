import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Continuous instruments on finite-dimensional Hilbert spaces

A continuous family of matrices with an integrable Gram matrix summing to
the identity defines a linear isometry into the space of square-integrable
record amplitudes. The finite branch label remains a coordinate of the
output vector. The continuous record is integrated in the ambient L² norm.
-/

set_option autoImplicit false
open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace Indefinite.LApp.Haar.Instrument

noncomputable section

variable {X B Ω : Type*} [Fintype B] [Fintype Ω]

/-- The amplitudes in all finite branches at a given continuous record. -/
def amplitudes (K : B → X → Matrix Ω Ω ℂ) (u : EuclideanSpace ℂ Ω) (x : X) :
    EuclideanSpace ℂ (B × Ω) :=
  WithLp.toLp 2 fun p => (K p.1 x *ᵥ u.ofLp) p.2

/-- Sum of all branch effects at this record. -/
def gram (K : B → X → Matrix Ω Ω ℂ) (x : X) : Matrix Ω Ω ℂ :=
  ∑ b, (K b x)ᴴ * K b x

/-- Matrix elements are continuous linear functions of the observable. -/
def element (u v : EuclideanSpace ℂ Ω) : Matrix Ω Ω ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
    map_add' := fun M N => by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }

theorem element_apply (u v : EuclideanSpace ℂ Ω) (M : Matrix Ω Ω ℂ) :
    element u v M = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := rfl

theorem inner_amplitudes (K : B → X → Matrix Ω Ω ℂ) (u v : EuclideanSpace ℂ Ω) (x : X) :
    ⟪amplitudes K u x, amplitudes K v x⟫_ℂ = element u v (gram K x) := by
  rw [amplitudes, amplitudes, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
    element_apply, gram, Matrix.sum_mulVec, dotProduct_sum]
  change (∑ z : B × Ω, star ((K z.1 x *ᵥ u.ofLp) z.2) * (K z.1 x *ᵥ v.ofLp) z.2) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rfl

omit [Fintype B] in
theorem continuous_amplitudes [TopologicalSpace X] (K : B → X → Matrix Ω Ω ℂ)
    (hc : ∀ b, Continuous (K b)) (u : EuclideanSpace ℂ Ω) :
    Continuous (amplitudes K u) := by
  refine (PiLp.continuous_toLp 2 (fun _ : B × Ω => ℂ)).comp ?_
  exact continuous_pi fun p =>
    (continuous_apply p.2).comp ((hc p.1).matrix_mulVec (continuous_const (y := u.ofLp)))

local instance matrixContinuousENorm : ContinuousENorm (Matrix Ω Ω ℂ) :=
  SeminormedAddGroup.toContinuousENorm

variable [MeasurableSpace X] (K : B → X → Matrix Ω Ω ℂ) (μ : Measure X)
  (hi : Integrable (gram K) μ)

include hi in
theorem integrable_inner_amplitudes (u v : EuclideanSpace ℂ Ω) :
    Integrable (fun x => ⟪amplitudes K u x, amplitudes K v x⟫_ℂ) μ := by
  simp_rw [inner_amplitudes]
  exact (element u v).integrable_comp hi

include hi in
theorem integral_inner_amplitudes [DecidableEq Ω] (h : (∫ x, gram K x ∂μ) = 1)
    (u v : EuclideanSpace ℂ Ω) :
    (∫ x, ⟪amplitudes K u x, amplitudes K v x⟫_ℂ ∂μ) = ⟪u, v⟫_ℂ := by
  simp_rw [inner_amplitudes]
  refine Eq.trans ((element u v).integral_comp_comm hi) ?_
  refine Eq.trans (congrArg (element u v) h) ?_
  rw [element_apply, Matrix.one_mulVec, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct]

include hi in
/-- Completeness at the operator level yields the Born normalization on any vector. -/
theorem integral_norm_sq [DecidableEq Ω] (h : (∫ x, gram K x ∂μ) = 1)
    (u : EuclideanSpace ℂ Ω) :
    (∫ x, ∑ b : B, ∑ i : Ω, ‖(K b x *ᵥ u.ofLp) i‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  have hpoint (x : X) : ∑ b : B, ∑ i : Ω, ‖(K b x *ᵥ u.ofLp) i‖ ^ 2 =
      RCLike.re ⟪amplitudes K u x, amplitudes K u x⟫_ℂ := by
    rw [inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rfl
  simp_rw [hpoint]
  rw [integral_re (integrable_inner_amplitudes K μ hi u u),
    integral_inner_amplitudes K μ hi h, inner_self_eq_norm_sq]

variable [TopologicalSpace X] [OpensMeasurableSpace X] (hc : ∀ b, Continuous (K b))

include hi hc in
theorem memLp_amplitudes (u : EuclideanSpace ℂ Ω) : MemLp (amplitudes K u) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_amplitudes K hc u).aestronglyMeasurable]
  have h := (integrable_inner_amplitudes K μ hi u u).re
  simpa only [inner_self_eq_norm_sq] using h

/-- The linear map into L² obtained by adjoining the sample record. -/
def toL2 (hi : Integrable (gram K) μ) (hc : ∀ b, Continuous (K b)) :
    EuclideanSpace ℂ Ω →ₗ[ℂ] Lp (EuclideanSpace ℂ (B × Ω)) 2 μ where
  toFun u := (memLp_amplitudes K μ hi hc u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x => ?_
    ext1 p
    change (K p.1 x *ᵥ (u.ofLp + v.ofLp)) p.2 =
      (K p.1 x *ᵥ u.ofLp) p.2 + (K p.1 x *ᵥ v.ofLp) p.2
    rw [Matrix.mulVec_add]
    rfl
  map_smul' c u := by
    change _ = c • (memLp_amplitudes K μ hi hc u).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x => ?_
    ext1 p
    change (K p.1 x *ᵥ (c • u.ofLp)) p.2 = c • (K p.1 x *ᵥ u.ofLp) p.2
    rw [Matrix.mulVec_smul]
    rfl

include hi hc in
theorem toL2_apply (u : EuclideanSpace ℂ Ω) :
    toL2 K μ hi hc u =ᵐ[μ] amplitudes K u :=
  (memLp_amplitudes K μ hi hc u).coeFn_toLp

variable [DecidableEq Ω]

/-- The isometry associated to the complete family of Kraus maps. -/
def isometry (hi : Integrable (gram K) μ) (hc : ∀ b, Continuous (K b))
    (h : (∫ x, gram K x ∂μ) = 1) :
    EuclideanSpace ℂ Ω →ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (B × Ω)) 2 μ :=
  (toL2 K μ hi hc).isometryOfInner fun u v => by
    rw [MeasureTheory.L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (integral_inner_amplitudes K μ hi h u v)
    filter_upwards [toL2_apply K μ hi hc u, toL2_apply K μ hi hc v] with x hu hv
    rw [hu, hv]

include hi hc in
theorem isometry_apply (h : (∫ x, gram K x ∂μ) = 1) (u : EuclideanSpace ℂ Ω) :
    isometry K μ hi hc h u =ᵐ[μ] amplitudes K u :=
  toL2_apply K μ hi hc u

end

end Indefinite.LApp.Haar.Instrument
