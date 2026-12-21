import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Trace

/-!
# Integration by parts for linear vector fields, with zero-extended weights

Tier C, upper bound.  Specification: upper-bound outline §5.2, module 13 (`UBLinearIBP`),
with the proof steps W5 (zero extension) and W6 (integration by parts for linear fields) of
§2.4, and the integrability template of W3; Tier C outline §5.5 (row `UBLinearIBP`),
issue P2 (= UB FLAG-2) and external result X15.

Paper: Appendix G.2 "Preparing the middle ports" (`sections/decoder.tex`, `sec:ub-ports`),
eq. `upper-ibp`: the tangent field `H − (Tr H)τ` has divergence `−(d² − 1) Tr H`, and the
paper integrates by parts on the trace-one slice of the positive cone, noting only that the
density times each function used vanishes at the boundary.

The formal route (FLAG-2) avoids integration by parts on a manifold with boundary.  It works
on the whole space `E ≅ ℝⁿ` (for the consumer, `E = EuclideanSpace ℝ (Fin d × Fin d)`, the
Hilbert–Schmidt coordinates of Hermitian matrices) with a *linear* vector field `L`, applied
to a function `φ = weight · G` that is extended by zero outside the open cone `Ω`.  This module
contains the ensemble-independent part; `UBWishartIBP` instantiates it.

## Main statements

* `integral_fderiv_linear_field` (W6): for `φ : E → ℂ` differentiable, with `φ`, `‖x‖ ‖φ x‖`
  and `‖x‖ ‖Dφ x‖` integrable, and `L : E →ₗ[ℝ] E`,
  `∫ Dφ(x)[L x] dμ = −(tr L) · ∫ φ dμ`.  Its coordinate form is `integral_coord_mul_fderiv`.
* `hasFDerivAt_zero_of_pow_bound`, `hasFDerivAt_zero_of_sq_bound`, `hasFDerivAt_zero_of_le_pow`
  (W5, step 3): a function that is `O(‖y − x₀‖ⁿ)`, `n ≥ 2`, near `x₀` — for instance
  `O(|h y|ⁿ)` with `h` differentiable at `x₀` and `h x₀ = 0`, such as `h = det` at a boundary
  point of the cone — has derivative `0` at `x₀`.
* `hasFDerivAt_of_zero_ext`, `differentiable_of_zero_ext`, `fderiv_of_zero_ext` (W5): a
  function vanishing off `Ω`, with derivative `φ' x` at the points of `Ω` and derivative `0` at
  the points of `closure Ω \ Ω`, has derivative `φ' x` everywhere if `φ' = 0` off `Ω`.
* `integral_linear_field_zero_ext`, `integral_linear_field_zero_ext_of_exp_bound` (W5 + W6): the
  form used by `UBWishartIBP`; all integrability and measurability side conditions follow from
  one pointwise bound `‖φ‖, ‖φ'‖ ≤ C (1 + ‖x‖)^p e^{−‖x‖}` on `Ω`.
* `integrable_poly_exp`, `integrable_of_le_poly_exp` (W3): `(1 + ‖x‖)^p e^{−‖x‖}` is integrable
  for every additive Haar measure, so is every measurable function bounded by a multiple of it.
* `aestronglyMeasurable_of_continuousOn_of_zero`: a function continuous on an open set and zero
  outside it is a.e. strongly measurable (measurability of zero-extended weights).
* `trace_smulRight_sub_smul_id`: the trace (divergence) of the field `x ↦ ℓ(x) a − c x`; the
  field `L_H` of `UBWishartIBP` has this form, with `ℓ = Tr ∘ ψ`, `a = ψ⁻¹ H`, `c = Tr H`.

All statements are for a finite-dimensional real normed space `E` and an additive Haar measure
`μ` on it; the final `example` checks that the consumer's setting
(`EuclideanSpace ℝ ι` with `volume`) is covered without extra work.
-/

namespace Indefinite
namespace UB

open MeasureTheory Filter Module
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Derivative `0` at points of high-order vanishing (W5, step 3) -/

section Vanishing

/-- If `‖φ y‖ ≤ C ‖y − x₀‖ⁿ` near `x₀` with `n ≥ 2`, then `φ` has derivative `0` at `x₀`
(and `φ x₀ = 0`).  Any real `C` is allowed. -/
theorem hasFDerivAt_zero_of_pow_bound {φ : E → V} {x₀ : E} {C : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ᶠ y in 𝓝 x₀, ‖φ y‖ ≤ C * ‖y - x₀‖ ^ n) :
    HasFDerivAt φ (0 : E →L[ℝ] V) x₀ := by
  have hn0 : n ≠ 0 := by omega
  have h0 : φ x₀ = 0 := by
    have h1 := h.self_of_nhds
    rw [sub_self, norm_zero, zero_pow hn0, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  have hO : φ =O[𝓝 x₀] fun y => ‖y - x₀‖ ^ n := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [h] with y hy
    rwa [norm_pow, norm_norm]
  refine HasFDerivAt.of_isLittleO ?_
  have h3 := hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub x₀ (by omega : 1 < n))
  simpa [h0] using h3

/-- The square case of `hasFDerivAt_zero_of_pow_bound` (UB plan, module 13).  The plan's
hypothesis `φ x₀ = 0` is dropped: it follows from the bound at `y = x₀`. -/
theorem hasFDerivAt_zero_of_sq_bound {φ : E → V} {x₀ : E} {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x₀, ‖φ y‖ ≤ C * ‖y - x₀‖ ^ 2) :
    HasFDerivAt φ (0 : E →L[ℝ] V) x₀ :=
  hasFDerivAt_zero_of_pow_bound le_rfl h

/-- If `‖φ y‖ ≤ C |h y|ⁿ` near `x₀`, with `n ≥ 2`, `h` differentiable at `x₀` and `h x₀ = 0`,
then `φ` has derivative `0` at `x₀`.  For `UBWishartIBP`: `h = detR`, `x₀` a boundary point of
the positive cone, `n = rexp d − K`. -/
theorem hasFDerivAt_zero_of_le_pow {φ : E → V} {h : E → ℝ} {x₀ : E} {C : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hh : DifferentiableAt ℝ h x₀) (hh0 : h x₀ = 0)
    (hφ : ∀ᶠ y in 𝓝 x₀, ‖φ y‖ ≤ C * |h y| ^ n) :
    HasFDerivAt φ (0 : E →L[ℝ] V) x₀ := by
  obtain ⟨K, hK⟩ := hh.hasFDerivAt.isBigO_sub.bound
  refine hasFDerivAt_zero_of_pow_bound (C := |C| * |K| ^ n) hn ?_
  filter_upwards [hφ, hK] with y hy hKy
  simp only [hh0, sub_zero, Real.norm_eq_abs] at hKy
  have h1 : |h y| ≤ |K| * ‖y - x₀‖ :=
    hKy.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
  have h2 : |h y| ^ n ≤ (|K| * ‖y - x₀‖) ^ n := pow_le_pow_left₀ (abs_nonneg _) h1 n
  calc ‖φ y‖ ≤ C * |h y| ^ n := hy
    _ ≤ |C| * |h y| ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (|K| * ‖y - x₀‖) ^ n := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = |C| * |K| ^ n * ‖y - x₀‖ ^ n := by ring

end Vanishing

/-! ### Zero extension (W5) -/

section ZeroExt

/-- A function vanishing off `Ω` has derivative `0` at every point outside `closure Ω`. -/
theorem hasFDerivAt_zero_of_notMem_closure {Ω : Set E} {φ : E → V}
    (hφ : ∀ x ∉ Ω, φ x = 0) {x : E} (hx : x ∉ closure Ω) :
    HasFDerivAt φ (0 : E →L[ℝ] V) x := by
  have h1 : φ =ᶠ[𝓝 x] fun _ => (0 : V) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact hφ y fun h => (Set.mem_compl_iff _ _).mp hy (subset_closure h)
  exact (hasFDerivAt_const (0 : V) x).congr_of_eventuallyEq h1

/-- **Zero extension** (W5).  Let `φ` vanish off `Ω`, have derivative `φ' x` at every
`x ∈ Ω`, and derivative `0` at every point of `closure Ω \ Ω` (for open `Ω` this is the
frontier; see `hasFDerivAt_zero_of_le_pow`).  If `φ' = 0` off `Ω`, then `φ` has derivative
`φ' x` at every `x`.  No openness of `Ω` and no measure-zero boundary is needed. -/
theorem hasFDerivAt_of_zero_ext {Ω : Set E} {φ : E → V} {φ' : E → E →L[ℝ] V}
    (hφ : ∀ x ∉ Ω, φ x = 0) (hφ' : ∀ x ∉ Ω, φ' x = 0)
    (hderiv : ∀ x ∈ Ω, HasFDerivAt φ (φ' x) x)
    (hfront : ∀ x ∈ closure Ω \ Ω, HasFDerivAt φ (0 : E →L[ℝ] V) x) (x : E) :
    HasFDerivAt φ (φ' x) x := by
  by_cases hx : x ∈ Ω
  · exact hderiv x hx
  rw [hφ' x hx]
  by_cases hc : x ∈ closure Ω
  · exact hfront x ⟨hc, hx⟩
  · exact hasFDerivAt_zero_of_notMem_closure hφ hc

theorem differentiable_of_zero_ext {Ω : Set E} {φ : E → V} {φ' : E → E →L[ℝ] V}
    (hφ : ∀ x ∉ Ω, φ x = 0) (hφ' : ∀ x ∉ Ω, φ' x = 0)
    (hderiv : ∀ x ∈ Ω, HasFDerivAt φ (φ' x) x)
    (hfront : ∀ x ∈ closure Ω \ Ω, HasFDerivAt φ (0 : E →L[ℝ] V) x) :
    Differentiable ℝ φ := fun x =>
  (hasFDerivAt_of_zero_ext hφ hφ' hderiv hfront x).differentiableAt

theorem fderiv_of_zero_ext {Ω : Set E} {φ : E → V} {φ' : E → E →L[ℝ] V}
    (hφ : ∀ x ∉ Ω, φ x = 0) (hφ' : ∀ x ∉ Ω, φ' x = 0)
    (hderiv : ∀ x ∈ Ω, HasFDerivAt φ (φ' x) x)
    (hfront : ∀ x ∈ closure Ω \ Ω, HasFDerivAt φ (0 : E →L[ℝ] V) x) :
    fderiv ℝ φ = φ' := funext fun x =>
  (hasFDerivAt_of_zero_ext hφ hφ' hderiv hfront x).fderiv

end ZeroExt

/-! ### Traces of linear fields -/

section Trace

/-- The trace (divergence) of the linear field `x ↦ ℓ(x) • a − c • x`. -/
theorem trace_smulRight_sub_smul_id [FiniteDimensional ℝ E] (ℓ : E →ₗ[ℝ] ℝ) (a : E) (c : ℝ) :
    LinearMap.trace ℝ E (ℓ.smulRight a - c • LinearMap.id) = ℓ a - c * (finrank ℝ E : ℝ) := by
  rw [map_sub, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id, smul_eq_mul]

end Trace

/-! ### Integrability (W3) and integration by parts (W6) -/

section Integration

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- A function continuous on an open set `Ω` and zero outside it is a.e. strongly measurable
(for every measure).  This is the measurability of a zero-extended weight times a function
continuous on the cone. -/
theorem aestronglyMeasurable_of_continuousOn_of_zero {W : Type*} [NormedAddCommGroup W]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → W} (hf : ContinuousOn f Ω)
    (h0 : ∀ x ∉ Ω, f x = 0) : AEStronglyMeasurable f μ := by
  have hfe : Ω.indicator f = f := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx f, h0 x hx]
  rw [← hfe]
  exact (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr
    (hf.aestronglyMeasurable hΩ.measurableSet)

variable [μ.IsAddHaarMeasure]

namespace UBLinearIBPAux

/-- `(1 + t)^p e^{−t} ≤ (p + k)! · e · (1 + t)^{−k}` for `t ≥ 0`: from
`(1 + t)^(p+k) ≤ (p + k)! e^{1+t}` (`Real.pow_div_factorial_le_exp`). -/
theorem poly_exp_le (p k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + t) ^ p * Real.exp (-t)‖ ≤
      ((p + k).factorial : ℝ) * Real.exp 1 * (1 + t) ^ (-((k : ℕ) : ℝ)) := by
  have ha : (0 : ℝ) < 1 + t := by linarith
  have hak : (0 : ℝ) < (1 + t) ^ k := pow_pos ha k
  have hfac : (0 : ℝ) < ((p + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ha.le p) (Real.exp_pos _).le),
    Real.rpow_neg ha.le, Real.rpow_natCast, le_mul_inv_iff₀ hak]
  have hkey := Real.pow_div_factorial_le_exp (x := 1 + t) ha.le (p + k)
  rw [div_le_iff₀ hfac] at hkey
  calc (1 + t) ^ p * Real.exp (-t) * (1 + t) ^ k
      = (1 + t) ^ (p + k) * Real.exp (-t) := by rw [pow_add]; ring
    _ ≤ (Real.exp (1 + t) * ((p + k).factorial : ℝ)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = ((p + k).factorial : ℝ) * Real.exp 1 * (Real.exp t * Real.exp (-t)) := by
        rw [Real.exp_add]; ring
    _ = ((p + k).factorial : ℝ) * Real.exp 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Integrability of `ℓ(x) · Dφ(x)[v]` from that of `‖x‖ ‖Dφ x‖` (no differentiability needed:
`x ↦ Dφ(x)[v]` is always measurable). -/
theorem integrable_coord_mul_fderiv {φ : E → ℂ} (ℓ : E →L[ℝ] ℝ) (v : E)
    (h₃ : Integrable (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) μ) :
    Integrable (fun x => ((ℓ x : ℝ) : ℂ) * fderiv ℝ φ x v) μ := by
  have hm : AEStronglyMeasurable (fun x => ((ℓ x : ℝ) : ℂ) * fderiv ℝ φ x v) μ :=
    (Complex.continuous_ofReal.comp ℓ.continuous).aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ φ v).aestronglyMeasurable
  refine (h₃.const_mul (‖ℓ‖ * ‖v‖)).mono' hm (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  calc ‖ℓ x‖ * ‖fderiv ℝ φ x v‖ ≤ (‖ℓ‖ * ‖x‖) * (‖fderiv ℝ φ x‖ * ‖v‖) :=
        mul_le_mul (ℓ.le_opNorm x) ((fderiv ℝ φ x).le_opNorm v) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖ℓ‖ * ‖v‖ * (‖x‖ * ‖fderiv ℝ φ x‖) := by ring

end UBLinearIBPAux

/-- **Integrability template** (W3; UB plan, module 13).  `(1 + ‖x‖)^p e^{−‖x‖}` is integrable
for every additive Haar measure, for every `p` (also when `E` is the zero space).

Proof sketch: put `n = finrank ℝ E` and `m = p + n + 1`.  By `Real.pow_div_factorial_le_exp`,
`(1 + t)^m ≤ m! e^{1+t}`, hence `(1 + t)^p e^{−t} ≤ e·m!·(1 + t)^{−(n+1)}` for `t ≥ 0`.  Conclude
with `integrable_one_add_norm` (`r = n + 1 > n`), `Integrable.const_mul` and
`Integrable.mono'` (the integrand is continuous). -/
theorem integrable_poly_exp (p : ℕ) :
    Integrable (fun x : E => (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) μ := by
  have hr : (finrank ℝ E : ℝ) < ((finrank ℝ E + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hc : Continuous (fun x : E => (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) := by fun_prop
  exact ((integrable_one_add_norm (μ := μ) hr).const_mul
    (((p + (finrank ℝ E + 1)).factorial : ℝ) * Real.exp 1)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x =>
      UBLinearIBPAux.poly_exp_le p (finrank ℝ E + 1) (norm_nonneg x))

/-- A measurable function bounded by `C (1 + ‖x‖)^p e^{−‖x‖}` is integrable. -/
theorem integrable_of_le_poly_exp {W : Type*} [NormedAddCommGroup W] {f : E → W}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (p : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) : Integrable f μ :=
  ((integrable_poly_exp (μ := μ) p).const_mul C).mono' hf
    (Eventually.of_forall fun x => (hbound x).trans_eq (mul_assoc _ _ _))

/-- **Integration by parts in one coordinate** (W6, step 2).  For a continuous linear functional
`ℓ` and a direction `v`: `∫ ℓ(x) · Dφ(x)[v] = −ℓ(v) · ∫ φ`.

Proof sketch: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` with `f x = (ℓ x : ℂ)`
(so `fderiv ℝ f x v = ℓ v`) and `g = φ`; both are differentiable everywhere.  Integrability:
`‖ℓ x‖ ≤ ‖ℓ‖ ‖x‖` and `‖fderiv ℝ φ x v‖ ≤ ‖fderiv ℝ φ x‖ ‖v‖`, with `h₁`, `h₂`, `h₃`;
measurability from the continuity of `φ` and `measurable_fderiv_apply_const`. -/
theorem integral_coord_mul_fderiv {φ : E → ℂ} (ℓ : E →L[ℝ] ℝ) (v : E)
    (hφ : Differentiable ℝ φ) (h₁ : Integrable φ μ)
    (h₂ : Integrable (fun x => ‖x‖ * ‖φ x‖) μ)
    (h₃ : Integrable (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) μ) :
    ∫ x, (ℓ x : ℂ) * fderiv ℝ φ x v ∂μ = -((ℓ v : ℝ) : ℂ) * ∫ x, φ x ∂μ := by
  have hfd : ∀ x, fderiv ℝ (ℓ : E → ℝ) x = ℓ := fun x => ℓ.fderiv
  have hfg : Integrable (fun x => ℓ x • φ x) μ := by
    refine (h₂.const_mul ‖ℓ‖).mono' (ℓ.continuous.smul hφ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    calc ‖ℓ x‖ * ‖φ x‖ ≤ (‖ℓ‖ * ‖x‖) * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right (ℓ.le_opNorm x) (norm_nonneg _)
      _ = ‖ℓ‖ * (‖x‖ * ‖φ x‖) := by ring
  have hf'g : Integrable (fun x => fderiv ℝ (ℓ : E → ℝ) x v • φ x) μ := by
    simp only [hfd]
    exact h₁.smul (ℓ v)
  have hfg' : Integrable (fun x => ℓ x • fderiv ℝ φ x v) μ :=
    (UBLinearIBPAux.integrable_coord_mul_fderiv ℓ v h₃).congr
      (Eventually.of_forall fun x => Complex.real_smul.symm)
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := (ℓ : E → ℝ))
    (g := φ) (v := v) hf'g hfg' hfg (fun x _ => ℓ.differentiableAt) (fun x _ => hφ x)
  calc ∫ x, (ℓ x : ℂ) * fderiv ℝ φ x v ∂μ = ∫ x, ℓ x • fderiv ℝ φ x v ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => Complex.real_smul.symm)
    _ = -∫ x, fderiv ℝ (ℓ : E → ℝ) x v • φ x ∂μ := key
    _ = -∫ x, ℓ v • φ x ∂μ := by simp only [hfd]
    _ = -((ℓ v : ℝ) : ℂ) * ∫ x, φ x ∂μ := by
        rw [integral_smul, Complex.real_smul, neg_mul]

/-- **Integration by parts for a linear vector field** (W6; UB plan, module 13).  For `φ : E → ℂ`
differentiable everywhere, with `φ`, `x ↦ ‖x‖ ‖φ x‖` and `x ↦ ‖x‖ ‖Dφ x‖` integrable, and any
linear map `L : E →ₗ[ℝ] E`: `∫ Dφ(x)[L x] dμ = −(tr L) · ∫ φ dμ`.

Proof sketch: take `b := Module.finBasis ℝ E` and the continuous coordinates
`ℓ k := LinearMap.toContinuousLinearMap (b.coord k ∘ₗ L)`.  Then `L x = ∑ k, ℓ k x • b k`, so
`Dφ(x)[L x] = ∑ k, (ℓ k x : ℂ) * Dφ(x)[b k]`.  Integrate termwise (`integral_finset_sum`; each
term is integrable as in `integral_coord_mul_fderiv`), apply `integral_coord_mul_fderiv`, and
use `∑ k, b.coord k (L (b k)) = trace L` (`LinearMap.trace_eq_matrix_trace ℝ b`,
`LinearMap.toMatrix_apply`). -/
theorem integral_fderiv_linear_field {φ : E → ℂ} (L : E →ₗ[ℝ] E) (hφ : Differentiable ℝ φ)
    (h₁ : Integrable φ μ) (h₂ : Integrable (fun x => ‖x‖ * ‖φ x‖) μ)
    (h₃ : Integrable (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) μ) :
    ∫ x, fderiv ℝ φ x (L x) ∂μ = -((LinearMap.trace ℝ E L : ℝ) : ℂ) * ∫ x, φ x ∂μ := by
  obtain ⟨b⟩ : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨Module.finBasis ℝ E⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank ℝ E) → E →L[ℝ] ℝ, ∀ k x, ℓ k x = b.repr (L x) k :=
    ⟨fun k => LinearMap.toContinuousLinearMap (b.coord k ∘ₗ L), fun _ _ => rfl⟩
  have hsum : ∀ x, fderiv ℝ φ x (L x) = ∑ k, ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k) := by
    intro x
    calc fderiv ℝ φ x (L x) = fderiv ℝ φ x (∑ k, b.repr (L x) k • b k) := by
          rw [b.sum_repr]
      _ = ∑ k, ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, Complex.real_smul, hℓ]
  have htrace : ∑ k, ℓ k (b k) = LinearMap.trace ℝ E L := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b L, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hℓ, Matrix.diag_apply, LinearMap.toMatrix_apply]
  calc ∫ x, fderiv ℝ φ x (L x) ∂μ
      = ∫ x, ∑ k, ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k) ∂μ :=
        integral_congr_ae (Eventually.of_forall hsum)
    _ = ∑ k, ∫ x, ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k) ∂μ :=
        integral_finsetSum _ fun k _ =>
          UBLinearIBPAux.integrable_coord_mul_fderiv (ℓ k) (b k) h₃
    _ = ∑ k, -((ℓ k (b k) : ℝ) : ℂ) * ∫ x, φ x ∂μ :=
        Finset.sum_congr rfl fun k _ => integral_coord_mul_fderiv (ℓ k) (b k) hφ h₁ h₂ h₃
    _ = -((∑ k, ℓ k (b k) : ℝ) : ℂ) * ∫ x, φ x ∂μ := by
        rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    _ = -((LinearMap.trace ℝ E L : ℝ) : ℂ) * ∫ x, φ x ∂μ := by rw [htrace]

/-- **Integration by parts for a zero-extended function** (W5 + W6).  The hypotheses are those
of `hasFDerivAt_of_zero_ext`, plus one dominating function `g` with `(1 + ‖x‖) g x`
integrable; measurability is automatic.  The derivative `φ'` is the classical one on `Ω` and
`0` elsewhere, so the left side is an integral over `Ω` in disguise. -/
theorem integral_linear_field_zero_ext {Ω : Set E} (L : E →ₗ[ℝ] E) {φ : E → ℂ}
    {φ' : E → E →L[ℝ] ℂ} (hφ : ∀ x ∉ Ω, φ x = 0) (hφ' : ∀ x ∉ Ω, φ' x = 0)
    (hderiv : ∀ x ∈ Ω, HasFDerivAt φ (φ' x) x)
    (hfront : ∀ x ∈ closure Ω \ Ω, HasFDerivAt φ (0 : E →L[ℝ] ℂ) x) {g : E → ℝ}
    (hg : Integrable (fun x => (1 + ‖x‖) * g x) μ)
    (hφg : ∀ x, ‖φ x‖ ≤ g x) (hφ'g : ∀ x, ‖φ' x‖ ≤ g x) :
    ∫ x, φ' x (L x) ∂μ = -((LinearMap.trace ℝ E L : ℝ) : ℂ) * ∫ x, φ x ∂μ := by
  have hD : Differentiable ℝ φ := differentiable_of_zero_ext hφ hφ' hderiv hfront
  have hF : fderiv ℝ φ = φ' := fderiv_of_zero_ext hφ hφ' hderiv hfront
  have hg0 : ∀ x, 0 ≤ g x := fun x => (norm_nonneg _).trans (hφg x)
  have hle : ∀ x : E, g x ≤ (1 + ‖x‖) * g x := fun x =>
    le_mul_of_one_le_left (hg0 x) (by linarith [norm_nonneg x])
  have hle' : ∀ x : E, ‖x‖ * g x ≤ (1 + ‖x‖) * g x := fun x =>
    mul_le_mul_of_nonneg_right (by linarith) (hg0 x)
  have h₁ : Integrable φ μ :=
    hg.mono' hD.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (hφg x).trans (hle x))
  have h₂ : Integrable (fun x => ‖x‖ * ‖φ x‖) μ := by
    refine hg.mono' (continuous_norm.mul hD.continuous.norm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    exact (mul_le_mul_of_nonneg_left (hφg x) (norm_nonneg x)).trans (hle' x)
  have h₃ : Integrable (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) μ := by
    refine hg.mono' (measurable_norm.mul (measurable_fderiv ℝ φ).norm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_norm, norm_norm, hF]
    exact (mul_le_mul_of_nonneg_left (hφ'g x) (norm_nonneg x)).trans (hle' x)
  rw [← hF]
  exact integral_fderiv_linear_field L hD h₁ h₂ h₃

/-- **Integration by parts for a zero-extended function, exponential-bound form** (the form
for `UBWishartIBP`): the bounds `‖φ x‖, ‖φ' x‖ ≤ C (1 + ‖x‖)^p e^{−‖x‖}` are needed only on
`Ω`. -/
theorem integral_linear_field_zero_ext_of_exp_bound {Ω : Set E} (L : E →ₗ[ℝ] E) {φ : E → ℂ}
    {φ' : E → E →L[ℝ] ℂ} (hφ : ∀ x ∉ Ω, φ x = 0) (hφ' : ∀ x ∉ Ω, φ' x = 0)
    (hderiv : ∀ x ∈ Ω, HasFDerivAt φ (φ' x) x)
    (hfront : ∀ x ∈ closure Ω \ Ω, HasFDerivAt φ (0 : E →L[ℝ] ℂ) x) {C : ℝ} {p : ℕ}
    (hφb : ∀ x ∈ Ω, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-‖x‖))
    (hφ'b : ∀ x ∈ Ω, ‖φ' x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) :
    ∫ x, φ' x (L x) ∂μ = -((LinearMap.trace ℝ E L : ℝ) : ℂ) * ∫ x, φ x ∂μ := by
  have hle : ∀ x : E, C * (1 + ‖x‖) ^ p * Real.exp (-‖x‖) ≤
      |C| * (1 + ‖x‖) ^ p * Real.exp (-‖x‖) := fun x =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
  have hint : Integrable
      (fun x : E => (1 + ‖x‖) * (|C| * (1 + ‖x‖) ^ p * Real.exp (-‖x‖))) μ := by
    refine ((integrable_poly_exp (μ := μ) (p + 1)).const_mul |C|).congr
      (ae_of_all _ fun x => ?_)
    show |C| * ((1 + ‖x‖) ^ (p + 1) * Real.exp (-‖x‖)) =
      (1 + ‖x‖) * (|C| * (1 + ‖x‖) ^ p * Real.exp (-‖x‖))
    ring
  refine integral_linear_field_zero_ext L hφ hφ' hderiv hfront hint (fun x => ?_) (fun x => ?_)
  · by_cases hx : x ∈ Ω
    · exact (hφb x hx).trans (hle x)
    · rw [hφ x hx, norm_zero]
      positivity
  · by_cases hx : x ∈ Ω
    · exact (hφ'b x hx).trans (hle x)
    · rw [hφ' x hx, norm_zero]
      positivity

end Integration

/-! ### The consumer's setting

`UBWishartIBP` works on `EuclideanSpace ℝ (Fin d × Fin d)` with `volume`; the instances used
above (`FiniteDimensional`, `BorelSpace`, `IsAddHaarMeasure volume`) are found automatically. -/

example {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ ι → ℂ}
    {φ' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℂ}
    (hφ : ∀ x ∉ Ω, φ x = 0) (hφ' : ∀ x ∉ Ω, φ' x = 0)
    (hderiv : ∀ x ∈ Ω, HasFDerivAt φ (φ' x) x)
    (hfront : ∀ x ∈ closure Ω \ Ω, HasFDerivAt φ (0 : EuclideanSpace ℝ ι →L[ℝ] ℂ) x) {C : ℝ} {p : ℕ}
    (hφb : ∀ x ∈ Ω, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-‖x‖))
    (hφ'b : ∀ x ∈ Ω, ‖φ' x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) :
    ∫ x, φ' x (L x) = -((LinearMap.trace ℝ _ L : ℝ) : ℂ) * ∫ x, φ x :=
  integral_linear_field_zero_ext_of_exp_bound L hφ hφ' hderiv hfront hφb hφ'b

end UB
end Indefinite
