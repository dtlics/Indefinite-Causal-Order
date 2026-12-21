import Indefinite.LCResponseA

/-!
# Integration by parts and eq. `(response)` (`LCResponse`)

The abstract setting `ResponseSetting` of claims C8–C11 and the pointwise identities C8–C9 are in
`LCResponseA` (imported; consumers import `Indefinite.LCResponse` only).  This module adds the
root mean square norm `L2`, the integration by parts C10 along the variations, and eq.
`(response)` (C11).

**Paper.** Section 3, `sec:causal`, eq. `(response)`: with `w = w_+ + w_-` split by `X_h X_{h'}`
and `‖w_-‖ ≤ √ε`, Haar invariance moves the derivative from `w_-` to `w_+`,
`E⟨w_+|Z_{h'} B_H ∂_H w_-⟩ = −E⟨∂_H w_+|Z_{h'} B_H w_-⟩`, and Cauchy–Schwarz gives
`|E⟨v|Z_{h'}𝒟v⟩ − i E⟨w|ΣM|w⟩| ≤ 2√ε ‖𝒟w‖₂ ≤ 2√ε (‖𝒟v‖₂ + ‖Mw‖₂)`.  Appendix B,
`app:variation` (claim C22): the same proof for any Haar derivatives with Hermitian coefficients
independent of the differentiated gates, in either order.  When the circuit term vanishes (C13)
this is eq. `(backward)`.

**Plan.** Tier C outline 5.2 (row `LCResponse`: `ResponseSetting`,
`response_identity`, `ibp`, `response_bound`) and R12; lower-bound outline 1.C C10, C11 and
C22, 2.B (paragraph "C8–C11 (response; `LCResponse`)", steps 4–5) and 5.3 (`LCResponse`).
Consumers:
* `LCBackward` (C13) builds a `ResponseSetting` from a protocol and a family (`Ω` the purified
  output space, `v` the final history, `C` the correction, `B α θ` the lifted coefficients),
  proves `circuit_term_zero`, and gets `backward_bound` from `response_bound_of_circuit_zero`;
* `LCPhase` ([H20]) and `LCOrders` use `response_bound` with a nonzero circuit term;
* `LAppMarkW` ([H19]), `LCWeights` and `TCInterfaces` state norms with `L2`.

## Conventions

* `L2 μ f = √(∫ ∑_i ‖f θ i‖² dμ)` is the root mean square norm `‖f‖₂` of the paper (the plan's
  `L2 f`), for `f : Θ → Ω → ℂ` with `Ω` finite; the Euclidean norm of a vector is written as a
  sum of squares (`‖x‖` would be the sup norm; see `TCOpNormA`).
* `E f` is `∫ θ, f θ ∂S.μ`.  The analytic statements assume a compact parameter space with an
  opens-measurable σ-algebra (`[CompactSpace Θ] [OpensMeasurableSpace Θ]`), as `LCHaar` does:
  every integrand is continuous, hence integrable (`integrable_compact_of_continuous`).
* The hypothesis `‖w_-(θ)‖² ≤ ε` of C11 (from C7) is `∑ i, ‖(S.Pminus *ᵥ S.w θ) i‖ ^ 2 ≤ ε` for
  every `θ`.

## Main statements

* `L2` and its calculus: `L2_nonneg`, `L2_sq`, `L2_congr`, `L2_mono`, `L2_smul`,
  `L2_le_of_forall_le`, `L2_add_le` (Minkowski), `L2_sum_le`;
* `ResponseSetting.ibp` (C10): `E⟨w_+|Z_{h'} B_α ∂_α w_-⟩ = −E⟨∂_α w_+|Z_{h'} B_α w_-⟩`;
* `ResponseSetting.L2_Dw_le`: `‖𝒟w‖₂ ≤ ‖𝒟v‖₂ + ‖Mw‖₂`;
* `ResponseSetting.response_bound_Dw` and `ResponseSetting.response_bound` (C11 = eq.
  `(response)`);
* `ResponseSetting.response_bound_of_circuit_zero`: the abstract form of eq. `(backward)`.

## Proof routes

* `L2_smul`.  `‖c • x‖ = ‖c‖ ‖x‖` entrywise (`Pi.smul_apply`, `norm_mul`, `mul_pow`,
  `Finset.mul_sum`), `integral_const_mul`, then `Real.sqrt_mul (sq_nonneg _)`,
  `Real.sqrt_sq (norm_nonneg c)`.
* `L2_le_of_forall_le`.  If the integrand is integrable, `integral_mono` against the constant
  `c ^ 2` (`integral_const`, `probReal_univ` / `measureReal_univ_eq_one`); otherwise the
  integral is `0` (`integral_undef`).  Finish with `Real.sqrt_le_sqrt` and `Real.sqrt_sq hc`.
* `L2_add_le` (Minkowski).  Pointwise, `√(∑‖f+g‖²) ≤ a + b` with `a = √(∑‖f‖²)` and
  `b = √(∑‖g‖²)` (Euclidean triangle inequality: `WithLp.toLp 2`, `norm_add_le`,
  `EuclideanSpace.norm_eq`).  Then `∫ (a + b)² = ∫ a² + 2 ∫ a b + ∫ b² ≤ (L2 f + L2 g)²` by
  Cauchy–Schwarz (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`, or
  `inner_mul_le_norm_mul_norm` in `L²`); every integrand is continuous on a compact space, hence
  integrable (`integrable_compact_of_continuous`).  Conclude with `Real.sqrt_le_sqrt` and
  `Real.sqrt_sq`.
* `L2_sum_le`.  `Finset.induction_on` (after `classical`), with `L2_add_le` and
  `continuous_finsetSum` for the continuity of the partial sums.
* `ibp`.  Let `F θ = ⟨P₊ w θ|(Zh' * B α θ) P₋ w θ⟩` and let `G θ` be the sum of the two
  integrands, `⟨P₊ dw α θ|(Zh' * B α θ) P₋ w θ⟩ + ⟨P₊ w θ|(Zh' * B α θ) P₋ dw α θ⟩`.  `F` and
  `G` are continuous (`continuous_w`, `continuous_dw`, `continuous_B`), so they are integrable
  (`integrable_compact_of_continuous`).  By `B_flow`,
  `F (flow α t θ) = ⟨P₊ w(flow α t θ)|(Zh' * B α θ) P₋ w(flow α t θ)⟩`, so `hasDerivAt_w_at`
  and the product rule (`HasDerivAt.star`, `HasDerivAt.mul`, `HasDerivAt.const_mul`,
  `HasDerivAt.fun_sum` over the entries of `mulVec` and `dotProduct`) give
  `HasDerivAt (fun t => F (flow α t θ)) (G (flow α z θ)) z` (rewrite `B α θ` back with
  `B_flow`).  The map `(z, θ) ↦ G (flow α z θ)` is continuous (`continuous_flow`).
  `integral_deriv_flow_eq_zero` (`LCHaar`, with `φ = S.flow α`, `hφ = S.flow_mp α`) gives
  `∫ G (flow α 0 θ) = 0`; finish with `flow_zero`, `integral_add` and
  `eq_neg_of_add_eq_zero_left`.
* `L2_Dw_le`.  By `Dw_eq`, `Dw θ = (C θ)ᴴ *ᵥ Dv θ + (-I) • (Zh *ᵥ (Mtest θ *ᵥ w θ))`
  (`sub_eq_add_neg`, `neg_smul`, `mulVec_mulVec`).  Apply `L2_add_le` (continuity:
  `continuous_C`, `continuous_Dv`, `continuous_Mtest_mulVec_w`), then `L2_congr` with
  `sum_normSq_conjTranspose_C_mulVec`, and `L2_smul` (`‖-I‖ = 1`) with `L2_congr` and
  `sum_normSq_Zh_mulVec`.
* `response_bound_Dw`.  Integrate `response_split` (`integral_sub`, `integral_const_mul`;
  integrability by continuity) and `cross_only`.  Expand
  `Pminus *ᵥ Dw θ = ∑ α, B α θ *ᵥ (Pminus *ᵥ dw α θ)` (`B_comm_Pminus`, `Matrix.mulVec_sum`)
  and apply `ibp` for each `α` (`integral_finset_sum`).  Then
  `(Zh' * B α θ)ᴴ = Zh' * B α θ` (`B_isHermitian`, `Zh'_isHermitian`, `B_comm_Zh'`) and
  `B_comm_Pplus` regroup the sum into
  `E⟨w|Zh' 𝒟w⟩ = E⟨w₋|Zh' P₊ 𝒟w⟩ − E⟨Zh' P₊ 𝒟w|w₋⟩` with `w₋ = Pminus *ᵥ w`.  Pointwise
  Cauchy–Schwarz (`norm_inner_le_norm` in `EuclideanSpace`, or `Finset.inner_mul_le_norm_mul_norm`
  with `Finset.sum_mul_sq_le_sq_mul_sq`), `sum_normSq_Zh'_mulVec`, `sum_normSq_Pplus_mulVec_le`
  and `‖w₋‖ ≤ √ε` (from `hε`, `Real.sqrt_le_sqrt`) bound the integrand by `2 √ε ‖𝒟w θ‖`
  (`norm_integral_le_integral_norm`, `integral_mono`).  For a probability measure,
  `∫ ‖𝒟w‖ ≤ √(∫ ‖𝒟w‖²)` (Cauchy–Schwarz against the constant `1`, or Jensen).
* `response_bound` and `response_bound_of_circuit_zero` are proved below.

Private helpers, if any, go in the namespace `Indefinite.LC.LCResponseAux`.
-/

set_option autoImplicit false

open MeasureTheory Matrix

namespace Indefinite.LC

noncomputable section

/-! ### Generic helpers: continuity, Cauchy–Schwarz, derivatives of inner products -/

namespace LCResponseAux

section Generic

variable {Θ Ω : Type*} [TopologicalSpace Θ] [Fintype Ω]

/-- The squared Euclidean norm of a continuous vector function is continuous. -/
theorem continuous_sum_normSq {f : Θ → Ω → ℂ} (hf : Continuous f) :
    Continuous fun θ => ∑ i, ‖f θ i‖ ^ 2 :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).norm.pow 2

/-- Pointwise Cauchy–Schwarz: `|⟨u|y⟩| ≤ ‖u‖ ‖y‖`. -/
theorem norm_star_dotProduct_le (u y : Ω → ℂ) :
    ‖star u ⬝ᵥ y‖ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  calc ‖star u ⬝ᵥ y‖ = ‖∑ i, star (u i) * y i‖ := rfl
    _ ≤ ∑ i, ‖star (u i) * y i‖ := norm_sum_le _ _
    _ = ∑ i, ‖u i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Entrywise derivative of `A *ᵥ p t`. -/
theorem hasDerivAt_mulVec_apply {p : ℝ → Ω → ℂ} {p' : Ω → ℂ} {z : ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (p' i) z) (A : Matrix Ω Ω ℂ) (i : Ω) :
    HasDerivAt (fun t => (A *ᵥ p t) i) ((A *ᵥ p') i) z := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hp j).const_mul (A i j)

/-- Product rule for the inner product `⟨p t|q t⟩`. -/
theorem hasDerivAt_star_dotProduct {p q : ℝ → Ω → ℂ} {p' q' : Ω → ℂ} {z : ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (p' i) z)
    (hq : ∀ i, HasDerivAt (fun t => q t i) (q' i) z) :
    HasDerivAt (fun t => star (p t) ⬝ᵥ q t) (star p' ⬝ᵥ q z + star (p z) ⬝ᵥ q') z := by
  have h : HasDerivAt (fun t => ∑ i, star (p t i) * q t i)
      (∑ i, (star (p' i) * q z i + star (p z i) * q' i)) z :=
    HasDerivAt.fun_sum fun i _ => ((hp i).star).fun_mul (hq i)
  have e : star p' ⬝ᵥ q z + star (p z) ⬝ᵥ q' =
      ∑ i, (star (p' i) * q z i + star (p z i) * q' i) := by
    simp only [dotProduct, Pi.star_apply, Finset.sum_add_distrib]
  rw [e]
  exact h

/-- Product rule for `⟨A p t|M Q p t⟩`. -/
theorem hasDerivAt_bilin {p : ℝ → Ω → ℂ} {p' : Ω → ℂ} {z : ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (p' i) z) (A M Q : Matrix Ω Ω ℂ) :
    HasDerivAt (fun t => star (A *ᵥ p t) ⬝ᵥ (M *ᵥ (Q *ᵥ p t)))
      (star (A *ᵥ p') ⬝ᵥ (M *ᵥ (Q *ᵥ p z)) + star (A *ᵥ p z) ⬝ᵥ (M *ᵥ (Q *ᵥ p'))) z := by
  have h1 : ∀ i, HasDerivAt (fun t => (A *ᵥ p t) i) ((A *ᵥ p') i) z :=
    hasDerivAt_mulVec_apply hp A
  have h2 : ∀ i, HasDerivAt (fun t => (M *ᵥ (Q *ᵥ p t)) i) ((M *ᵥ (Q *ᵥ p')) i) z := by
    have h3 : ∀ i, HasDerivAt (fun t => ((M * Q) *ᵥ p t) i) (((M * Q) *ᵥ p') i) z :=
      hasDerivAt_mulVec_apply hp (M * Q)
    simpa only [Matrix.mulVec_mulVec] using h3
  exact hasDerivAt_star_dotProduct h1 h2

end Generic

section Integrals

variable {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ]

/-- Linearity of the integral for three continuous real functions. -/
theorem integral_add_mul_add (μ : Measure Θ) [IsFiniteMeasure μ] {u v w : Θ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (c : ℝ) :
    ∫ θ, (u θ + c * v θ + w θ) ∂μ = ∫ θ, u θ ∂μ + c * ∫ θ, v θ ∂μ + ∫ θ, w θ ∂μ := by
  have hcv : Continuous fun θ => c * v θ := (continuous_const (y := c)).mul hv
  have huv : Continuous fun θ => u θ + c * v θ := hu.add hcv
  rw [integral_add (integrable_compact_of_continuous μ huv)
      (integrable_compact_of_continuous μ hw),
    integral_add (integrable_compact_of_continuous μ hu) (integrable_compact_of_continuous μ hcv),
    integral_const_mul]

/-- Cauchy–Schwarz for integrals of continuous real functions on a compact space (by the
discriminant of `t ↦ ∫ (a + t b)²`). -/
theorem integral_mul_le_sqrt (μ : Measure Θ) [IsFiniteMeasure μ] {a b : Θ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    ∫ θ, a θ * b θ ∂μ ≤ Real.sqrt (∫ θ, a θ ^ 2 ∂μ) * Real.sqrt (∫ θ, b θ ^ 2 ∂μ) := by
  have hq : ∀ t : ℝ, 0 ≤ (∫ θ, b θ ^ 2 ∂μ) * (t * t) + (2 * ∫ θ, a θ * b θ ∂μ) * t +
      ∫ θ, a θ ^ 2 ∂μ := by
    intro t
    have hexp : ∫ θ, (a θ + t * b θ) ^ 2 ∂μ = (∫ θ, b θ ^ 2 ∂μ) * (t * t) +
        (2 * ∫ θ, a θ * b θ ∂μ) * t + ∫ θ, a θ ^ 2 ∂μ := by
      have hpt : ∀ θ, (a θ + t * b θ) ^ 2 = (t * t) * b θ ^ 2 + (2 * t) * (a θ * b θ) + a θ ^ 2 :=
        fun θ => by ring
      have hu : Continuous fun θ => t * t * b θ ^ 2 := (continuous_const (y := t * t)).mul (hb.pow 2)
      have hv : Continuous fun θ => a θ * b θ := ha.mul hb
      have hw : Continuous fun θ => a θ ^ 2 := ha.pow 2
      simp_rw [hpt]
      rw [integral_add_mul_add μ hu hv hw (2 * t), integral_const_mul]
      ring
    rw [← hexp]
    exact integral_nonneg fun θ => sq_nonneg _
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  have hC : (∫ θ, a θ * b θ ∂μ) ^ 2 ≤ (∫ θ, a θ ^ 2 ∂μ) * ∫ θ, b θ ^ 2 ∂μ := by nlinarith [hd]
  calc ∫ θ, a θ * b θ ∂μ ≤ |∫ θ, a θ * b θ ∂μ| := le_abs_self _
    _ ≤ Real.sqrt ((∫ θ, a θ ^ 2 ∂μ) * ∫ θ, b θ ^ 2 ∂μ) := Real.abs_le_sqrt hC
    _ = Real.sqrt (∫ θ, a θ ^ 2 ∂μ) * Real.sqrt (∫ θ, b θ ^ 2 ∂μ) :=
        Real.sqrt_mul (integral_nonneg fun θ => sq_nonneg _) _

/-- For a probability measure, `E a ≤ (E a²)^{1/2}`. -/
theorem integral_le_sqrt_integral_sq (μ : Measure Θ) [IsProbabilityMeasure μ] {a : Θ → ℝ}
    (ha : Continuous a) : ∫ θ, a θ ∂μ ≤ Real.sqrt (∫ θ, a θ ^ 2 ∂μ) := by
  have h := integral_mul_le_sqrt μ ha (continuous_const (y := (1 : ℝ)))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at h
  exact h

end Integrals

end LCResponseAux

/-! ### Root-mean-square norms over the hidden parameters -/

section L2Norm

variable {Θ Ω : Type*} [MeasurableSpace Θ] [Fintype Ω]

/-- The root mean square norm `‖f‖₂ = (E ‖f(θ)‖²)^{1/2}` of a vector-valued function of the
hidden parameters (the paper's `‖·‖₂`, the plan's `L2 f`); `‖f(θ)‖` is the Euclidean norm,
written as a sum of squares. -/
def L2 (μ : Measure Θ) (f : Θ → Ω → ℂ) : ℝ :=
  Real.sqrt (∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ)

theorem L2_nonneg (μ : Measure Θ) (f : Θ → Ω → ℂ) : 0 ≤ L2 μ f :=
  Real.sqrt_nonneg _

/-- `‖f‖₂² = E ‖f(θ)‖²`. -/
theorem L2_sq (μ : Measure Θ) (f : Θ → Ω → ℂ) :
    L2 μ f ^ 2 = ∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Functions with the same pointwise norms have the same `L2` norm (e.g. `‖U f‖₂ = ‖f‖₂` for a
unitary `U`). -/
theorem L2_congr {μ : Measure Θ} {f g : Θ → Ω → ℂ}
    (h : ∀ θ, ∑ i, ‖f θ i‖ ^ 2 = ∑ i, ‖g θ i‖ ^ 2) : L2 μ f = L2 μ g := by
  simp only [L2, h]

/-- Monotonicity of the `L2` norm (only the larger integrand needs to be integrable). -/
theorem L2_mono {μ : Measure Θ} {f g : Θ → Ω → ℂ}
    (hg : Integrable (fun θ => ∑ i, ‖g θ i‖ ^ 2) μ)
    (hfg : ∀ θ, ∑ i, ‖f θ i‖ ^ 2 ≤ ∑ i, ‖g θ i‖ ^ 2) : L2 μ f ≤ L2 μ g :=
  Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hg
    (Filter.Eventually.of_forall hfg))

/-- Homogeneity: `‖c f‖₂ = |c| ‖f‖₂`. -/
theorem L2_smul (μ : Measure Θ) (c : ℂ) (f : Θ → Ω → ℂ) :
    L2 μ (fun θ => c • f θ) = ‖c‖ * L2 μ f := by
  have h : ∀ θ, ∑ i, ‖(c • f θ) i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖f θ i‖ ^ 2 := by
    intro θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  simp only [L2, h, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- A pointwise bound `‖f(θ)‖ ≤ c` gives `‖f‖₂ ≤ c` for a probability measure (no
measurability is needed: a non-integrable integrand has integral `0`). -/
theorem L2_le_of_forall_le (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → Ω → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ θ, ∑ i, ‖f θ i‖ ^ 2 ≤ c ^ 2) : L2 μ f ≤ c := by
  have hint : ∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ ≤ c ^ 2 := by
    by_cases hi : Integrable (fun θ => ∑ i, ‖f θ i‖ ^ 2) μ
    · calc ∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ ≤ ∫ _θ, c ^ 2 ∂μ := integral_mono hi (integrable_const _) hf
        _ = c ^ 2 := by simp
    · rw [integral_undef hi]
      exact sq_nonneg c
  calc L2 μ f = Real.sqrt (∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ) := rfl
    _ ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hint
    _ = c := Real.sqrt_sq hc

section Compact

variable [TopologicalSpace Θ] [CompactSpace Θ] [OpensMeasurableSpace Θ]

/-- Minkowski's inequality for continuous functions on a compact parameter space:
`‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`. -/
theorem L2_add_le (μ : Measure Θ) [IsFiniteMeasure μ] {f g : Θ → Ω → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    L2 μ (fun θ => f θ + g θ) ≤ L2 μ f + L2 μ g := by
  have cF := LCResponseAux.continuous_sum_normSq hf
  have cG := LCResponseAux.continuous_sum_normSq hg
  have cFG := LCResponseAux.continuous_sum_normSq (hf.add hg)
  have cP : Continuous fun θ => Real.sqrt (∑ i, ‖f θ i‖ ^ 2) * Real.sqrt (∑ i, ‖g θ i‖ ^ 2) :=
    cF.sqrt.mul cG.sqrt
  have hF2 : ∀ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) ^ 2 = ∑ i, ‖f θ i‖ ^ 2 := fun θ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hG2 : ∀ θ, Real.sqrt (∑ i, ‖g θ i‖ ^ 2) ^ 2 = ∑ i, ‖g θ i‖ ^ 2 := fun θ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpt : ∀ θ, ∑ i, ‖(f θ + g θ) i‖ ^ 2 ≤ ∑ i, ‖f θ i‖ ^ 2 +
      2 * (Real.sqrt (∑ i, ‖f θ i‖ ^ 2) * Real.sqrt (∑ i, ‖g θ i‖ ^ 2)) +
        ∑ i, ‖g θ i‖ ^ 2 := by
    intro θ
    have h := LCResponseAAux.sqrt_sum_normSq_add_le (f θ) (g θ)
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h
    nlinarith [h, hF2 θ, hG2 θ]
  have hCS : ∫ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) * Real.sqrt (∑ i, ‖g θ i‖ ^ 2) ∂μ ≤
      L2 μ f * L2 μ g := by
    have h := LCResponseAux.integral_mul_le_sqrt μ cF.sqrt cG.sqrt
    simp only [hF2, hG2] at h
    exact h
  have hint : ∫ θ, ∑ i, ‖(f θ + g θ) i‖ ^ 2 ∂μ ≤ (L2 μ f + L2 μ g) ^ 2 := by
    calc ∫ θ, ∑ i, ‖(f θ + g θ) i‖ ^ 2 ∂μ
        ≤ ∫ θ, (∑ i, ‖f θ i‖ ^ 2 + 2 * (Real.sqrt (∑ i, ‖f θ i‖ ^ 2) *
            Real.sqrt (∑ i, ‖g θ i‖ ^ 2)) + ∑ i, ‖g θ i‖ ^ 2) ∂μ :=
          integral_mono (integrable_compact_of_continuous μ cFG)
            (integrable_compact_of_continuous μ
              ((cF.add ((continuous_const (y := (2 : ℝ))).mul cP)).add cG)) hpt
      _ = ∫ θ, ∑ i, ‖f θ i‖ ^ 2 ∂μ + 2 * ∫ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) *
            Real.sqrt (∑ i, ‖g θ i‖ ^ 2) ∂μ + ∫ θ, ∑ i, ‖g θ i‖ ^ 2 ∂μ :=
          LCResponseAux.integral_add_mul_add μ cF cP cG 2
      _ ≤ (L2 μ f + L2 μ g) ^ 2 := by
          rw [← L2_sq μ f, ← L2_sq μ g]
          nlinarith [hCS]
  calc L2 μ (fun θ => f θ + g θ) = Real.sqrt (∫ θ, ∑ i, ‖(f θ + g θ) i‖ ^ 2 ∂μ) := rfl
    _ ≤ Real.sqrt ((L2 μ f + L2 μ g) ^ 2) := Real.sqrt_le_sqrt hint
    _ = L2 μ f + L2 μ g := Real.sqrt_sq (add_nonneg (L2_nonneg μ f) (L2_nonneg μ g))

/-- Minkowski's inequality for finite sums of continuous functions. -/
theorem L2_sum_le (μ : Measure Θ) [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι)
    {f : ι → Θ → Ω → ℂ} (hf : ∀ a ∈ s, Continuous (f a)) :
    L2 μ (fun θ => ∑ a ∈ s, f a θ) ≤ ∑ a ∈ s, L2 μ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L2]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, Continuous (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum : Continuous fun θ => ∑ b ∈ s, f b θ := continuous_finsetSum s hfs
    calc L2 μ (fun θ => ∑ b ∈ insert a s, f b θ)
        = L2 μ (fun θ => f a θ + ∑ b ∈ s, f b θ) := by simp only [Finset.sum_insert ha]
      _ ≤ L2 μ (f a) + L2 μ (fun θ => ∑ b ∈ s, f b θ) := L2_add_le μ hfa hsum
      _ ≤ L2 μ (f a) + ∑ b ∈ s, L2 μ (f b) := add_le_add le_rfl (ih hfs)
      _ = ∑ b ∈ insert a s, L2 μ (f b) := by rw [Finset.sum_insert ha]

end Compact

end L2Norm

namespace LCResponseAux

section L2Helpers

variable {Θ Ω : Type*} [MeasurableSpace Θ] [Fintype Ω] [TopologicalSpace Θ] [CompactSpace Θ]
  [OpensMeasurableSpace Θ]

/-- For a probability measure, `E ‖f‖ ≤ ‖f‖₂`. -/
theorem integral_sqrt_le_L2 (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → Ω → ℂ}
    (hf : Continuous f) : ∫ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) ∂μ ≤ L2 μ f := by
  have h := integral_le_sqrt_integral_sq μ (continuous_sum_normSq hf).sqrt
  have h2 : ∀ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) ^ 2 = ∑ i, ‖f θ i‖ ^ 2 := fun θ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [h2] at h
  exact h

/-- Integration by parts along a measure-preserving flow for the bilinear integrand
`⟨A x|M Q dx⟩`, with `M` invariant under the flow (the abstract form of C10). -/
theorem ibp_aux (μ : Measure Θ) [IsFiniteMeasure μ] (φ : ℝ → Θ → Θ)
    (hφ : ∀ z, MeasurePreserving (φ z) μ μ) (hφ0 : φ 0 = id)
    (hφc : Continuous fun p : ℝ × Θ => φ p.1 p.2)
    {x dx : Θ → Ω → ℂ} (hx : Continuous x) (hdx : Continuous dx)
    (hder : ∀ θ z i, HasDerivAt (fun t => x (φ t θ) i) (dx (φ z θ) i) z)
    (A Q : Matrix Ω Ω ℂ) {M : Θ → Matrix Ω Ω ℂ} (hM : Continuous M)
    (hMφ : ∀ z θ, M (φ z θ) = M θ) :
    ∫ θ, star (A *ᵥ x θ) ⬝ᵥ (M θ *ᵥ (Q *ᵥ dx θ)) ∂μ =
      -∫ θ, star (A *ᵥ dx θ) ⬝ᵥ (M θ *ᵥ (Q *ᵥ x θ)) ∂μ := by
  have cG1 : Continuous fun θ => star (A *ᵥ dx θ) ⬝ᵥ (M θ *ᵥ (Q *ᵥ x θ)) :=
    (continuous_const.matrix_mulVec hdx).star.dotProduct
      (hM.matrix_mulVec (continuous_const.matrix_mulVec hx))
  have cG2 : Continuous fun θ => star (A *ᵥ x θ) ⬝ᵥ (M θ *ᵥ (Q *ᵥ dx θ)) :=
    (continuous_const.matrix_mulVec hx).star.dotProduct
      (hM.matrix_mulVec (continuous_const.matrix_mulVec hdx))
  have cF : Continuous fun θ => star (A *ᵥ x θ) ⬝ᵥ (M θ *ᵥ (Q *ᵥ x θ)) :=
    (continuous_const.matrix_mulVec hx).star.dotProduct
      (hM.matrix_mulVec (continuous_const.matrix_mulVec hx))
  have h0 := integral_deriv_flow_eq_zero μ φ hφ
    (fun θ => star (A *ᵥ x θ) ⬝ᵥ (M θ *ᵥ (Q *ᵥ x θ)))
    (integrable_compact_of_continuous μ cF)
    (fun z θ => star (A *ᵥ dx (φ z θ)) ⬝ᵥ (M (φ z θ) *ᵥ (Q *ᵥ x (φ z θ))) +
      star (A *ᵥ x (φ z θ)) ⬝ᵥ (M (φ z θ) *ᵥ (Q *ᵥ dx (φ z θ))))
    (fun z _ θ => by
      show HasDerivAt (fun t => star (A *ᵥ x (φ t θ)) ⬝ᵥ (M (φ t θ) *ᵥ (Q *ᵥ x (φ t θ))))
        (star (A *ᵥ dx (φ z θ)) ⬝ᵥ (M (φ z θ) *ᵥ (Q *ᵥ x (φ z θ))) +
          star (A *ᵥ x (φ z θ)) ⬝ᵥ (M (φ z θ) *ᵥ (Q *ᵥ dx (φ z θ)))) z
      rw [hMφ z θ]
      refine (hasDerivAt_bilin (p := fun t => x (φ t θ)) (fun i => hder θ z i) A (M θ)
        Q).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      show star (A *ᵥ x (φ t θ)) ⬝ᵥ (M (φ t θ) *ᵥ (Q *ᵥ x (φ t θ))) =
        star (A *ᵥ x (φ t θ)) ⬝ᵥ (M θ *ᵥ (Q *ᵥ x (φ t θ)))
      rw [hMφ t θ])
    ((cG1.comp hφc).add (cG2.comp hφc)).continuousOn
  have hφ0' : ∀ θ, φ 0 θ = θ := fun θ => congrFun hφ0 θ
  simp only [hφ0'] at h0
  rw [integral_add (integrable_compact_of_continuous μ cG1)
    (integrable_compact_of_continuous μ cG2)] at h0
  linear_combination h0

end L2Helpers

end LCResponseAux

namespace ResponseSetting

variable {Ω Θ 𝒜 : Type*} [Fintype Ω] [DecidableEq Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
  (S : ResponseSetting Ω Θ 𝒜)

/-! ### Integration by parts (C10) -/

/-- C10, integration by parts along the flow `α`:
`E⟨w_+|Z_{h'} B_α ∂_α w_-⟩ = −E⟨∂_α w_+|Z_{h'} B_α w_-⟩`.  The flow preserves `μ` and `B_α`
is invariant under it, so `z ↦ E⟨w_+|Z_{h'}B_α w_-⟩(φ_z θ)` is constant. -/
theorem ibp [CompactSpace Θ] [OpensMeasurableSpace Θ] (α : 𝒜) :
    ∫ θ, star (S.Pplus *ᵥ S.w θ) ⬝ᵥ ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.dw α θ)) ∂S.μ =
      -∫ θ, star (S.Pplus *ᵥ S.dw α θ) ⬝ᵥ ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.w θ)) ∂S.μ :=
  LCResponseAux.ibp_aux S.μ (S.flow α) (S.flow_mp α) (S.flow_zero α) (S.continuous_flow α)
    S.continuous_w (S.continuous_dw α) (fun θ z i => S.hasDerivAt_w_at α θ z i) S.Pplus S.Pminus
    (M := fun θ => S.Zh' * S.B α θ) (continuous_const.matrix_mul (S.continuous_B α))
    (fun z θ => congrArg (fun X => S.Zh' * X) (S.B_flow α z θ))

/-! ### Eq. `(response)` (C11) -/

section Sums

variable [Fintype 𝒜]

/-- `‖𝒟w‖₂ ≤ ‖𝒟v‖₂ + ‖M w‖₂` (C8.1: `𝒟w = C†𝒟v − i Z_h M w`, with `C` and `Z_h` unitary). -/
theorem L2_Dw_le [CompactSpace Θ] [OpensMeasurableSpace Θ] :
    L2 S.μ S.Dw ≤ L2 S.μ S.Dv + L2 S.μ (fun θ => S.Mtest θ *ᵥ S.w θ) := by
  have hfun : S.Dw = fun θ =>
      (S.C θ)ᴴ *ᵥ S.Dv θ + (-Complex.I) • (S.Zh *ᵥ (S.Mtest θ *ᵥ S.w θ)) := by
    funext θ
    rw [S.Dw_eq θ, sub_eq_add_neg, neg_smul, Matrix.mulVec_mulVec]
  have hf : Continuous fun θ => (S.C θ)ᴴ *ᵥ S.Dv θ :=
    S.continuous_C.matrix_conjTranspose.matrix_mulVec S.continuous_Dv
  have hg : Continuous fun θ => (-Complex.I) • (S.Zh *ᵥ (S.Mtest θ *ᵥ S.w θ)) :=
    (continuous_const.matrix_mulVec S.continuous_Mtest_mulVec_w).const_smul _
  rw [hfun]
  refine (L2_add_le S.μ hf hg).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · exact L2_congr fun θ => S.sum_normSq_conjTranspose_C_mulVec θ (S.Dv θ)
  · rw [L2_smul, norm_neg, Complex.norm_I, one_mul]
    exact L2_congr fun θ => S.sum_normSq_Zh_mulVec (S.Mtest θ *ᵥ S.w θ)

/-- Eq. `(response)`, step 1: the integrated pointwise identity C8.2. -/
private theorem rsp_integral_split [CompactSpace Θ] [OpensMeasurableSpace Θ] :
    (∫ θ, star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) ∂S.μ) -
        Complex.I * ∫ θ, star (S.w θ) ⬝ᵥ ((S.Sig * S.Mtest θ) *ᵥ S.w θ) ∂S.μ =
      ∫ θ, star (S.w θ) ⬝ᵥ (S.Zh' *ᵥ S.Dw θ) ∂S.μ := by
  have c1 : Continuous fun θ => star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) :=
    S.continuous_v.star.dotProduct (continuous_const.matrix_mulVec S.continuous_Dv)
  have c2 : Continuous fun θ =>
      Complex.I * (star (S.w θ) ⬝ᵥ ((S.Sig * S.Mtest θ) *ᵥ S.w θ)) :=
    continuous_const.mul (S.continuous_w.star.dotProduct
      ((continuous_const.matrix_mul S.continuous_Mtest).matrix_mulVec S.continuous_w))
  rw [← integral_const_mul Complex.I, ← integral_sub (integrable_compact_of_continuous S.μ c1)
    (integrable_compact_of_continuous S.μ c2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => S.response_split θ)

/-- Eq. `(response)`, step 2 (pointwise): `⟨w_+|Z_{h'} P₋𝒟w⟩` as a sum over the variations. -/
private theorem rsp_T1_eq (θ : Θ) :
    star (S.Pplus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ)) =
      ∑ α, star (S.Pplus *ᵥ S.w θ) ⬝ᵥ ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.dw α θ)) := by
  have h : S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ) =
      ∑ α, (S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.dw α θ) := by
    simp only [ResponseSetting.Dw, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← S.B_comm_Pminus α θ, Matrix.mul_assoc]
  rw [h, dotProduct_sum]

/-- Eq. `(response)`, step 2 (pointwise): `⟨Z_{h'} P₊𝒟w|w_-⟩` as a sum over the variations. -/
private theorem rsp_T1'_eq (θ : Θ) :
    ∑ α, star (S.Pplus *ᵥ S.dw α θ) ⬝ᵥ ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.w θ)) =
      star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ) := by
  rw [ResponseSetting.Dw, Matrix.mulVec_sum, Matrix.mulVec_sum, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hA : (S.Zh' * S.B α θ)ᴴ = S.Zh' * S.B α θ := by
    rw [conjTranspose_mul, (S.B_isHermitian α θ).eq, S.Zh'_isHermitian.eq, S.B_comm_Zh' α θ]
  have hv : S.Zh' *ᵥ (S.Pplus *ᵥ (S.B α θ *ᵥ S.dw α θ)) =
      (S.Zh' * S.B α θ) *ᵥ (S.Pplus *ᵥ S.dw α θ) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, S.B_comm_Pplus α θ]
  rw [hv, LCResponseAAux.star_mulVec_dotProduct (S.Zh' * S.B α θ) (S.Pplus *ᵥ S.dw α θ)
    (S.Pminus *ᵥ S.w θ), hA]

/-- Eq. `(response)`, step 2: integration by parts (C10) summed over the variations. -/
private theorem rsp_integral_T1 [CompactSpace Θ] [OpensMeasurableSpace Θ] :
    ∫ θ, star (S.Pplus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ)) ∂S.μ =
      -∫ θ, star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ) ∂S.μ := by
  have hi1 : ∀ α ∈ (Finset.univ : Finset 𝒜), Integrable (fun θ => star (S.Pplus *ᵥ S.w θ) ⬝ᵥ
      ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.dw α θ))) S.μ := fun α _ =>
    integrable_compact_of_continuous S.μ
      ((continuous_const.matrix_mulVec S.continuous_w).star.dotProduct
        ((continuous_const.matrix_mul (S.continuous_B α)).matrix_mulVec
          (continuous_const.matrix_mulVec (S.continuous_dw α))))
  have hi2 : ∀ α ∈ (Finset.univ : Finset 𝒜), Integrable (fun θ => star (S.Pplus *ᵥ S.dw α θ) ⬝ᵥ
      ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.w θ))) S.μ := fun α _ =>
    integrable_compact_of_continuous S.μ
      ((continuous_const.matrix_mulVec (S.continuous_dw α)).star.dotProduct
        ((continuous_const.matrix_mul (S.continuous_B α)).matrix_mulVec
          (continuous_const.matrix_mulVec S.continuous_w)))
  have h1 : ∫ θ, star (S.Pplus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ)) ∂S.μ =
      ∑ α, ∫ θ, star (S.Pplus *ᵥ S.w θ) ⬝ᵥ
        ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.dw α θ)) ∂S.μ := by
    rw [← integral_finsetSum _ hi1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => rsp_T1_eq S θ)
  have h2 : ∫ θ, star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ) ∂S.μ =
      ∑ α, ∫ θ, star (S.Pplus *ᵥ S.dw α θ) ⬝ᵥ
        ((S.Zh' * S.B α θ) *ᵥ (S.Pminus *ᵥ S.w θ)) ∂S.μ := by
    rw [← integral_finsetSum _ hi2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => (rsp_T1'_eq S θ).symm)
  rw [h1, h2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ => S.ibp α

/-- Eq. `(response)`, step 3: only the cross terms survive (C9), and C10 moves the derivative. -/
private theorem rsp_integral_cross [CompactSpace Θ] [OpensMeasurableSpace Θ] :
    ∫ θ, star (S.w θ) ⬝ᵥ (S.Zh' *ᵥ S.Dw θ) ∂S.μ =
      -(∫ θ, star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ) ∂S.μ) +
        ∫ θ, star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ∂S.μ := by
  have c1 : Continuous fun θ => star (S.Pplus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ)) :=
    (continuous_const.matrix_mulVec S.continuous_w).star.dotProduct
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec S.continuous_Dw))
  have c2 : Continuous fun θ => star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) :=
    (continuous_const.matrix_mulVec S.continuous_w).star.dotProduct
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec S.continuous_Dw))
  have hfun : (∫ θ, star (S.w θ) ⬝ᵥ (S.Zh' *ᵥ S.Dw θ) ∂S.μ) =
      ∫ θ, (star (S.Pplus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ)) +
        star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ))) ∂S.μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ => S.cross_only θ)
  rw [hfun, integral_add (integrable_compact_of_continuous S.μ c1)
    (integrable_compact_of_continuous S.μ c2), rsp_integral_T1 S]

/-- C11, first inequality of eq. `(response)`: if `‖w_-(θ)‖² ≤ ε` for every `θ`, then
`|E⟨v|Z_{h'}𝒟v⟩ − i E⟨w|ΣM|w⟩| ≤ 2√ε ‖𝒟w‖₂`. -/
theorem response_bound_Dw [CompactSpace Θ] [OpensMeasurableSpace Θ] {ε : ℝ}
    (hε : ∀ θ, ∑ i, ‖(S.Pminus *ᵥ S.w θ) i‖ ^ 2 ≤ ε) :
    ‖(∫ θ, star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) ∂S.μ) -
        Complex.I * ∫ θ, star (S.w θ) ⬝ᵥ ((S.Sig * S.Mtest θ) *ᵥ S.w θ) ∂S.μ‖ ≤
      2 * Real.sqrt ε * L2 S.μ S.Dw := by
  rw [rsp_integral_split S, rsp_integral_cross S]
  have hwm : ∀ θ, Real.sqrt (∑ i, ‖(S.Pminus *ᵥ S.w θ) i‖ ^ 2) ≤ Real.sqrt ε :=
    fun θ => Real.sqrt_le_sqrt (hε θ)
  have hDp : ∀ θ, Real.sqrt (∑ i, ‖(S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) := fun θ => by
    rw [S.sum_normSq_Zh'_mulVec (S.Pplus *ᵥ S.Dw θ)]
    exact Real.sqrt_le_sqrt (S.sum_normSq_Pplus_mulVec_le (S.Dw θ))
  have hX : ∀ θ, ‖star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ)‖ ≤
      Real.sqrt ε * Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) := fun θ => by
    refine (LCResponseAux.norm_star_dotProduct_le _ _).trans ?_
    rw [mul_comm (Real.sqrt ε)]
    exact mul_le_mul (hDp θ) (hwm θ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hY : ∀ θ, ‖star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ))‖ ≤
      Real.sqrt ε * Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) := fun θ => by
    refine (LCResponseAux.norm_star_dotProduct_le _ _).trans ?_
    exact mul_le_mul (hwm θ) (hDp θ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have cX : Continuous fun θ => star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ) :=
    (continuous_const.matrix_mulVec
      (continuous_const.matrix_mulVec S.continuous_Dw)).star.dotProduct
      (continuous_const.matrix_mulVec S.continuous_w)
  have cY : Continuous fun θ => star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) :=
    (continuous_const.matrix_mulVec S.continuous_w).star.dotProduct
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec S.continuous_Dw))
  have iB : Integrable (fun θ => Real.sqrt ε * Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2)) S.μ :=
    integrable_compact_of_continuous S.μ
      (continuous_const.mul (LCResponseAux.continuous_sum_normSq S.continuous_Dw).sqrt)
  have hIX : ‖∫ θ, star (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ⬝ᵥ (S.Pminus *ᵥ S.w θ) ∂S.μ‖ ≤
      Real.sqrt ε * ∫ θ, Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) ∂S.μ := by
    rw [← integral_const_mul (Real.sqrt ε)]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (integrable_compact_of_continuous S.μ cX.norm) iB hX)
  have hIY : ‖∫ θ, star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) ∂S.μ‖ ≤
      Real.sqrt ε * ∫ θ, Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) ∂S.μ := by
    rw [← integral_const_mul (Real.sqrt ε)]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (integrable_compact_of_continuous S.μ cY.norm) iB hY)
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  calc _ ≤ Real.sqrt ε * ∫ θ, Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) ∂S.μ +
        Real.sqrt ε * ∫ θ, Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) ∂S.μ := add_le_add hIX hIY
    _ = 2 * Real.sqrt ε * ∫ θ, Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) ∂S.μ := by ring
    _ ≤ 2 * Real.sqrt ε * L2 S.μ S.Dw :=
        mul_le_mul_of_nonneg_left (LCResponseAux.integral_sqrt_le_L2 S.μ S.continuous_Dw)
          (by positivity)

/-- C11 = eq. `(response)`: if `‖w_-(θ)‖² ≤ ε` for every `θ`, then
`|E⟨v|Z_{h'}𝒟v⟩ − i E⟨w|ΣM|w⟩| ≤ 2√ε (‖𝒟v‖₂ + ‖M w‖₂)`. -/
theorem response_bound [CompactSpace Θ] [OpensMeasurableSpace Θ] {ε : ℝ}
    (hε : ∀ θ, ∑ i, ‖(S.Pminus *ᵥ S.w θ) i‖ ^ 2 ≤ ε) :
    ‖(∫ θ, star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) ∂S.μ) -
        Complex.I * ∫ θ, star (S.w θ) ⬝ᵥ ((S.Sig * S.Mtest θ) *ᵥ S.w θ) ∂S.μ‖ ≤
      2 * Real.sqrt ε * (L2 S.μ S.Dv + L2 S.μ (fun θ => S.Mtest θ *ᵥ S.w θ)) :=
  (S.response_bound_Dw hε).trans
    (mul_le_mul_of_nonneg_left S.L2_Dw_le (mul_nonneg zero_le_two (Real.sqrt_nonneg ε)))

/-- The abstract form of eq. `(backward)` (C13 with C11): if the circuit term vanishes for
every `θ`, then `|E⟨w|ΣM|w⟩| ≤ 2√ε (‖𝒟v‖₂ + ‖M w‖₂)`.  `LCBackward.backward_bound` is this,
after `circuit_term_zero`. -/
theorem response_bound_of_circuit_zero [CompactSpace Θ] [OpensMeasurableSpace Θ] {ε : ℝ}
    (h0 : ∀ θ, star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) = 0)
    (hε : ∀ θ, ∑ i, ‖(S.Pminus *ᵥ S.w θ) i‖ ^ 2 ≤ ε) :
    ‖∫ θ, star (S.w θ) ⬝ᵥ ((S.Sig * S.Mtest θ) *ᵥ S.w θ) ∂S.μ‖ ≤
      2 * Real.sqrt ε * (L2 S.μ S.Dv + L2 S.μ (fun θ => S.Mtest θ *ᵥ S.w θ)) := by
  have h := S.response_bound hε
  simp only [h0, integral_zero, zero_sub, norm_neg, norm_mul, Complex.norm_I, one_mul] at h
  exact h

end Sums

end ResponseSetting

end

end Indefinite.LC
