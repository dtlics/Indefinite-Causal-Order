import Indefinite.LAppGaussMGFA
import Mathlib.Probability.Moments.Basic

/-!
# Gamma moment generating functions of the Gaussian compression (`[H12]`)

Tier C module `LAppGaussMGF` (sub-project X7, flags FL14 and FL36). The first part
(`LAppGaussMGFA`: the joint MGF in the product occupation basis, the count projections
`P_K^{(z)}`, the directional MGF `𝒯(e^{s z†Dz})` and the block diagonality) is imported and
re-exported; consumers import only this file. This part adds the trace MGF and turns the operator
identities into statements about the measures `ν_ξ(dg) = ‖(1 ⊗ ⟨q(g)|) ξ‖² μ(dg)`: the law of
`z†Dz` under `ν_ξ` is the sum over the count sectors `K` of the laws under `ν_{P_K ξ}`, each with
the MGF `‖P_K ξ‖² (1 - s)^{-(h + K)}` of a gamma variable of shape `h + K`; `‖g‖² = Tr D` has the
MGF `‖ξ‖² (1 - s)^{-(|ι| + k)}`; Chernoff bounds give the tails.

**Paper.** Appendix E (`sections/sampling.tex`), subsection `app:counts`: the law of `z†Dz` (count
in direction `z`, then a unit-scale gamma variable of shape `n` plus that count); "`Tr D` has shape
`n² + k`"; for a gamma variable of shape `h` the MGF `(1-s)^{-h}` bounds the tail at distance `u`
from `h` by `2 exp[-c min(u²/h, u)]`. Used for `eq:counts`, `eq:uncorrected`, `eq:signed`
(subsection `app:signed`) and `eq:gen` (subsection `app:supply`). The resolution `𝒯` is the one of
Appendix D (`sections/weights.tex`, subsection `app:gaussian-moments`).

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppGaussMGF`: `T_exp_trace`,
  `direction_tail (ψ) : ν ψ {g | n + K + u ≤ re ⟪z, D g z⟫} ≤ …`, `trace_tail`;
* `[H12]` (Part 1.D) and its proof (Part 2.D), steps (1) `ν_ψ(dg) = |⟨q(g)|ψ⟩|² μ(dg)` (here with
  a center `Z`, the `ν_ξ` of `[H13](3)`), (5) `𝒯(e^{s Tr D}) = (1 - s)^{-(n² + k)} I` and
  (6) Chernoff; uses in `[H13](4)` (`ν_ξ(z†Dz > CKT₀/2) ≤ P(K_z > C'KT₀) + e^{-cKT₀}`),
  `[H22](3)` (gamma fluctuations of `z†D_±z` around `n + K_±(z)`), `[H25](2)` (directional shape
  `n + Bin(l, 1/n)`) and `[H21](8)` (FL36: `Tr D_B` off a gamma tail);
* Appendix A, flag FL36; Part 3, E5 (the MGF identity replaces the gamma distribution).

Tier C outline: Part 5.6 (row `LAppGaussMGF`: imports `LAppGaussMoments`; X7 with FL14,
FL36) and Part 6, row X7.

## Names (plan → Lean)

| plan | here |
|---|---|
| `T_exp_trace` | `gaussTs_exp_trace` (`‖g‖²`, any `ι`), `gaussTs_exp_trace_gaussD` (`Tr D`) |
| `ν ψ` (with a center) | `gaussNu k ξ` |
| `(1 ⊗ P_K^{(z)}) ξ`, `‖(1 ⊗ P_K^{(z)}) ξ‖²` ("`P(K_z = K)`") | `sectorVec k z K ξ`, `countWeight k z K ξ` |
| law of `z†Dz` = count, then gamma | `map_gaussDirVar_gaussNu`, `mgf_gaussDirVar_sector` |
| MGF of `z†Dz`, of `‖g‖²` | `mgf_gaussDirVar`, `mgf_gaussNormSq` |
| `direction_tail` | `direction_tail` |
| `trace_tail` | `trace_tail` (`‖g‖²`, shape `|ι| + k`), `trace_tail_gaussD` (`Tr D`, shape `h² + k`) |

## Conventions

* `gaussNu k ξ = μ.withDensity (ofReal ∑ⱼ |(gaussBra k g *ᵥ ξ)ⱼ|²)`, `μ = cgaussPi ι`; its total
  mass is `‖ξ‖²` (unitality), so it is a probability measure for a unit `ξ`. The center `Z` holds
  all other registers; `Z = Unit` gives the `ν_ψ` of `[H12](1)`.
* MGFs are `ProbabilityTheory.mgf` with real powers `(1 - s) ^ (-((h : ℝ) + K))`. With the
  integrability lemmas they are the hypotheses of `LAppChernoff.tail_of_mgf` (`|s| < 1`); in
  particular the two-sided gamma tail in one count sector (`[H22](3)`) is `tail_of_mgf` applied to
  `ν_{(1 ⊗ P_K) ξ}` with `mgf_gaussDirVar_sector` (`M = countWeight k z K ξ`, `h + K`); summed
  over the sectors, `mgf_gaussDirVar` feeds `LAppChernoff.gamma_binomial_tail` (`[H25]`).
* The tails proved here are the gamma Chernoff bounds `P(Γ(a) ≥ a + u) ≤ exp(-u²/(2(a + u)))`;
  since `u²/(2(a + u)) ≥ min(u²/a, u)/4` they imply the paper's form. In `trace_tail` the shape may
  be `0` (`ι` empty, `k = 0`); Lean's `0/0 = 0` keeps the statement true.
* `c` is the leg type, `h = Fintype.card c`; a unit direction is `z` with `star z ⬝ᵥ z = 1`.

## Consumers

* `LAppCounts` (`[H13]`): `direction_tail`, `countWeight_eq_inner` (the count law in the state
  `ξ`), `sum_countWeight`, `gaussNu_real_univ`, `integral_gaussNu_eq_inner`.
* `LAppSignedL` (`[H22](3)`): `map_gaussDirVar_gaussNu`, `mgf_gaussDirVar_sector`,
  `integrable_exp_gaussDirVar` (with `LAppChernoff.tail_of_mgf`).
* `LAppGenerator` (`[H25](2)`): `mgf_gaussDirVar`, `integrable_exp_gaussDirVar`.
* FL36 (`LAppSignedF`, through `LAppCounts`): `trace_tail_gaussD`, `gaussTs_exp_trace_gaussD`.

## Proof routes

* `gaussTs_exp_trace`: `gaussTs_exp_joint_diag` with constant `s`, `∑ₓ pₓ = k`
  (`tensorPowerTypeProfile_sum_of_mem_profiles`), `Real.rpow_add`; `gaussTs_exp_trace_gaussD`
  by `trace_gaussD_eq_gaussNormSq` and `Fintype.card_prod`.
* `gaussNu_real_univ`, `integral_gaussNu`: `withDensity_apply`,
  `ofReal_integral_eq_lintegral_ofReal`, `integral_normSq_gaussBra`;
  `integral_withDensity_eq_integral_toReal_smul` (the density is continuous).
* `integral_gaussNu_eq_inner`: `gaussT_smul_const` (`gaussT k (fun g => F g • 1) = 1 ⊗ₖ gaussTs k F`),
  `gaussT_inner` (integrability `gaussTIntegrable_smul_const`), `integral_re`.
* `map_gaussDirVar_gaussNu`: `Measure.ext`; for a measurable `B`, `integral_gaussNu_eq_inner` with
  the indicator of `gaussDirVar z ⁻¹' B` (bounded: `gaussTsIntegrable_of_norm_le` with `s = 0`),
  `sum_sectorVec`; the cross terms vanish by `countProj_commute_gaussTs` and
  `countProj_mul_countProj`.
* MGFs: `integral_gaussNu_eq_inner`, `gaussTs_exp_direction`, `gaussTs_exp_trace`,
  `countProj_mul_countProj`, `countWeight_eq_inner`. Integrability: `0 ≤ z†Dz ≤ ‖g‖²`
  (`gaussDirVar_le_gaussNormSq`), a density polynomial of degree `2k`,
  `integrable_cgaussPi_of_norm_le` with `max s 0 < 1`.
* Tails: `LAppGaussMGFAux.gamma_upper_tail` (`measure_ge_le_exp_mul_mgf` at `s = u/(a + u)` and
  `log (1 + x) ≤ x - x²/(2(1 + x))` for `x ≥ 0`); `direction_tail` splits the sectors with
  `map_gaussDirVar_gaussNu`, bounds `K > K₀` by the mass and `K ≤ K₀` by the gamma tail
  (`(1 - s)^{-(h+K)} ≤ (1 - s)^{-(h+K₀)}` for `0 ≤ s < 1`); `trace_tail` treats the shape `0`
  separately.
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {c : Type*} [Fintype c] [DecidableEq c]
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### Gamma Chernoff bounds from an MGF bound -/

namespace LAppGaussMGFAux

/-- Elementary log inequality: `log (1 + x) ≤ x - x² / (2 (1 + x))` for `x ≥ 0`. -/
private theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + x)) := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / (2 * (1 + t)) - Real.log (1 + t)
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith
    have h2t : 2 * (1 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hd3 : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul 2
    have hdq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 + t)))
        ((2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t := hd2.div hd3 h2t
    have hdl : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
    refine ((hd1.sub hdq).sub hdl).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 := hmono Set.self_mem_Ici hx hx
  dsimp [f] at h0
  norm_num at h0
  linarith

/-- Upper gamma tail from the MGF bound `M (1 - s)^{-a}` (`0 ≤ s < 1`), at `s = u/(a + u)`. -/
theorem gamma_upper_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {a M : ℝ} (ha : 0 < a)
    (hint : ∀ s : ℝ, 0 ≤ s → s < 1 → Integrable (fun ω => Real.exp (s * X ω)) μ)
    (hmgf : ∀ s : ℝ, 0 ≤ s → s < 1 → ProbabilityTheory.mgf X μ s ≤ M * (1 - s) ^ (-a))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | a + u ≤ X ω} ≤ M * Real.exp (-(u ^ 2 / (2 * (a + u)))) := by
  have hau : 0 < a + u := by linarith
  have hM : 0 ≤ M := by
    have h0 := hmgf 0 le_rfl zero_lt_one
    rw [ProbabilityTheory.mgf_zero', sub_zero, Real.one_rpow, mul_one] at h0
    exact measureReal_nonneg.trans h0
  let s : ℝ := u / (a + u)
  have hs0 : 0 ≤ s := div_nonneg hu hau.le
  have hs1 : s < 1 := (div_lt_one hau).mpr (by linarith)
  have h1s : 1 - s = (1 + u / a)⁻¹ := by
    dsimp [s]
    field_simp
    ring
  have hpos : 0 < 1 + u / a := by positivity
  have hrpow : (1 - s) ^ (-a) = Real.exp (a * Real.log (1 + u / a)) := by
    rw [h1s, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv,
      Real.rpow_def_of_pos hpos, mul_comm]
  have hexp_le : -s * (a + u) + a * Real.log (1 + u / a) ≤ -(u ^ 2 / (2 * (a + u))) := by
    have hlog := log_one_add_le (div_nonneg hu ha.le)
    have hmul := mul_le_mul_of_nonneg_left hlog ha.le
    calc -s * (a + u) + a * Real.log (1 + u / a)
        ≤ -s * (a + u) + a * (u / a - (u / a) ^ 2 / (2 * (1 + u / a))) := by linarith
      _ = -(u ^ 2 / (2 * (a + u))) := by
          dsimp [s]
          field_simp
          ring
  calc μ.real {ω | a + u ≤ X ω}
      ≤ Real.exp (-s * (a + u)) * ProbabilityTheory.mgf X μ s :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf (a + u) hs0 (hint s hs0 hs1)
    _ ≤ Real.exp (-s * (a + u)) * (M * (1 - s) ^ (-a)) :=
        mul_le_mul_of_nonneg_left (hmgf s hs0 hs1) (Real.exp_pos _).le
    _ = M * Real.exp (-s * (a + u) + a * Real.log (1 + u / a)) := by
        rw [hrpow, Real.exp_add]; ring
    _ ≤ M * Real.exp (-(u ^ 2 / (2 * (a + u)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hM

theorem integrable_exp_gaussNormSq_aux (k : ℕ) {s : ℝ} (hs : s < 1)
    (ξ : Z × TensorPowerProfile ι k → ℂ)
    (μ : Measure (ι → ℂ))
    (hμ : μ = (cgaussPi ι).withDensity fun g => ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2))
    (hgn : Continuous (gaussNormSq : (ι → ℂ) → ℝ)) :
    Integrable (fun g => Real.exp (s * gaussNormSq g)) μ := by
  have hmeas : Measurable fun g : ι → ℂ =>
      ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2) := by
    have hcont : Continuous fun g : ι → ℂ => ∑ j : Z, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2 := by
      have h : (fun g : ι → ℂ => ∑ j : Z, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2) =
          fun g => ∑ j : Z, ‖gaussAmp k (fun p => ξ (j, p)) g‖ ^ 2 := by
        funext g; exact Finset.sum_congr rfl fun j _ => by rw [gaussBra_mulVec_apply]
      rw [h]
      exact continuous_finsetSum _ fun j _ => (continuous_gaussAmp k _).norm.pow 2
    exact hcont.measurable.ennreal_ofReal
  rw [hμ, integrable_withDensity_iff_integrable_smul' hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_cgaussPi_of_norm_le
    (C := ∑ j : Z, (∑ p, ‖ξ (j, p)‖) ^ 2) (s := s) (m := 2 * k) ?_ hs fun g => ?_
  · refine (hmeas.ennreal_toReal.mul
      (Real.continuous_exp.comp (continuous_const.mul hgn)).measurable).aestronglyMeasurable
  · simp only [smul_eq_mul, ENNReal.toReal_ofReal
      (show (0 : ℝ) ≤ ∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2 by positivity)]
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.exp_pos _).le)]
    have hρ : ∑ j : Z, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2 ≤
        (∑ j : Z, (∑ p, ‖ξ (j, p)‖) ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [gaussBra_mulVec_apply, mul_comm 2 k, pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      show ‖star (gaussQ k g) ⬝ᵥ (fun p => ξ (j, p))‖ ≤ _
      rw [dotProduct, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Pi.star_apply, norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_gaussQ_le k g p) (norm_nonneg _)
    calc (∑ j : Z, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2) * Real.exp (s * gaussNormSq g)
        ≤ ((∑ j : Z, (∑ p, ‖ξ (j, p)‖) ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * k)) *
            Real.exp (s * ∑ x, ‖g x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
      _ = (∑ j : Z, (∑ p, ‖ξ (j, p)‖) ^ 2) * Real.exp (s * ∑ x, ‖g x‖ ^ 2) *
            (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * k) := by ring

end LAppGaussMGFAux

open LAppGaussMGFAux

/-! ### The trace MGF (`T_exp_trace`, FL36) -/

/-- `Tr D = ‖g‖²` for `D = gg†`. -/
theorem trace_gaussD_eq_gaussNormSq (g : c × c → ℂ) :
    (gaussD g).trace = (gaussNormSq g : ℂ) := by
  rw [trace_gaussD, gaussQuad, Matrix.one_mulVec, gaussNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- **Trace MGF (`T_exp_trace`).** `𝒯(e^{s‖g‖²}) = (1 - s)^{-(|ι| + k)} I`. -/
theorem gaussTs_exp_trace (k : ℕ) {s : ℝ} (hs : s < 1) :
    gaussTs k (fun g : ι → ℂ => (Real.exp (s * gaussNormSq g) : ℂ)) =
      (((1 - s) ^ (-((Fintype.card ι : ℝ) + k)) : ℝ) : ℂ) • 1 := by
  have hfun : (fun g : ι → ℂ => (Real.exp (s * gaussNormSq g) : ℂ)) =
      fun g => (Real.exp (∑ x, s * ‖g x‖ ^ 2) : ℂ) := by
    funext g
    simp only [gaussNormSq, Finset.mul_sum]
  rw [hfun, gaussTs_exp_joint_diag k (fun _ => s) (fun _ => hs)]
  ext p p'
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hpp : p = p'
  · subst hpp
    rw [if_pos rfl, if_pos rfl, mul_one]
    congr 1
    rw [← Real.rpow_sum_of_pos (sub_pos.mpr hs)]
    congr 1
    have hsum : (∑ x : ι, (p.1 x : ℝ)) = k := by
      exact_mod_cast tensorPowerTypeProfile_sum_of_mem_profiles k p.2
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hsum]
    ring
  · rw [if_neg hpp, if_neg hpp, mul_zero]

/-- **Trace MGF for `D = gg†`**: `𝒯(e^{s Tr D}) = (1 - s)^{-(h² + k)} I`. -/
theorem gaussTs_exp_trace_gaussD (k : ℕ) {s : ℝ} (hs : s < 1) :
    gaussTs k (fun g : c × c → ℂ => (Real.exp (s * ((gaussD g).trace).re) : ℂ)) =
      (((1 - s) ^ (-((Fintype.card c : ℝ) ^ 2 + k)) : ℝ) : ℂ) • 1 := by
  simp only [trace_gaussD_eq_gaussNormSq, Complex.ofReal_re]
  rw [gaussTs_exp_trace k hs, Fintype.card_prod, Nat.cast_mul, sq]

/-! ### The measures `ν_ξ` -/

/-- The measure `ν_ξ(dg) = ‖(1 ⊗ ⟨q(g)|) ξ‖² μ(dg)` of a vector `ξ ∈ ℂ^Z ⊗ Sym^k(ℂ^ι)`
(occupation basis), `μ = cgaussPi ι`. -/
def gaussNu (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) : Measure (ι → ℂ) :=
  (cgaussPi ι).withDensity fun g => ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2)

instance isFiniteMeasure_gaussNu (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    IsFiniteMeasure (gaussNu k ξ) :=
  isFiniteMeasure_withDensity_ofReal (integrable_normSq_gaussBra k ξ).2

/-- Total mass `‖ξ‖²` (unitality of `𝒯`). -/
theorem gaussNu_real_univ (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    (gaussNu k ξ).real Set.univ = ∑ i, ‖ξ i‖ ^ 2 := by
  rw [measureReal_def, gaussNu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_normSq_gaussBra k ξ)
      (ae_of_all _ fun g => Finset.sum_nonneg fun _ _ => by positivity),
    integral_normSq_gaussBra, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)]

/-- Integrals against `ν_ξ` are integrals against `μ` with the density `‖(1 ⊗ ⟨q(g)|) ξ‖²`. -/
theorem integral_gaussNu (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) (F : (ι → ℂ) → ℝ) :
    ∫ g, F g ∂gaussNu k ξ = ∫ g, (∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2) * F g ∂cgaussPi ι := by
  have hmeas : Measurable fun g : ι → ℂ =>
      ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2) := by
    simp_rw [gaussBra_mulVec_apply]
    exact Measurable.ennreal_ofReal (Finset.measurable_sum _ fun j _ =>
      ((continuous_gaussAmp k (fun p => ξ (j, p))).measurable.norm).pow_const 2)
  rw [gaussNu, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [ENNReal.toReal_ofReal
    (show (0 : ℝ) ≤ ∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2 by positivity), smul_eq_mul]

/-- `∫ F dν_ξ = ⟨ξ, (1 ⊗ 𝒯(F)) ξ⟩`. -/
theorem integral_gaussNu_eq_inner (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ)
    {F : (ι → ℂ) → ℝ} (hF : GaussTsIntegrable k (fun g => (F g : ℂ))) :
    ∫ g, F g ∂gaussNu k ξ =
      (star ξ ⬝ᵥ (((1 : Matrix Z Z ℂ) ⊗ₖ gaussTs k (fun g => (F g : ℂ))) *ᵥ ξ)).re := by
  have hint := gaussTIntegrable_smul_const hF (1 : Matrix Z Z ℂ)
  have hpt : ∀ g, star (gaussBra k g *ᵥ ξ) ⬝ᵥ (((F g : ℂ) • (1 : Matrix Z Z ℂ)) *ᵥ
        (gaussBra k g *ᵥ ξ)) =
      ∑ i : Z × TensorPowerProfile ι k, ∑ j : Z × TensorPowerProfile ι k,
        star (ξ i) * ξ j * ((1 : Matrix Z Z ℂ) i.1 j.1 *
          ((F g : ℂ) * (gaussQ k g i.2 * conj (gaussQ k g j.2)))) := by
    intro g
    have h1 : star (gaussBra k g *ᵥ ξ) ⬝ᵥ (((F g : ℂ) • (1 : Matrix Z Z ℂ)) *ᵥ
          (gaussBra k g *ᵥ ξ)) =
        star ξ ⬝ᵥ (((gaussBra (Z := Z) k g)ᴴ * ((F g : ℂ) • (1 : Matrix Z Z ℂ)) *
          gaussBra (Z := Z) k g) *ᵥ ξ) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hentry : ((gaussBra (Z := Z) k g)ᴴ * ((F g : ℂ) • (1 : Matrix Z Z ℂ)) *
          gaussBra (Z := Z) k g) i j =
        (F g : ℂ) * (1 : Matrix Z Z ℂ) i.1 j.1 * (gaussQ k g i.2 * conj (gaussQ k g j.2)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j.1]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i.1]
        · simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, ↓reduceIte,
            Matrix.smul_apply, smul_eq_mul, LAppGaussMGFAAux.star_eq_conj, Complex.conj_conj]
          ring
        · intro z _ hz
          simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, if_neg hz, star_zero,
            zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        simp only [gaussBra, Matrix.of_apply, if_neg hz, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hentry]
    ring
  have hint_g : Integrable (fun g => star (gaussBra k g *ᵥ ξ) ⬝ᵥ
      (((F g : ℂ) • (1 : Matrix Z Z ℂ)) *ᵥ (gaussBra k g *ᵥ ξ))) (cgaussPi ι) := by
    rw [show (fun g => _) = _ from funext hpt]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hF i.2 j.2).const_mul ((1 : Matrix Z Z ℂ) i.1 j.1)).const_mul (star (ξ i) * ξ j)
  have hre : ∫ g, (star (gaussBra k g *ᵥ ξ) ⬝ᵥ
      (((F g : ℂ) • (1 : Matrix Z Z ℂ)) *ᵥ (gaussBra k g *ᵥ ξ))).re ∂cgaussPi ι =
      (∫ g, star (gaussBra k g *ᵥ ξ) ⬝ᵥ
        (((F g : ℂ) • (1 : Matrix Z Z ℂ)) *ᵥ (gaussBra k g *ᵥ ξ)) ∂cgaussPi ι).re := by
    simpa only [RCLike.re_to_complex] using integral_re hint_g
  rw [integral_gaussNu, ← gaussT_smul_const k (fun g => (F g : ℂ)) (1 : Matrix Z Z ℂ),
    gaussT_inner hint ξ ξ, ← hre]
  congr 1
  funext g
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    show (F g : ℂ) * (star (gaussBra k g *ᵥ ξ) ⬝ᵥ (gaussBra k g *ᵥ ξ)) =
      ((F g * (star (gaussBra k g *ᵥ ξ) ⬝ᵥ (gaussBra k g *ᵥ ξ)).re : ℝ) : ℂ) +
      ((F g * (star (gaussBra k g *ᵥ ξ) ⬝ᵥ (gaussBra k g *ᵥ ξ)).im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, LAppGaussMGFAAux.re_star_dotProduct_self, mul_comm]
  ring

/-! ### Count sectors in direction `z` -/

/-- The component `(1 ⊗ P_K^{(z)}) ξ` of `ξ` with count `K` in direction `z`. -/
def sectorVec (k : ℕ) (z : c → ℂ) (K : ℕ) (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    Z × TensorPowerProfile (c × c) k → ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K) *ᵥ ξ

/-- The weight `‖(1 ⊗ P_K^{(z)}) ξ‖²` of the count `K` in direction `z` (the probability of the
count `K` for a unit `ξ`). -/
def countWeight (k : ℕ) (z : c → ℂ) (K : ℕ) (ξ : Z × TensorPowerProfile (c × c) k → ℂ) : ℝ :=
  ∑ i, ‖sectorVec k z K ξ i‖ ^ 2

theorem countWeight_nonneg (k : ℕ) (z : c → ℂ) (K : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) : 0 ≤ countWeight k z K ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The count weight is the expectation of the count projection. -/
theorem countWeight_eq_inner (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (K : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    (countWeight k z K ξ : ℂ) = star ξ ⬝ᵥ (((1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K) *ᵥ ξ) := by
  let P : Matrix (Z × TensorPowerProfile (c × c) k) (Z × TensorPowerProfile (c × c) k) ℂ :=
    (1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K
  have hPh : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (countProj_isHermitian k hz K).eq]
  have hP2 : P * P = P := by
    dsimp [P]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, countProj_mul_countProj k hz K K, if_pos rfl]
  have h1 : (countWeight k z K ξ : ℂ) = star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ) := by
    simp only [countWeight, sectorVec, dotProduct, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPh, hP2]

theorem sum_sectorVec (k : ℕ) (z : c → ℂ) (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    ∑ K ∈ Finset.range (k + 1), sectorVec k z K ξ = ξ := by
  funext i
  simp only [sectorVec, Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hsum : ∀ j : Z × TensorPowerProfile (c × c) k,
      ∑ K ∈ Finset.range (k + 1),
          ((1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K) i j * ξ j =
        (1 : Matrix (Z × TensorPowerProfile (c × c) k) (Z × TensorPowerProfile (c × c) k) ℂ)
          i j * ξ j := by
    intro j
    rw [← Finset.sum_mul]
    congr 1
    have hkr : ∀ K, ((1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K) i j =
        (1 : Matrix Z Z ℂ) i.1 j.1 * countProj k z K i.2 j.2 := fun _ => rfl
    simp_rw [hkr]
    rw [← Finset.mul_sum, ← Matrix.sum_apply, sum_countProj]
    exact congrFun (congrFun (Matrix.one_kronecker_one :
      (1 : Matrix Z Z ℂ) ⊗ₖ (1 : Matrix (TensorPowerProfile (c × c) k)
        (TensorPowerProfile (c × c) k) ℂ) = 1) i) j
  simp_rw [hsum]
  exact congrFun (Matrix.one_mulVec ξ) i

theorem sum_countWeight (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    ∑ K ∈ Finset.range (k + 1), countWeight k z K ξ = ∑ i, ‖ξ i‖ ^ 2 := by
  have hc : ((∑ K ∈ Finset.range (k + 1), countWeight k z K ξ : ℝ) : ℂ) =
      ((∑ i, ‖ξ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [countWeight_eq_inner k hz _ ξ]
    rw [← dotProduct_sum,
      show ∑ K ∈ Finset.range (k + 1), ((1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K) *ᵥ ξ = ξ from
        sum_sectorVec k z ξ,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', Pi.star_apply, Complex.star_def]
  exact Complex.ofReal_injective hc

theorem sectorVec_eq_zero (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {K : ℕ} (hK : k < K)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) : sectorVec k z K ξ = 0 := by
  rw [sectorVec, countProj_eq_zero k hz hK, Matrix.kronecker_zero, Matrix.zero_mulVec]

theorem countWeight_eq_zero (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {K : ℕ} (hK : k < K)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) : countWeight k z K ξ = 0 := by
  rw [countWeight, sectorVec_eq_zero k hz hK]
  simp

theorem gaussNu_sectorVec_real_univ (k : ℕ) (z : c → ℂ) (K : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    (gaussNu k (sectorVec k z K ξ)).real Set.univ = countWeight k z K ξ :=
  gaussNu_real_univ k _

/-- **The law of `z†Dz` splits over the count sectors** (block diagonality of `𝒯` for functions of
`z†Dz`): the law under `ν_ξ` is the sum of the laws under `ν_{(1 ⊗ P_K) ξ}`. -/
theorem map_gaussDirVar_gaussNu (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    (gaussNu k ξ).map (gaussDirVar z) =
      ∑ K ∈ Finset.range (k + 1), (gaussNu k (sectorVec k z K ξ)).map (gaussDirVar z) := by
  ext B hB
  have hmeasD : Measurable (gaussDirVar z) := (continuous_gaussDirVar z).measurable
  have hmeasPre : MeasurableSet (gaussDirVar z ⁻¹' B) := hmeasD hB
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hreal : ∀ η : Z × TensorPowerProfile (c × c) k → ℂ,
      ((gaussNu k η).map (gaussDirVar z)) B =
        ENNReal.ofReal ((gaussNu k η).real (gaussDirVar z ⁻¹' B)) := fun η => by
    rw [Measure.map_apply hmeasD hB, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hreal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  congr 1
  let F : ℝ → ℂ := fun t => ((B.indicator (fun _ => (1 : ℝ)) t : ℝ) : ℂ)
  let f : (c × c → ℂ) → ℝ := (gaussDirVar z ⁻¹' B).indicator (fun _ => (1 : ℝ))
  have hf_eq : (fun g => (f g : ℂ)) = fun g => F (gaussDirVar z g) := by
    funext g
    dsimp [f, F]
    by_cases hg : gaussDirVar z g ∈ B <;> simp [hg]
  have hFint : GaussTsIntegrable k (fun g => F (gaussDirVar z g)) := by
    refine gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 0) ?_ fun g => ?_
    · rw [← hf_eq]
      exact (Complex.continuous_ofReal.measurable.comp
        (measurable_const.indicator hmeasPre)).aestronglyMeasurable
    · dsimp [F]
      rw [pow_zero, mul_one, Complex.norm_real]
      by_cases hg : gaussDirVar z g ∈ B <;> simp [hg]
  have hfint : GaussTsIntegrable k (fun g => (f g : ℂ)) := by rwa [hf_eq]
  have hmeas_real : ∀ η : Z × TensorPowerProfile (c × c) k → ℂ,
      (gaussNu k η).real (gaussDirVar z ⁻¹' B) =
        (star η ⬝ᵥ (((1 : Matrix Z Z ℂ) ⊗ₖ gaussTs k (fun g => F (gaussDirVar z g))) *ᵥ η)).re :=
    fun η => by
      rw [← integral_indicator_one hmeasPre]
      change ∫ g, f g ∂gaussNu k η = _
      rw [integral_gaussNu_eq_inner k η hfint, hf_eq]
  simp_rw [hmeas_real]
  let T : Matrix (Z × TensorPowerProfile (c × c) k) (Z × TensorPowerProfile (c × c) k) ℂ :=
    (1 : Matrix Z Z ℂ) ⊗ₖ gaussTs k (fun g => F (gaussDirVar z g))
  let P : ℕ → Matrix (Z × TensorPowerProfile (c × c) k) (Z × TensorPowerProfile (c × c) k) ℂ :=
    fun K => (1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K
  have hPh : ∀ K, (P K)ᴴ = P K := fun K => by
    dsimp [P]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (countProj_isHermitian k hz K).eq]
  have hPP : ∀ K K', P K * P K' = if K = K' then P K else 0 := fun K K' => by
    dsimp [P]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, countProj_mul_countProj k hz K K']
    split_ifs
    · rfl
    · exact Matrix.kronecker_zero _
  have hTP : ∀ K, T * P K = P K * T := fun K => by
    dsimp [T, P]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (countProj_commute_gaussTs k hz hFint K).symm]
  have hterm : ∀ K K', star (P K *ᵥ ξ) ⬝ᵥ (T *ᵥ (P K' *ᵥ ξ)) =
      if K = K' then star (P K *ᵥ ξ) ⬝ᵥ (T *ᵥ (P K *ᵥ ξ)) else 0 := fun K K' => by
    have hmul : ∀ A B : ℕ, star (P A *ᵥ ξ) ⬝ᵥ (T *ᵥ (P B *ᵥ ξ)) =
        star ξ ⬝ᵥ ((P A * T * P B) *ᵥ ξ) := fun A B => by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hPh]
    rw [hmul K K', Matrix.mul_assoc, hTP K', ← Matrix.mul_assoc, hPP K K']
    split_ifs with hKK
    · subst hKK
      rw [hmul K K, Matrix.mul_assoc, hTP K, ← Matrix.mul_assoc, hPP K K, if_pos rfl]
    · rw [Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]
  have hsum : star ξ ⬝ᵥ (T *ᵥ ξ) =
      ∑ K ∈ Finset.range (k + 1), star (sectorVec k z K ξ) ⬝ᵥ (T *ᵥ sectorVec k z K ξ) := by
    have hξ : ξ = ∑ K ∈ Finset.range (k + 1), P K *ᵥ ξ := (sum_sectorVec k z ξ).symm
    conv_lhs => rw [hξ]
    rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [dotProduct_sum, Finset.sum_congr rfl fun K' _ => hterm K K', Finset.sum_ite_eq,
      if_pos hK]
    rfl
  rw [hsum, Complex.re_sum]

/-! ### Moment generating functions -/

theorem integrable_exp_gaussDirVar (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {s : ℝ}
    (hs : s < 1) (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    Integrable (fun g => Real.exp (s * gaussDirVar z g)) (gaussNu k ξ) := by
  refine (integrable_exp_gaussNormSq_aux k (max_lt hs zero_lt_one) ξ (gaussNu k ξ) rfl
    continuous_gaussNormSq).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_gaussDirVar z))).aestronglyMeasurable)
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc s * gaussDirVar z g
      ≤ max s 0 * gaussDirVar z g :=
        mul_le_mul_of_nonneg_right (le_max_left s 0) (gaussDirVar_nonneg z g)
    _ ≤ max s 0 * gaussNormSq g :=
        mul_le_mul_of_nonneg_left (gaussDirVar_le_gaussNormSq hz g) (le_max_right s 0)

/-- **MGF of `z†Dz` (`[H12]`)**: `∑_K ‖P_K ξ‖² (1 - s)^{-(h + K)}`. -/
theorem mgf_gaussDirVar (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {s : ℝ} (hs : s < 1)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    ProbabilityTheory.mgf (gaussDirVar z) (gaussNu k ξ) s =
      ∑ K ∈ Finset.range (k + 1),
        countWeight k z K ξ * (1 - s) ^ (-((Fintype.card c : ℝ) + K)) := by
  have hint : GaussTsIntegrable k (fun g => (Real.exp (s * gaussDirVar z g) : ℂ)) := by
    refine gaussTsIntegrable_of_norm_le (C := 1) (s := max s 0) (m := 0) ?_
      (max_lt hs zero_lt_one) fun g => ?_
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_gaussDirVar z)))).aestronglyMeasurable
    · rw [pow_zero, mul_one, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      calc s * gaussDirVar z g
          ≤ max s 0 * gaussDirVar z g :=
            mul_le_mul_of_nonneg_right (le_max_left s 0) (gaussDirVar_nonneg z g)
        _ ≤ max s 0 * ∑ x, ‖g x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (gaussDirVar_le_gaussNormSq hz g) (le_max_right s 0)
  rw [ProbabilityTheory.mgf, integral_gaussNu_eq_inner k ξ hint, gaussTs_exp_direction k hz hs]
  have hkr : (1 : Matrix Z Z ℂ) ⊗ₖ
      ∑ K ∈ Finset.range (k + 1),
        (((1 - s) ^ (-((Fintype.card c : ℝ) + K)) : ℝ) : ℂ) • countProj k z K =
      ∑ K ∈ Finset.range (k + 1),
        (((1 - s) ^ (-((Fintype.card c : ℝ) + K)) : ℝ) : ℂ) •
          ((1 : Matrix Z Z ℂ) ⊗ₖ countProj k z K) := by
    ext ⟨a, p⟩ ⟨b, q⟩
    simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => by ring
  rw [hkr, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← countWeight_eq_inner k hz K ξ,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- **MGF of `z†Dz` in one count sector**: a gamma variable of shape `h + K` with mass
`‖P_K ξ‖²`. -/
theorem mgf_gaussDirVar_sector (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {s : ℝ} (hs : s < 1)
    (K : ℕ) (ξ : Z × TensorPowerProfile (c × c) k → ℂ) :
    ProbabilityTheory.mgf (gaussDirVar z) (gaussNu k (sectorVec k z K ξ)) s =
      countWeight k z K ξ * (1 - s) ^ (-((Fintype.card c : ℝ) + K)) := by
  rw [mgf_gaussDirVar k hz hs (sectorVec k z K ξ)]
  have hcw : ∀ K', countWeight k z K' (sectorVec k z K ξ) =
      if K' = K then countWeight k z K ξ else 0 := fun K' => by
    have hsec : sectorVec k z K' (sectorVec k z K ξ) =
        if K' = K then sectorVec k z K ξ else 0 := by
      simp only [sectorVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        countProj_mul_countProj k hz K' K]
      split_ifs with hKK
      · subst hKK; rfl
      · rw [Matrix.kronecker_zero, Matrix.zero_mulVec]
    rw [countWeight, hsec]
    split_ifs with hKK
    · rfl
    · simp
  simp_rw [hcw, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hK : k < K := by
      rw [Finset.mem_range] at hmem
      omega
    rw [countWeight_eq_zero k hz hK ξ, zero_mul]

theorem integrable_exp_gaussNormSq (k : ℕ) {s : ℝ} (hs : s < 1)
    (ξ : Z × TensorPowerProfile ι k → ℂ) :
    Integrable (fun g => Real.exp (s * gaussNormSq g)) (gaussNu k ξ) :=
  integrable_exp_gaussNormSq_aux k hs ξ (gaussNu k ξ) rfl continuous_gaussNormSq

/-- **MGF of `‖g‖²`**: a gamma variable of shape `|ι| + k` with mass `‖ξ‖²`. -/
theorem mgf_gaussNormSq (k : ℕ) {s : ℝ} (hs : s < 1) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    ProbabilityTheory.mgf gaussNormSq (gaussNu k ξ) s =
      (∑ i, ‖ξ i‖ ^ 2) * (1 - s) ^ (-((Fintype.card ι : ℝ) + k)) := by
  have hint : GaussTsIntegrable k (fun g : ι → ℂ => (Real.exp (s * gaussNormSq g) : ℂ)) := by
    have h := LAppGaussMGFAAux.gaussTsIntegrable_exp_sum k (fun _ : ι => s) (fun _ => hs)
    convert h using 2
    simp only [gaussNormSq, Finset.mul_sum]
  rw [ProbabilityTheory.mgf, integral_gaussNu_eq_inner k ξ hint, gaussTs_exp_trace k hs]
  have hkr : (1 : Matrix Z Z ℂ) ⊗ₖ
      ((((1 - s) ^ (-((Fintype.card ι : ℝ) + k)) : ℝ) : ℂ) •
        (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ)) =
      (((1 - s) ^ (-((Fintype.card ι : ℝ) + k)) : ℝ) : ℂ) • 1 := by
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
  rw [hkr, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    show (((1 - s) ^ (-((Fintype.card ι : ℝ) + k)) : ℝ) : ℂ) * (star ξ ⬝ᵥ ξ) =
      ((1 - s) ^ (-((Fintype.card ι : ℝ) + k)) * (star ξ ⬝ᵥ ξ).re : ℝ) +
      ((1 - s) ^ (-((Fintype.card ι : ℝ) + k)) * (star ξ ⬝ᵥ ξ).im : ℝ) * Complex.I by
        apply Complex.ext <;> simp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, LAppGaussMGFAAux.re_star_dotProduct_self, mul_comm]
  ring

/-! ### Tails -/

/-- **Directional tail (`direction_tail`, `[H13](4)`).** `z†Dz ≥ h + K₀ + u` needs a count
`K > K₀` or a gamma excess `u` over the shape `h + K ≤ h + K₀`. -/
theorem direction_tail (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (K₀ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    (gaussNu k ξ).real {g | (Fintype.card c : ℝ) + K₀ + u ≤ gaussDirVar z g} ≤
      ∑ K ∈ (Finset.range (k + 1)).filter (fun K => K₀ < K), countWeight k z K ξ +
        (∑ i, ‖ξ i‖ ^ 2) * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) := by
  haveI : Nonempty c := LAppGaussMGFAAux.nonempty_of_unit hz
  have hmeasD : Measurable (gaussDirVar z) := (continuous_gaussDirVar z).measurable
  let S : Set ℝ := Set.Ici ((Fintype.card c : ℝ) + K₀ + u)
  have hS : MeasurableSet S := measurableSet_Ici
  have hsplit : (gaussNu k ξ).real (gaussDirVar z ⁻¹' S) =
      ∑ K ∈ Finset.range (k + 1), (gaussNu k (sectorVec k z K ξ)).real (gaussDirVar z ⁻¹' S) := by
    have hmap := congrArg (fun μ : Measure ℝ => μ S) (map_gaussDirVar_gaussNu k hz ξ)
    dsimp only at hmap
    rw [Measure.map_apply hmeasD hS, Measure.coe_finsetSum, Finset.sum_apply] at hmap
    simp_rw [Measure.map_apply hmeasD hS] at hmap
    rw [measureReal_def, hmap, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  change (gaussNu k ξ).real (gaussDirVar z ⁻¹' S) ≤ _
  rw [hsplit, ← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun K => K₀ < K)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun K _ => ?_
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (gaussNu_sectorVec_real_univ k z K ξ)
  · have ha : (0 : ℝ) < (Fintype.card c : ℝ) + K₀ := by
      have hc : 0 < Fintype.card c := Fintype.card_pos
      positivity
    have htail : ∀ K ∈ (Finset.range (k + 1)).filter (fun K => ¬ K₀ < K),
        (gaussNu k (sectorVec k z K ξ)).real (gaussDirVar z ⁻¹' S) ≤
          countWeight k z K ξ *
            Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) := by
      intro K hK
      have hle : (K : ℝ) ≤ K₀ := by
        have h' : K ≤ K₀ := Nat.le_of_not_lt (Finset.mem_filter.mp hK).2
        exact_mod_cast h'
      refine gamma_upper_tail ha
        (fun s _ hs1 => integrable_exp_gaussDirVar k hz hs1 (sectorVec k z K ξ))
        (fun s hs0 hs1 => ?_) hu
      rw [mgf_gaussDirVar_sector k hz hs1 K ξ]
      refine mul_le_mul_of_nonneg_left ?_ (countWeight_nonneg k z K ξ)
      exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hs1) (by linarith) (by linarith)
    calc ∑ K ∈ (Finset.range (k + 1)).filter (fun K => ¬ K₀ < K),
            (gaussNu k (sectorVec k z K ξ)).real (gaussDirVar z ⁻¹' S)
        ≤ ∑ K ∈ (Finset.range (k + 1)).filter (fun K => ¬ K₀ < K),
            countWeight k z K ξ *
              Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) :=
          Finset.sum_le_sum htail
      _ = (∑ K ∈ (Finset.range (k + 1)).filter (fun K => ¬ K₀ < K), countWeight k z K ξ) *
            Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ K ∈ Finset.range (k + 1), countWeight k z K ξ) *
            Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => countWeight_nonneg k z _ ξ)
            (Real.exp_pos _).le
      _ = (∑ i, ‖ξ i‖ ^ 2) *
            Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) := by
          rw [sum_countWeight k hz ξ]

/-- **Trace tail (`trace_tail`, FL36)**: `‖g‖²` exceeds its shape `|ι| + k` by `u`. -/
theorem trace_tail (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    (gaussNu k ξ).real {g | (Fintype.card ι : ℝ) + k + u ≤ gaussNormSq g} ≤
      (∑ i, ‖ξ i‖ ^ 2) * Real.exp (-(u ^ 2 / (2 * ((Fintype.card ι : ℝ) + k + u)))) := by
  by_cases ha : (0 : ℝ) < (Fintype.card ι : ℝ) + k
  · exact gamma_upper_tail ha
      (fun s _ hs1 => integrable_exp_gaussNormSq k hs1 ξ)
      (fun s _ hs1 => (mgf_gaussNormSq k hs1 ξ).le) hu
  · have hc0 : Fintype.card ι = 0 := by
      have h : (Fintype.card ι : ℝ) + k = 0 :=
        le_antisymm (not_lt.mp ha) (by positivity)
      have hc : (Fintype.card ι : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact_mod_cast hc
    have hk0 : k = 0 := by
      have h : (Fintype.card ι : ℝ) + k = 0 :=
        le_antisymm (not_lt.mp ha) (by positivity)
      have hk : (k : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
      exact_mod_cast hk
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc0
    rcases hu.eq_or_lt with rfl | hupos
    · simp only [hc0, hk0, Nat.cast_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (gaussNu_real_univ k ξ)
    · have hempty : {g : ι → ℂ | (Fintype.card ι : ℝ) + k + u ≤ gaussNormSq g} = ∅ := by
        ext g
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le,
          hc0, hk0, Nat.cast_zero, add_zero, zero_add]
        have hg0 : gaussNormSq g = 0 := by simp [gaussNormSq, Finset.univ_eq_empty]
        rw [hg0]
        exact hupos
      rw [hempty, measureReal_empty]
      positivity

/-- **Trace tail for `D = gg†`** (FL36): `Tr D` exceeds its shape `h² + k` by `u`. -/
theorem trace_tail_gaussD (k : ℕ) (ξ : Z × TensorPowerProfile (c × c) k → ℂ) {u : ℝ}
    (hu : 0 ≤ u) :
    (gaussNu k ξ).real {g | (Fintype.card c : ℝ) ^ 2 + k + u ≤ ((gaussD g).trace).re} ≤
      (∑ i, ‖ξ i‖ ^ 2) *
        Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) ^ 2 + k + u)))) := by
  have h := trace_tail k ξ hu
  rw [Fintype.card_prod, Nat.cast_mul, ← sq] at h
  simpa only [trace_gaussD_eq_gaussNormSq, Complex.ofReal_re] using h

end

end Indefinite.LApp
