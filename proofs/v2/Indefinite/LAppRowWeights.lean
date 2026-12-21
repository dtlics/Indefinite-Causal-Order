import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Random row weights: keeping only distinct hidden rows

Paper: Appendix C (`app:locations`), subsection "Bounding the longer sequences"
(`app:sequences`, `sections/locations.tex`), the paragraph "Second, the hidden rows used
in (eq:haaribp) must be distinct".  The iterated Haar integration by parts `(eq:haaribp)` uses,
for each hidden matrix `M ∈ {X, Y, Z}`, a still unused hidden row at every step, so the expansion
produces *distinct-row sums*.  These are replaced by products of the random filters
`D̃_M = H_Mᴴ diag(z_k) H_M` (`‖D̃_M‖ ≤ 2`), where `H_M` holds the `r` hidden rows of the first `n`
columns and the `z_k = 2 e^{iθ_k}` are independent with angle density `(1 + cos θ)/(2π)`.
Their first moment is one and all higher positive moments vanish; the weights are never
conjugated, so averaging removes exactly the products that use a row more than once.

Plan: lower-bound appendix outline §5.1 `LAppRowWeights` (`rowWeight`, `rowWeight_moments`,
`select_distinct_rows`) and claim [L10](3) (§2.B); Tier C outline Part 5.6 (Wave 1,
imports only Mathlib).  Consumer: `LAppSequences` (and, through it, `LAppChangeOps`,
`LAppLongTerms`).

## Main definitions

* `rowWeight` : the angle law `(1 + cos θ)/(2π) dθ` on `(0, 2π]` (a probability measure);
* `rowZ θ = 2 e^{iθ}` : the weight;
* `rowWeightPi ι` : independent angles indexed by a finite type `ι` (product measure);
* `weightedDefect H z = Hᴴ * diagonal z * H`, `defectRow H k` (the rank-one contribution
  `conj (H k j) * H k l` of the hidden row `k`), and the random filter
  `rowFilter H θ = weightedDefect H (rowZ ∘ θ)`, i.e. the paper's `D̃_M`.

## Main statements

* `integral_rowZ_pow`, `rowWeight_moments` : `𝔼 z⁰ = 𝔼 z = 1`, `𝔼 z^j = 0` (`j ≥ 2`), `‖z‖ = 2`;
* `integral_prod_rowZ` : `𝔼 ∏_i z_{g i} = [g injective]` (the heart of the row filter);
* `select_distinct_rows` (the plan's statement), `select_distinct_rows_indexed`,
  `select_distinct_rows_multilinear` : averaging the multilinear expansion keeps exactly the
  distinct-row terms;
* `integral_multilinear_rowFilter`, `integral_prod_rowFilter_apply` : the same for products of
  the filters `D̃_M` of several matrices with independent weights;
  `integral_multilinear_rowFilter_of_injective` and `integral_rowFilter_apply` : when every matrix
  occurs once, the filters average to the defects `D_M = H_Mᴴ H_M`;
* `norm_rowFilter_le`, `norm_transpose_rowFilter_le` : `‖D̃_M‖ ≤ 2`, `‖D̃_Mᵀ‖ ≤ 2` for `‖H_M‖ ≤ 1`;
* `card_injective_rows`, `sum_distinct_rows_snoc` : the counting behind "average over the unused
  rows at each step" (the factors `1/(r - j)`).

## Conventions

* The paper takes the angles in `[0, 2π)`; we use `(0, 2π]` (`Set.Ioc`, as interval integrals do).
  The two laws coincide, the endpoints being Lebesgue-null.
* Several hidden matrices with independent weights (the paper's `X, Y, Z`) are handled by indexing
  the weights by `μ × ρ` (matrix label, hidden row): `rowWeightPi (μ × ρ)`.  The rows used by
  matrix `m` must then be distinct, which is injectivity of `i ↦ (lab i, k i)`.
* Expectations are Bochner integrals in a complete complex normed space `E` (in practice `E = ℂ`,
  i.e. entrywise, as the Tier C conventions recommend for matrices).
* Matrix norms are L2 operator norms (`open scoped Matrix.Norms.L2Operator`), opened only in the
  norm section.
-/

namespace Indefinite.LApp

noncomputable section

open MeasureTheory
open scoped Matrix

/-! ### The weight distribution -/

/-- The angle law of one row weight: density `(1 + cos θ)/(2π)` with respect to Lebesgue measure
on `(0, 2π]`.  (The paper takes `[0, 2π)`; the two laws coincide.) -/
def rowWeight : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
    fun θ => ENNReal.ofReal ((1 + Real.cos θ) / (2 * Real.pi))

/-- The row weight `z(θ) = 2 e^{iθ}`. -/
def rowZ (θ : ℝ) : ℂ := 2 * Complex.exp ((θ : ℂ) * Complex.I)

namespace LAppRowWeightsAux

/-- The density `(1 + cos θ)/(2π)` is nonnegative. -/
theorem rowWeight_density_nonneg (θ : ℝ) : 0 ≤ (1 + Real.cos θ) / (2 * Real.pi) :=
  div_nonneg (by linarith [Real.neg_one_le_cos θ]) (by positivity)

theorem measurable_rowWeight_density :
    Measurable fun θ : ℝ => ENNReal.ofReal ((1 + Real.cos θ) / (2 * Real.pi)) :=
  (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- `∫_0^{2π} (1 + cos θ)/(2π) dθ = 1`. -/
theorem intervalIntegral_rowWeight_density :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (1 + Real.cos θ) / (2 * Real.pi) = 1 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, integral_one, integral_cos,
    Real.sin_two_pi, Real.sin_zero]
  · simp only [sub_zero, sub_self, add_zero]
    exact div_self (by positivity)
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Integrals against `rowWeight` are interval integrals against the density. -/
theorem integral_rowWeight_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ θ, f θ ∂rowWeight =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ((1 + Real.cos θ) / (2 * Real.pi)) • f θ := by
  rw [rowWeight, integral_withDensity_eq_integral_toReal_smul measurable_rowWeight_density
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by positivity)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [ENNReal.toReal_ofReal (rowWeight_density_nonneg θ)]

/-- `∫_0^{2π} e^{ikθ} dθ = 2π [k = 0]` for `k ∈ ℕ`. -/
theorem integral_exp_nat_mul_I (k : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (((k : ℂ) * Complex.I) * θ) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_nat_mul_two_pi_mul_I k]
      congr 1
      push_cast
      ring
    rw [h1]
    simp

/-- The integrand of `𝔼 z^{m+1}` as a combination of characters:
`(1 + cos θ) (2 e^{iθ})^{m+1} = 2^{m+1} (e^{i(m+1)θ} + e^{i(m+2)θ}/2 + e^{imθ}/2)`. -/
theorem rowWeight_integrand (m : ℕ) (θ : ℝ) :
    ((1 + Real.cos θ) / (2 * Real.pi)) • rowZ θ ^ (m + 1) =
      (2 ^ (m + 1) / (2 * (Real.pi : ℂ))) *
        (Complex.exp ((((m + 1 : ℕ) : ℂ) * Complex.I) * θ) +
          1 / 2 * Complex.exp ((((m + 2 : ℕ) : ℂ) * Complex.I) * θ) +
          1 / 2 * Complex.exp ((((m : ℕ) : ℂ) * Complex.I) * θ)) := by
  have e : ∀ k : ℕ, Complex.exp (((k : ℂ) * Complex.I) * θ) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    ring_nf
  have hc : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) / 2 := by
    rw [Complex.cos, neg_mul, Complex.exp_neg]
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) = 1 :=
    inv_mul_cancel₀ (Complex.exp_ne_zero _)
  rw [e, e, e, rowZ, Complex.real_smul]
  push_cast
  rw [hc]
  linear_combination
    (2 ^ (m + 1) / (2 * (Real.pi : ℂ)) / 2 * Complex.exp ((θ : ℂ) * Complex.I) ^ m) * hinv

end LAppRowWeightsAux

/-- `rowWeight` has total mass `∫_0^{2π} (1 + cos θ)/(2π) dθ = 1`. -/
theorem rowWeight_univ : rowWeight Set.univ = 1 := by
  have hint : IntegrableOn (fun θ : ℝ => (1 + Real.cos θ) / (2 * Real.pi))
      (Set.Ioc 0 (2 * Real.pi)) :=
    (by fun_prop : Continuous fun θ : ℝ => (1 + Real.cos θ) / (2 * Real.pi)).integrableOn_Ioc
  rw [rowWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ LAppRowWeightsAux.rowWeight_density_nonneg),
    ← intervalIntegral.integral_of_le (by positivity),
    LAppRowWeightsAux.intervalIntegral_rowWeight_density, ENNReal.ofReal_one]

instance isProbabilityMeasure_rowWeight : IsProbabilityMeasure rowWeight :=
  ⟨rowWeight_univ⟩

/-- Independent row weights: one angle of law `rowWeight` for each index of the finite type `ι`. -/
def rowWeightPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => rowWeight

instance isProbabilityMeasure_rowWeightPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (rowWeightPi ι) := by
  unfold rowWeightPi
  infer_instance

@[simp]
theorem norm_rowZ (θ : ℝ) : ‖rowZ θ‖ = 2 := by
  simp [rowZ, Complex.norm_exp_ofReal_mul_I]

theorem continuous_rowZ : Continuous rowZ := by
  unfold rowZ
  fun_prop

/-- **Moments of one weight.** `𝔼 z⁰ = 𝔼 z = 1` and `𝔼 z^j = 0` for `j ≥ 2`
(`∫ e^{ijθ}(1 + cos θ) dθ` over a period vanishes unless `j ∈ {-1, 0, 1}`). -/
theorem integral_rowZ_pow (j : ℕ) :
    ∫ θ, rowZ θ ^ j ∂rowWeight = if j ≤ 1 then 1 else 0 := by
  rcases j with _ | m
  · simp
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [LAppRowWeightsAux.integral_rowWeight_eq]
    simp_rw [LAppRowWeightsAux.rowWeight_integrand m]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, LAppRowWeightsAux.integral_exp_nat_mul_I,
      LAppRowWeightsAux.integral_exp_nat_mul_I, LAppRowWeightsAux.integral_exp_nat_mul_I,
      if_neg (show m + 1 ≠ 0 by omega), if_neg (show m + 2 ≠ 0 by omega)]
    · rcases m with _ | m
      · rw [if_pos (show (0 : ℕ) = 0 from rfl), if_pos (show (0 : ℕ) + 1 ≤ 1 by omega),
          div_mul_eq_mul_div, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hπ)]
        ring
      · rw [if_neg (show m + 1 ≠ 0 by omega), if_neg (show ¬(m + 1 + 1 ≤ 1) by omega)]
        ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem integral_rowZ : ∫ θ, rowZ θ ∂rowWeight = 1 := by
  simpa using integral_rowZ_pow 1

/-- The plan's form of [L10](3): `𝔼 z = 1`, `𝔼 z^j = 0` for `j ≥ 2`, and `|z| = 2`. -/
theorem rowWeight_moments :
    (∫ θ, rowZ θ ∂rowWeight) = 1 ∧ (∀ j : ℕ, 2 ≤ j → ∫ θ, rowZ θ ^ j ∂rowWeight = 0) ∧
      ∀ θ, ‖rowZ θ‖ = 2 := by
  refine ⟨integral_rowZ, fun j hj => ?_, norm_rowZ⟩
  rw [integral_rowZ_pow, if_neg (by omega)]

/-! ### Products of independent weights -/

theorem integrable_rowZ_apply {ι : Type*} [Fintype ι] (k : ι) :
    Integrable (fun θ : ι → ℝ => rowZ (θ k)) (rowWeightPi ι) :=
  Integrable.of_bound (continuous_rowZ.comp (continuous_apply k)).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun θ => (norm_rowZ (θ k)).le)

theorem integrable_prod_rowZ {ι κ : Type*} [Fintype ι] [Fintype κ] (g : κ → ι) :
    Integrable (fun θ : ι → ℝ => ∏ i, rowZ (θ (g i))) (rowWeightPi ι) :=
  Integrable.of_bound
    (continuous_finsetProd _ fun i _ =>
      continuous_rowZ.comp (continuous_apply (g i))).aestronglyMeasurable
    (2 ^ Fintype.card κ) (Filter.Eventually.of_forall fun θ => by simp [norm_rowZ])

/-- **Distinct rows.** For independent weights, `𝔼 ∏_{i ∈ κ} z_{g i}` is `1` if the factors use
pairwise distinct weights (`g` injective) and `0` otherwise: grouping the factors by weight,
`𝔼 ∏_v z_v^{#g⁻¹(v)} = ∏_v 𝔼 z^{#g⁻¹(v)}`, and `𝔼 z^c = [c ≤ 1]`. -/
theorem integral_prod_rowZ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : κ → ι) :
    ∫ θ, ∏ i, rowZ (θ (g i)) ∂(rowWeightPi ι) = if Function.Injective g then 1 else 0 := by
  have h : ∀ θ : ι → ℝ, ∏ i, rowZ (θ (g i)) =
      ∏ v, rowZ (θ v) ^ (Finset.univ.filter fun i => g i = v).card := fun θ => by
    rw [← Finset.prod_fiberwise' Finset.univ g (fun v => rowZ (θ v))]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_const _
  simp_rw [h]
  rw [rowWeightPi, integral_fintype_prod_eq_prod
    (fun v t => rowZ t ^ (Finset.univ.filter fun i => g i = v).card)]
  simp_rw [integral_rowZ_pow]
  rw [Fintype.prod_boole]
  have key : (∀ v, (Finset.univ.filter fun i => g i = v).card ≤ 1) ↔ Function.Injective g := by
    constructor
    · intro hc a b hab
      exact Finset.card_le_one.mp (hc (g a)) a (by simp) b (by simp [hab])
    · intro hg v
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hg (ha.trans hb.symm)
  by_cases hg : Function.Injective g
  · rw [if_pos (key.2 hg), if_pos hg]
  · rw [if_neg (mt key.1 hg), if_neg hg]

/-- One weight of the family has mean one. -/
theorem integral_rowZ_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    ∫ θ, rowZ (θ k) ∂(rowWeightPi ι) = 1 := by
  simpa [Function.injective_of_subsingleton] using integral_prod_rowZ (ι := ι) fun _ : Unit => k

section Select

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Selecting distinct rows, indexed form.**  Factor `i` picks the row `k i ∈ ρ` and carries
the weight with index `w i (k i)`.  Averaging over the weights keeps exactly the row choices whose
weight indices are pairwise distinct. -/
theorem select_distinct_rows_indexed {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ρ] (w : κ → ρ → ι) (F : (κ → ρ) → E) :
    ∫ θ, (∑ k : κ → ρ, (∏ i, rowZ (θ (w i (k i)))) • F k) ∂(rowWeightPi ι) =
      ∑ k ∈ Finset.univ.filter (fun k : κ → ρ => Function.Injective fun i => w i (k i)), F k := by
  rw [integral_finsetSum _ fun k _ => (integrable_prod_rowZ fun i => w i (k i)).smul_const (F k)]
  simp_rw [integral_smul_const, integral_prod_rowZ, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_filter]

/-- **Selecting distinct rows** (the plan's `select_distinct_rows`):
`𝔼 Σ_k (∏_i z_{k i}) • F k = Σ_{k injective} F k`. -/
theorem select_distinct_rows {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (F : (κ → ι) → E) :
    ∫ θ, (∑ k : κ → ι, (∏ i, rowZ (θ (k i))) • F k) ∂(rowWeightPi ι) =
      ∑ k ∈ Finset.univ.filter (fun k : κ → ι => Function.Injective k), F k :=
  select_distinct_rows_indexed (fun _ x => x) F

/-- **Selecting distinct rows, multilinear form.**  For a multilinear `T`, averaging
`T(Σ_k z_{w 1 k} R 1 k, …, Σ_k z_{w J k} R J k)` over the weights keeps exactly the terms
`T(R 1 (k 1), …, R J (k J))` whose weight indices `w i (k i)` are pairwise distinct. -/
theorem select_distinct_rows_multilinear {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ρ] {M : κ → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)]
    (w : κ → ρ → ι) (T : MultilinearMap ℂ M E) (R : (i : κ) → ρ → M i) :
    ∫ θ, T (fun i => ∑ k, rowZ (θ (w i k)) • R i k) ∂(rowWeightPi ι) =
      ∑ k ∈ Finset.univ.filter (fun k : κ → ρ => Function.Injective fun i => w i (k i)),
        T (fun i => R i (k i)) := by
  have h : ∀ θ : ι → ℝ, T (fun i => ∑ k, rowZ (θ (w i k)) • R i k) =
      ∑ k : κ → ρ, (∏ i, rowZ (θ (w i (k i)))) • T (fun i => R i (k i)) := fun θ => by
    rw [T.map_sum]
    exact Finset.sum_congr rfl fun k _ => T.map_smul_univ _ _
  simp_rw [h]
  exact select_distinct_rows_indexed w fun k => T fun i => R i (k i)

end Select

/-! ### Counting distinct rows -/

/-- There are `r (r - 1) ⋯ (r - J + 1)` ways to choose `J` distinct rows among `r`. -/
theorem card_injective_rows {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ]
    [DecidableEq ρ] :
    (Finset.univ.filter fun k : κ → ρ => Function.Injective k).card =
      (Fintype.card ρ).descFactorial (Fintype.card κ) := by
  rw [← Fintype.card_embedding_eq, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding κ ρ)

/-- **Unused rows, one step at a time.**  A sum over the row choices of `J + 1` successive steps
with pairwise distinct weight indices is the iterated sum in which step `J` ranges over the rows
`x` whose weight index differs from those of the earlier steps (the paper's "average
`(eq:haaribp)` over unused rows at each step"; with `w i x = (lab i, x)` these are the rows of the
matrix `lab J` not used before). -/
theorem sum_distinct_rows_snoc {ι ρ M : Type*} [Fintype ρ] [DecidableEq ρ] [DecidableEq ι]
    [AddCommMonoid M] (J : ℕ) (w : Fin (J + 1) → ρ → ι) (F : (Fin (J + 1) → ρ) → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (J + 1) → ρ => Function.Injective fun i => w i (k i)),
        F k =
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin J → ρ => Function.Injective fun i => w i.castSucc (k i)),
        ∑ x ∈ Finset.univ.filter
            (fun x : ρ => ∀ i : Fin J, w i.castSucc (k i) ≠ w (Fin.last J) x),
          F (Fin.snoc (α := fun _ => ρ) k x) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun k _ => (⟨Fin.init k, k (Fin.last J)⟩ : (_ : Fin J → ρ) × ρ))
    (fun p _ => Fin.snoc (α := fun _ => ρ) p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨fun a b hab => Fin.castSucc_injective J (hk hab), fun i h => ?_⟩
    exact Fin.castSucc_ne_last i (hk h)
  · rintro ⟨k, x⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hk, hx⟩ := hp
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hx b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hx a)
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hk hab)
  · intro k _
    exact Fin.snoc_init_self k
  · rintro ⟨k, x⟩ _
    simp only [Fin.init_snoc, Fin.snoc_last]
  · intro k _
    simp only [Fin.snoc_init_self]

/-! ### The filters `D̃_M = H_Mᴴ diag(z) H_M` -/

section Filter

variable {ρ n : Type*} [Fintype ρ] [DecidableEq ρ]

/-- The weighted defect `Hᴴ diag(z) H` of the hidden rows `H` (rows `ρ`, columns `n`).  With
`z = 1` it is the defect `D_M = Hᴴ H`; with `z = rowZ ∘ θ` it is the paper's filter `D̃_M`. -/
def weightedDefect (H : Matrix ρ n ℂ) (z : ρ → ℂ) : Matrix n n ℂ :=
  Hᴴ * Matrix.diagonal z * H

/-- The contribution of the hidden row `k` to the defect: `(defectRow H k) j l = conj (H k j) H k l`,
the factor `conj (M̂_{kj}) M̂_{kl}` of `(eq:haaribp)`. -/
def defectRow (H : Matrix ρ n ℂ) (k : ρ) : Matrix n n ℂ :=
  Matrix.of fun j l => star (H k j) * H k l

/-- The random filter `D̃_M = Hᴴ diag(z_k) H` with weights `z_k = rowZ (θ k)`. -/
def rowFilter (H : Matrix ρ n ℂ) (θ : ρ → ℝ) : Matrix n n ℂ :=
  weightedDefect H fun k => rowZ (θ k)

theorem weightedDefect_apply (H : Matrix ρ n ℂ) (z : ρ → ℂ) (j l : n) :
    weightedDefect H z j l = ∑ k, star (H k j) * z k * H k l := by
  rw [weightedDefect, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

omit [Fintype ρ] [DecidableEq ρ] in
@[simp]
theorem defectRow_apply (H : Matrix ρ n ℂ) (k : ρ) (j l : n) :
    defectRow H k j l = star (H k j) * H k l :=
  rfl

theorem weightedDefect_eq_sum (H : Matrix ρ n ℂ) (z : ρ → ℂ) :
    weightedDefect H z = ∑ k, z k • defectRow H k := by
  ext j l
  rw [weightedDefect_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, defectRow_apply, smul_eq_mul]
  ring

theorem weightedDefect_one (H : Matrix ρ n ℂ) : weightedDefect H (fun _ => 1) = Hᴴ * H := by
  rw [weightedDefect, Matrix.diagonal_one, Matrix.mul_one]

theorem sum_defectRow (H : Matrix ρ n ℂ) : ∑ k, defectRow H k = Hᴴ * H := by
  rw [← weightedDefect_one, weightedDefect_eq_sum]
  simp

/-- Transposing a weighted defect conjugates the hidden rows entrywise. -/
theorem transpose_weightedDefect (H : Matrix ρ n ℂ) (z : ρ → ℂ) :
    (weightedDefect H z)ᵀ = weightedDefect (H.map star) z := by
  ext j l
  rw [Matrix.transpose_apply, weightedDefect_apply, weightedDefect_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply, star_star]
  ring

end Filter

namespace LAppRowWeightsAux

open scoped Matrix.Norms.L2Operator in
/-- Entrywise conjugation does not increase the L2 operator norm. -/
private theorem norm_map_star_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A.map star‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (A.map star)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hy : ‖(WithLp.toLp 2 fun j => star (x j) : EuclideanSpace ℂ n)‖ = ‖x‖ := by
    simp only [EuclideanSpace.norm_eq, norm_star]
  have hA := A.l2_opNorm_mulVec (WithLp.toLp 2 fun j => star (x j) : EuclideanSpace ℂ n)
  rw [hy] at hA
  refine le_trans (le_of_eq ?_) hA
  simp only [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  show ‖∑ j, star (A i j) * x j‖ = ‖∑ j, A i j * star (x j)‖
  rw [← norm_star (∑ j, A i j * star (x j)), star_sum]
  simp only [star_mul', star_star]

open scoped Matrix.Norms.L2Operator in
/-- Entrywise conjugation preserves the L2 operator norm (`Ā x = conj (A (conj x))`). -/
theorem norm_map_star {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A.map star‖ = ‖A‖ := by
  refine le_antisymm (norm_map_star_le A) ?_
  have h := norm_map_star_le (A.map star)
  have e : (A.map star).map star = A := by
    ext i j
    simp
  rwa [e] at h

end LAppRowWeightsAux

section Norm

open scoped Matrix.Norms.L2Operator

variable {ρ n : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype n] [DecidableEq n]

/-- `‖Hᴴ diag(z) H‖ ≤ 2` for a contraction `H` and weights of modulus at most `2`. -/
theorem norm_weightedDefect_le (H : Matrix ρ n ℂ) (z : ρ → ℂ) (hH : ‖H‖ ≤ 1)
    (hz : ∀ k, ‖z k‖ ≤ 2) : ‖weightedDefect H z‖ ≤ 2 := by
  have hd : ‖Matrix.diagonal z‖ ≤ 2 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 hz
  calc ‖weightedDefect H z‖ ≤ ‖Hᴴ * Matrix.diagonal z‖ * ‖H‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Hᴴ‖ * ‖Matrix.diagonal z‖ * ‖H‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 2 * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
    _ = 2 := by norm_num

theorem norm_transpose_weightedDefect_le (H : Matrix ρ n ℂ) (z : ρ → ℂ) (hH : ‖H‖ ≤ 1)
    (hz : ∀ k, ‖z k‖ ≤ 2) : ‖(weightedDefect H z)ᵀ‖ ≤ 2 := by
  rw [transpose_weightedDefect]
  exact norm_weightedDefect_le _ _ ((LAppRowWeightsAux.norm_map_star H).le.trans hH) hz

/-- `‖D̃_M‖ ≤ 2` (`locations.tex`, `app:sequences`). -/
theorem norm_rowFilter_le (H : Matrix ρ n ℂ) (hH : ‖H‖ ≤ 1) (θ : ρ → ℝ) :
    ‖rowFilter H θ‖ ≤ 2 :=
  norm_weightedDefect_le H _ hH fun k => (norm_rowZ (θ k)).le

/-- `‖D̃_Mᵀ‖ ≤ 2`: the filter is applied as `I ⊗ D̃_Mᵀ` to the auxiliary indices. -/
theorem norm_transpose_rowFilter_le (H : Matrix ρ n ℂ) (hH : ‖H‖ ≤ 1) (θ : ρ → ℝ) :
    ‖(rowFilter H θ)ᵀ‖ ≤ 2 :=
  norm_transpose_weightedDefect_le H _ hH fun k => (norm_rowZ (θ k)).le

end Norm

/-! ### Averages of products of filters -/

section FilterIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- One filter averages to the defect: `𝔼 D̃_M = D_M = H_Mᴴ H_M` (entrywise). -/
theorem integral_rowFilter_apply {ρ n : Type*} [Fintype ρ] [DecidableEq ρ] (H : Matrix ρ n ℂ)
    (j l : n) : ∫ θ, rowFilter H θ j l ∂(rowWeightPi ρ) = (Hᴴ * H) j l := by
  simp only [rowFilter, weightedDefect_apply]
  rw [integral_finsetSum _ fun k _ =>
    ((integrable_rowZ_apply k).const_mul (star (H k j))).mul_const (H k l), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul, integral_rowZ_apply, mul_one,
    Matrix.conjTranspose_apply]

/-- **Products of filter entries.**  Factor `i` is an entry of the filter of the matrix `lab i`
(weights indexed by `(matrix, row)`, independent across matrices).  Averaging gives the sum, over
row choices that never reuse a row of the same matrix, of the products
`∏_i conj (H_{k i, a i}) H_{k i, b i}`: the distinct-row sums of the iterated `(eq:haaribp)`. -/
theorem integral_prod_rowFilter_apply {μ ρ n κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (lab : κ → μ) (H : μ → Matrix ρ n ℂ)
    (a b : κ → n) :
    ∫ θ, (∏ i, rowFilter (H (lab i)) (fun k => θ (lab i, k)) (a i) (b i))
        ∂(rowWeightPi (μ × ρ)) =
      ∑ k ∈ Finset.univ.filter (fun k : κ → ρ => Function.Injective fun i => (lab i, k i)),
        ∏ i, star (H (lab i) (k i) (a i)) * H (lab i) (k i) (b i) := by
  have h : ∀ θ : μ × ρ → ℝ, ∏ i, rowFilter (H (lab i)) (fun k => θ (lab i, k)) (a i) (b i) =
      ∑ k : κ → ρ, (∏ i, rowZ (θ (lab i, k i))) •
        ∏ i, star (H (lab i) (k i) (a i)) * H (lab i) (k i) (b i) := fun θ => by
    simp only [rowFilter, weightedDefect_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  simp_rw [h]
  exact select_distinct_rows_indexed (fun i k => (lab i, k))
    fun k => ∏ i, star (H (lab i) (k i) (a i)) * H (lab i) (k i) (b i)

/-- **Products of filters, multilinear form** (several matrices with independent weights).
For `T` multilinear in the `J` filters, `𝔼 T(D̃_{lab 1}, …, D̃_{lab J})` is the sum of
`T(defectRow_{k 1}, …, defectRow_{k J})` over the row choices that never reuse a row of the same
matrix. -/
theorem integral_multilinear_rowFilter {μ ρ n κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (lab : κ → μ) (H : μ → Matrix ρ n ℂ)
    (T : MultilinearMap ℂ (fun _ : κ => Matrix n n ℂ) E) :
    ∫ θ, T (fun i => rowFilter (H (lab i)) fun k => θ (lab i, k)) ∂(rowWeightPi (μ × ρ)) =
      ∑ k ∈ Finset.univ.filter (fun k : κ → ρ => Function.Injective fun i => (lab i, k i)),
        T (fun i => defectRow (H (lab i)) (k i)) := by
  simp only [rowFilter, weightedDefect_eq_sum]
  exact select_distinct_rows_multilinear (fun i k => (lab i, k)) T
    fun i k => defectRow (H (lab i)) k

/-- **Products of filters of one matrix.** -/
theorem integral_multilinear_rowFilter_single {ρ n κ : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [DecidableEq κ] (H : Matrix ρ n ℂ)
    (T : MultilinearMap ℂ (fun _ : κ => Matrix n n ℂ) E) :
    ∫ θ, T (fun _ => rowFilter H θ) ∂(rowWeightPi ρ) =
      ∑ k ∈ Finset.univ.filter (fun k : κ → ρ => Function.Injective k),
        T (fun i => defectRow H (k i)) := by
  simp only [rowFilter, weightedDefect_eq_sum]
  exact select_distinct_rows_multilinear (fun _ k => k) T fun _ k => defectRow H k

/-- When every matrix occurs once (`lab` injective, as in the shortest sequence `(eq:shortest)`),
the filters average to the defects: `𝔼 T(D̃_{lab 1}, …) = T(D_{lab 1}, …)`. -/
theorem integral_multilinear_rowFilter_of_injective {μ ρ n κ : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (lab : κ → μ)
    (hlab : Function.Injective lab) (H : μ → Matrix ρ n ℂ)
    (T : MultilinearMap ℂ (fun _ : κ => Matrix n n ℂ) E) :
    ∫ θ, T (fun i => rowFilter (H (lab i)) fun k => θ (lab i, k)) ∂(rowWeightPi (μ × ρ)) =
      T (fun i => (H (lab i))ᴴ * H (lab i)) := by
  have hinj : ∀ k : κ → ρ, Function.Injective fun i => (lab i, k i) :=
    fun k i i' h => hlab (congrArg Prod.fst h)
  rw [integral_multilinear_rowFilter, Finset.filter_true_of_mem fun k _ => hinj k]
  simp_rw [← sum_defectRow]
  rw [T.map_sum]

end FilterIntegrals

end

end Indefinite.LApp
