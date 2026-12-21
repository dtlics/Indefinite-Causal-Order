import Indefinite.LAppSupply
import Indefinite.LAppGaussMGF
import Indefinite.LAppNet
import Indefinite.LAppChernoff

/-!
# Concentration of the supply generator `A_l` and `M(g)` (`eq:gen`, `[H25]`)

Tier C module `LAppGenerator` (claim `[H25]`).

**Paper.** Appendix E (`sampling.tex`), subsection `app:supply` ("Averaging a derivative over Pauli
directions"), final paragraph and equation `eq:gen`:
* "Normalize `ρ^{1/2} q(g)` and draw `g` with density equal to its squared norm relative to `μ`."
  This is the supply probability measure `supplyMeasure l = gaussNu l (supplyPurif l)` for `l`
  pairs drawn from the Haar supply (`l = m` or `2m`).
* "For `l = m` or `2m` pairs drawn from the Haar supply, let `D_l` be the matrix of the Gaussian
  measurement on these pairs, so `D_{2m} = D`. Every directional quadratic form in `D_l` has gamma
  shape `n + Bin(l, 1/n)` in the mixture of Appendix `app:counts`, since the retained halves average
  to `(I/n)^{⊗l}`."
* "Write `A_l = D_l - (n + l/n) I`. Binomial and gamma concentration followed by a net give, for
  sufficiently large `u`,
  `Pr{‖A_l‖ > u √m} ≤ C e^{-c u n}`, `Pr{‖M(g)‖ > 2 u √b} ≤ C e^{-c u n}` (`eq:gen`)."
* Subsection `app:reserve` (`eq:reserve`): the excess `E[(‖A_m‖/√m - u)_+] ≤ C e^{-c u n}` controls
  the reserve bias `E r_i`.
* Appendix F (`unequal.tex`): for `V` at `B` the same net bound applies to `2ℓ` Bell pairs with
  `ℓ = β N ≥ N = n²`, giving `‖M(g)‖ = O(√β)`.

**Plan.**
* lower-bound appendix outline:
  * claim `[H25]` (Part 1.D) and its proof steps (1)–(4) (Part 2.D): (1) directional shape
    `n + Bin(l, 1/n)`, (2) binomial and gamma Chernoff at deviation `u √m` using `l ≤ 2m`,
    `√m ≥ n`, `m n / l ≥ n/2`, (3) `1/4`-net, (4) `‖M(g)‖ ≤ 2 ‖A_{2m}‖ / n`, `√m / n = √b`;
  * §5.4 entry `LAppGenerator` (`gen_tail`, `M_tail`) and consumer `LAppReserve` (`[H26]`,
    `reserve_bias`, `eq:reserve`).
* Tier C outline: Part 5.8 (row `LAppGenerator`: imports `LAppSupply`, `LAppGaussMGF`,
  `LAppNet`, `LAppChernoff`), Part 6 rows X4, X5, X7.

## Names (plan or paper → Lean)

| plan or paper | here |
|---|---|
| `u₀` | `genU0` (`= 60`) |
| supply measure for `l` pairs | `supplyMeasure l` (`= gaussNu l (supplyPurif l)`) |
| `D_l = g g†`, `M(g) = (D - av(D) I)/n` | `gaussD g` (`LAppGaussMoments`), `supplyM g` (`LAppSupplyA`) |
| `A_l = D_l - (n + l/n) I` | `supplyA l g` |
| directional shape `n + Bin(l, 1/n)` | `countWeight_supplyPurif`, `mgf_gaussDirVar_supplyMeasure` |
| `gen_tail` (`eq:gen`, first bound) | `gen_tail` (for all `l ≤ 2m` and `n² ≤ m`) |
| `M_tail` (`eq:gen`, second bound) | `M_tail` (with `m = b n²`, `1 ≤ b`), `M_tail_div` (with `√m / n`) |
| `E[(‖A_m‖/√m - u)_+] ≤ C e^{-c u n}` | `integral_excess_supplyA_le` |
| tail / full second moment of `‖M(g)‖` | `integral_sq_supplyM_tail_le`, `integral_sq_supplyM_le` |

## Conventions

* `c : Type` is the leg type (`n = Fintype.card c`), matching `LAppSupply` and `LAppSupplyA`.
  Operator norms on `Matrix c c ℂ` use the project scope `Matrix.Norms.L2Operator` (`LAppNet`).
* `supplyMeasure l` is a probability measure (`isProbabilityMeasure_supplyMeasure`) for `[Nonempty c]`.
  `integral_supplyMeasure` converts integrals against `supplyMeasure l` to integrals against
  `cgaussPi (c × c)` with the density `‖ρ_l^{1/2} q_l(g)‖²`, matching `LAppSupply.eq_deriv_pauli`.
* Constants are explicit: `genU0 = 60`, prefactor `2`, decay rate `1 / 12` (so `2 exp(-u n / 12)`).
  Every tail bound requires only `n² ≤ m` (`N ≤ m`) and `l ≤ 2m`, so it covers both `l = m` and
  `l = 2m` for box `A` (`m = b N`) and `2ℓ` for box `B` (`ℓ = β N ≥ N`) in the two-list setting.

## Consumers

* `LAppReserve` (`[H26]`):
  * `supplyMeasure m`, `supplyA m`, `gaussTs_supplyA_apply` and `gaussTIntegrable_supplyA` for the
    first-moment identity `σ_i - p_i I/n = m⁻¹ E[1_{B_i} A_m | g, past]`;
  * `gen_tail` and `integral_excess_supplyA_le` for `E r_i ≤ C e^{-c u n}` (`eq:reserve`);
  * `supplyM_isHermitian`, `supplyM_trace` for the normalized Hermitian contraction
    `M(g) / max 1 ‖M(g)‖`.
* `LAppDerivUV` (`[H27]`):
  * `supplyMeasure (2 * m)`, `integral_supplyMeasure`, `M_tail` / `M_tail_div`,
    `integral_sq_supplyM_tail_le`, `integral_sq_supplyM_le`, and `integrable_norm_supplyM_pow`.

## Proof routes

* `norm_supplyM_le`: trivial if `IsEmpty c`. For `[Nonempty c]`, rewrite `supplyM` with
  `supplyM_eq_supplyA_sub_av`. Bound `‖A.trace‖ ≤ n ‖A‖` entrywise using unit basis vectors
  `e i = EuclideanSpace.single i 1` (`‖A i i‖ = ‖inner (e i) (toEuclideanCLM A (e i))‖ ≤ ‖A‖`),
  so `‖n⁻¹ * A.trace‖ ≤ ‖A‖`, and `‖(1 : Matrix c c ℂ)‖ ≤ 1`; triangle inequality gives
  `‖A - av(A) 1‖ ≤ 2 ‖A‖`, then scale by `n⁻¹`.
* `countWeight_supplyPurif` (`[H25](1)`): for `K > l` both sides are `0` (`countWeight_eq_zero`,
  `Nat.choose_eq_zero_of_lt`). For `K ≤ l`, cast to `ℂ`, use `countWeight_eq_inner` and
  `inner_kronecker_supplyPurif` to get `(countProj l z K * supplyState l).trace`. Pick `i₀ : c`,
  choose `V` with column `i₀` equal to `z` (`exists_unitary_col`), rewrite `countProj` with
  `countProj_eq_conj`, cycle the trace and apply `supplyState_conj_retained` with `legUnitary V`
  to get `∑ p, (if retainedCount p i₀ = K then 1 else 0) * supplyState l p p`. Apply
  `sum_retainedCount_supplyState`: the number of words `w : Fin l → c` with `K` entries equal to
  `i₀` is `l.choose K * (n - 1)^(l - K)` (partition by `S = {t | w t = i₀}` of size `K`; on `Sᶜ`
  there are `n - 1` choices per coordinate). Divide by `n^l`.
* `mgf_gaussDirVar_supplyMeasure`: `mgf_gaussDirVar` with `countWeight_supplyPurif`; split
  `(1 - s)^(-(n + K)) = (1 - s)^(-n) * ((1 - s)⁻¹)^K` (`Real.rpow_add` for `1 - s > 0`,
  `Real.rpow_neg`, `Real.rpow_natCast`, `inv_pow`), pull out `(1 - s)^(-n)`, and recognize the
  binomial sum with `add_pow`.
* `directional_tail_supplyA` (`[H25](2)`): apply `gamma_binomial_tail` (`LAppChernoff`) with
  `h = n`, `q = n⁻¹`, `M = 1`, `X = gaussDirVar (WithLp.ofLp z)`, using
  `integrable_exp_gaussDirVar` (for `|s| < 1` we have `s < 1`) and `mgf_gaussDirVar_supplyMeasure`.
  Identify `|reQuad (supplyA l g) z| = |gaussDirVar (WithLp.ofLp z) g - (n + l * n⁻¹)|` via
  `reQuad_supplyA` and `hz`.
* `gen_tail` (`[H25](2)–(3)`): apply `measure_lt_norm_le_sum` (`LAppNet`, with `G = Set.univ`,
  `supplyA_isHermitian`, `t = u √m ≥ 0`), convert to `.real` (`supplyMeasure` is finite), and
  bound each summand by `directional_tail_supplyA` at `t / 2` (monotone from `<` to `≤`).
  Exponent check: from `n ≥ 1`, `n² ≤ m`, `l ≤ 2m` and `60 ≤ u`, we have `n ≤ m/n`, `2l/n ≤ 4m/n`,
  `u√m/2 ≤ (u/2)(m/n)`, so `n + 2l/n + u√m/2 ≤ (5 + u/2)(m/n) ≤ (3/4) u (m/n)`, hence
  `(t/2)² / (2(n + 2l/n + t/2)) ≥ u n / 6`. Bound `(sphereNet c).card ≤ exp(5 n)` by
  `card_sphereNet_le_exp`; since `60 ≤ u`, `5 n - u n / 6 ≤ -u n / 12`.
* `integrable_norm_supplyA_pow`: show `‖gaussD g‖ ≤ gaussNormSq g` (from
  `exists_unit_abs_reQuad_eq_norm`, `gaussDirVar_nonneg`, `gaussDirVar_le_gaussNormSq`), so
  `‖supplyA l g‖ ≤ gaussNormSq g + (n + l / n)`. Use `integral_supplyMeasure` /
  `integrable_withDensity_iff` and bound the density `∑ p, ‖(supplySqrt l *ᵥ gaussQ l g) p‖ ^ 2`
  polynomially in `1 + gaussNormSq g` (`norm_gaussQ_le` from `LAppGaussRes`), then
  `integrable_cgaussPi_of_norm_le_poly`. `integrable_norm_supplyM_pow` follows from
  `integrable_norm_supplyA_pow` and `norm_supplyM_le` by domination.
* `integral_excess_supplyA_le`: layer cake (`MeasureTheory.lintegral_eq_lintegral_meas_lt` /
  `integral_eq_lintegral_of_nonneg_ae`) for `X g = max (‖supplyA l g‖ / √m - u) 0 ≥ 0`:
  for `t > 0`, `{g | t < X g} = {g | (u + t) √m < ‖supplyA l g‖}`, bounded by
  `2 exp(-(u + t) n / 12)` from `gen_tail` (since `u + t ≥ genU0`). Integrate
  `∫_0^∞ exp(-n t / 12) dt = 12 / n`.
* `integral_sq_supplyM_tail_le`: let `s = 2 √m / n > 0` and `Y g = ‖supplyM g‖ / s`. On `{u < Y}`,
  `Y² = u² + (Y² - u²)₊`; layer cake on `(Y² - u²)₊` (with `t ↦ t² - u²` on `(u, ∞)`) gives
  `∫_{u < Y} Y² = u² μ{u < Y} + ∫_u^∞ 2 t μ{t < Y} dt ≤ 2 u² e^{-un/12} + ∫_u^∞ 4 t e^{-tn/12} dt
  = (2 u² + 48 u / n + 576 / n²) e^{-un/12} ≤ 4 u² e^{-un/12}` (using `n ≥ 1` and `u ≥ 60`), then
  multiply by `s² = 4 m / n²`.
* `integral_sq_supplyM_le`: split the integral over `S = {g | 2 * genU0 * (√m / n) < ‖supplyM g‖}`
  and `Sᶜ` (`integral_add_compl` with `integrable_norm_supplyM_pow` and `isOpen_lt.measurableSet`).
  On `Sᶜ`, `‖supplyM g‖² ≤ 14400 m / n²` and `supplyMeasure` has mass `1`; on `S`,
  `integral_sq_supplyM_tail_le` at `u = genU0 = 60` gives `≤ 57600 (m / n²) exp(-5 n) ≤ 57600 m / n²`.

Private helpers, if any, go in the namespace `Indefinite.LApp.LAppGeneratorAux`.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {c : Type} [Fintype c] [DecidableEq c]

/-! ### Constants and definitions -/

/-- Absolute threshold `u₀ = 60` for the generator tail bounds `eq:gen` (`[H25]`). -/
def genU0 : ℝ := 60

theorem genU0_eq : genU0 = 60 := rfl

/-- The supply probability measure on `c × c → ℂ` for `l` Haar Bell pairs (`app:supply`):
density `‖ρ_l^{1/2} q_l(g)‖²` relative to `cgaussPi (c × c)`, realized as
`gaussNu l (supplyPurif l)`. -/
def supplyMeasure [Nonempty c] (l : ℕ) : Measure (c × c → ℂ) :=
  gaussNu l (supplyPurif (c := c) l)

instance isFiniteMeasure_supplyMeasure [Nonempty c] (l : ℕ) :
    IsFiniteMeasure (supplyMeasure (c := c) l) :=
  isFiniteMeasure_gaussNu l _

theorem supplyMeasure_real_univ [Nonempty c] (l : ℕ) :
    (supplyMeasure (c := c) l).real Set.univ = 1 := by
  rw [supplyMeasure, gaussNu_real_univ, sum_normSq_supplyPurif]

instance isProbabilityMeasure_supplyMeasure [Nonempty c] (l : ℕ) :
    IsProbabilityMeasure (supplyMeasure (c := c) l) :=
  ⟨by
    have h := supplyMeasure_real_univ (c := c) l
    rw [measureReal_def] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h⟩

/-- Explicit density of the supply measure: `‖ρ_l^{1/2} q_l(g)‖²` relative to `cgaussPi`. -/
theorem supplyMeasure_eq_withDensity [Nonempty c] (l : ℕ) :
    supplyMeasure (c := c) l =
      (cgaussPi (c × c)).withDensity fun g =>
        ENNReal.ofReal (∑ p, ‖(supplySqrt l *ᵥ gaussQ l g) p‖ ^ 2) := by
  simp only [supplyMeasure, gaussNu, sum_normSq_gaussBra_supplyPurif]

/-- Integrating against `supplyMeasure l` is integrating against `cgaussPi` with density
`‖ρ_l^{1/2} q_l(g)‖²` (matches the right side of `LAppSupply.eq_deriv_pauli`). -/
theorem integral_supplyMeasure [Nonempty c] (l : ℕ) (F : (c × c → ℂ) → ℝ) :
    ∫ g, F g ∂supplyMeasure (c := c) l =
      ∫ g, (∑ p, ‖(supplySqrt l *ᵥ gaussQ l g) p‖ ^ 2) * F g ∂cgaussPi (c × c) := by
  rw [supplyMeasure, integral_gaussNu]
  simp only [sum_normSq_gaussBra_supplyPurif]

/-- The centered generator matrix `A_l = D_l - (n + l / n) I` (`app:supply`, `[H25]`),
where `D_l = g g† = gaussD g` and `n = card c`. -/
def supplyA (l : ℕ) (g : c × c → ℂ) : Matrix c c ℂ :=
  gaussD g - ((Fintype.card c : ℝ) + (l : ℝ) / (Fintype.card c : ℝ)) • (1 : Matrix c c ℂ)

/-! ### Basic properties of `supplyA` and `supplyM` -/

theorem supplyA_isHermitian (l : ℕ) (g : c × c → ℂ) : (supplyA l g).IsHermitian := by
  refine (gaussD_posSemidef g).isHermitian.sub ?_
  show (((Fintype.card c : ℝ) + (l : ℝ) / (Fintype.card c : ℝ)) • (1 : Matrix c c ℂ))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]

/-- The quadratic form of `A_l` in terms of the directional variable `z† D z`. -/
theorem reQuad_supplyA (l : ℕ) (g : c × c → ℂ) (z : EuclideanSpace ℂ c) :
    reQuad (supplyA l g) z =
      gaussDirVar (WithLp.ofLp z) g -
        ((Fintype.card c : ℝ) + (l : ℝ) / (Fintype.card c : ℝ)) * ‖z‖ ^ 2 := by
  rw [supplyA, reQuad_sub, reQuad_smul, reQuad_one]
  rfl

theorem gaussTIntegrable_supplyA (l : ℕ) : GaussTIntegrable l (supplyA (c := c) l) :=
  (gaussTIntegrable_gaussD l).sub (gaussTIntegrable_const l _)

/-- **First moment of `A_l`** (for `LAppReserve`, `[H26](2)`):
`𝒯((A_l)_{ij}) = dΓ(|j⟩⟨i| ⊗ 1) - (l/n) δ_{ij} I`. On a symmetric state of `l` pairs this gives
`l (σ - p I / n)` entrywise. -/
theorem gaussTs_supplyA_apply (l : ℕ) (i j : c) :
    gaussTs l (fun g => supplyA l g i j) =
      symOneBody l (Matrix.single j i (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) -
        ((l : ℂ) / (Fintype.card c : ℂ) * (if i = j then 1 else 0)) • 1 := by
  have hfn : (fun g : c × c → ℂ => supplyA l g i j) = fun g =>
      (gaussD g i j - (Fintype.card c : ℂ) * (if j = i then 1 else 0)) -
        ((l : ℂ) / (Fintype.card c : ℂ) * (if i = j then 1 else 0)) := by
    funext g
    simp only [supplyA, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hint : GaussTsIntegrable l fun g : c × c → ℂ =>
      gaussD g i j - (Fintype.card c : ℂ) * (if j = i then 1 else 0) :=
    (gaussTsIntegrable_gaussD_apply l i j).sub (gaussTsIntegrable_const l _)
  rw [hfn, gaussTs_sub hint (gaussTsIntegrable_const l _), gaussTs_entry_D l j i, gaussTs_const]

theorem supplyM_isHermitian (g : c × c → ℂ) : (supplyM g).IsHermitian := by
  have hreal : ∀ r : ℝ, ((r : ℂ) • (1 : Matrix c c ℂ)).IsHermitian := fun r => by
    show ((r : ℂ) • (1 : Matrix c c ℂ))ᴴ = (r : ℂ) • 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hsub : (gaussD g - ((Fintype.card c : ℂ)⁻¹ * (gaussD g).trace) • 1).IsHermitian := by
    rw [trace_gaussD_eq_gaussNormSq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    exact (gaussD_posSemidef g).isHermitian.sub (hreal _)
  show ((Fintype.card c : ℂ)⁻¹ • (gaussD g - ((Fintype.card c : ℂ)⁻¹ * (gaussD g).trace) • 1))ᴴ = _
  rw [Matrix.conjTranspose_smul, hsub.eq, Complex.star_def, map_inv₀, Complex.conj_natCast]
  rfl

theorem supplyM_trace (g : c × c → ℂ) : (supplyM g).trace = 0 := by
  rcases isEmpty_or_nonempty c with h | h
  · simp [Matrix.trace]
  · have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [supplyM, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, smul_eq_mul]
    rw [mul_comm ((Fintype.card c : ℂ)⁻¹ * (gaussD g).trace), ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul, sub_self, mul_zero]

/-- Subtracting any multiple of the identity leaves `D - av(D) I` unchanged:
`M(g) = n⁻¹ (A_l(g) - av(A_l(g)) I)`. -/
theorem supplyM_eq_supplyA_sub_av (l : ℕ) (g : c × c → ℂ) :
    supplyM g = (Fintype.card c : ℂ)⁻¹ •
      (supplyA l g - ((Fintype.card c : ℂ)⁻¹ * (supplyA l g).trace) • 1) := by
  rcases isEmpty_or_nonempty c with h | h
  · ext i
    exact isEmptyElim i
  · have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set α : ℂ := (((Fintype.card c : ℝ) + (l : ℝ) / (Fintype.card c : ℝ)) : ℂ)
    have hA : supplyA l g = gaussD g - α • (1 : Matrix c c ℂ) := by
      ext i j
      simp [supplyA, α, Complex.real_smul]
    have htr : (supplyA l g).trace = (gaussD g).trace - α * (Fintype.card c : ℂ) := by
      rw [hA, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    rw [supplyM, htr, hA]
    congr 1
    rw [mul_sub, mul_comm α, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_smul]
    abel

namespace LAppGeneratorAux

private theorem norm_single_le_one (i j : c) : ‖Matrix.single i j (1 : ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := c) (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (Matrix.single i j (1 : ℂ)) x‖ ^ 2 ≤
      ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ k : c, ‖(Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ)
            (Matrix.single i j (1 : ℂ)) x) k‖ ^ 2
        = ∑ k : c, if k = i then ‖x j‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show (Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (Matrix.single i j (1 : ℂ)) x) k =
              (Matrix.single i j (1 : ℂ) *ᵥ WithLp.ofLp x) k from rfl]
          simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
          by_cases hki : k = i
          · subst hki
            rw [if_pos rfl, Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'
              simp [Ne.symm hj']
            · intro h
              exact absurd (Finset.mem_univ j) h
          · rw [if_neg hki]
            have h0 : ∑ j' : c, (if i = k ∧ j = j' then (1 : ℂ) else 0) * x j' = 0 :=
              Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hki]
            rw [h0, norm_zero, zero_pow two_ne_zero]
      _ = ‖x j‖ ^ 2 := by simp
      _ ≤ ∑ k : c, ‖x k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private theorem norm_one_le_one : ‖(1 : Matrix c c ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := c) (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h : Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (1 : Matrix c c ℂ) x = x := by
    ext k
    exact congrFun (Matrix.one_mulVec (WithLp.ofLp x)) k
  rw [h]

private theorem norm_matrix_le_sum_abs (M : Matrix c c ℂ) : ‖M‖ ≤ ∑ i : c, ∑ j : c, ‖M i j‖ := by
  have hM : M = ∑ i : c, ∑ j : c, M i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  conv_lhs => rw [hM]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one i j)

private theorem continuous_norm_of_continuous_entries {α : Type*} [TopologicalSpace α]
    (A : α → Matrix c c ℂ) (hA : ∀ i j, Continuous fun x => A x i j) :
    Continuous fun x => ‖A x‖ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont_sum : Continuous fun x => ∑ i : c, ∑ j : c, ‖A x i j - A x₀ i j‖ :=
    continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((hA i j).sub continuous_const).norm
  have hsum_tend : Filter.Tendsto (fun x => ∑ i : c, ∑ j : c, ‖A x i j - A x₀ i j‖)
      (nhds x₀) (nhds 0) := by
    have h := hcont_sum.continuousAt (x := x₀)
    simpa only [ContinuousAt, sub_self, norm_zero, Finset.sum_const_zero] using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hsum_tend
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le (A x) (A x₀)).trans (norm_matrix_le_sum_abs (A x - A x₀))

omit [DecidableEq c] in
private theorem continuous_gaussD_entry (i j : c) :
    Continuous fun g : c × c → ℂ => gaussD g i j := by
  have heq : (fun g : c × c → ℂ => gaussD g i j) =
      fun g => ∑ α : c, g (i, α) * conj (g (j, α)) :=
    funext fun g => gaussD_apply g i j
  rw [heq]
  exact continuous_finsetSum _ fun α _ =>
    (continuous_apply (i, α)).mul (Complex.continuous_conj.comp (continuous_apply (j, α)))

omit [DecidableEq c] in
private theorem star_ofLp_dotProduct_ofLp {z : EuclideanSpace ℂ c} (hz : ‖z‖ = 1) :
    star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hz]
  norm_num

private theorem norm_gaussD_le_gaussNormSq (g : c × c → ℂ) :
    ‖gaussD g‖ ≤ gaussNormSq g := by
  rcases isEmpty_or_nonempty c with h | h
  · have h0 : gaussD g = 0 := by ext i; exact isEmptyElim i
    rw [h0, norm_zero]
    exact gaussNormSq_nonneg g
  · obtain ⟨z, hz, heq⟩ := exists_unit_abs_reQuad_eq_norm (gaussD_posSemidef g).isHermitian
    rw [← heq]
    have hq : reQuad (gaussD g) z = gaussDirVar (WithLp.ofLp z) g := rfl
    rw [hq, abs_of_nonneg (gaussDirVar_nonneg _ _)]
    exact gaussDirVar_le_gaussNormSq (star_ofLp_dotProduct_ofLp hz) g

private theorem card_words_count_eq (l : ℕ) (i₀ : c) (K : ℕ) :
    (Finset.univ.filter fun w : Fin l → c =>
      (Finset.univ.filter fun t : Fin l => w t = i₀).card = K).card =
      Nat.choose l K * (Fintype.card c - 1) ^ (l - K) := by
  have hfib : (Finset.univ.filter fun w : Fin l → c =>
        (Finset.univ.filter fun t : Fin l => w t = i₀).card = K).card =
      ∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard K,
        (Finset.univ.filter fun w : Fin l → c =>
          (Finset.univ.filter fun t : Fin l => w t = i₀) = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨S, hS, hw⟩ => hw ▸ hS⟩
    · intro S _ T _ hST
      exact Finset.disjoint_left.mpr fun w hwS hwT =>
        hST ((Finset.mem_filter.mp hwS).2.symm.trans (Finset.mem_filter.mp hwT).2)
  rw [hfib]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin l)).powersetCard K,
      (Finset.univ.filter fun w : Fin l → c =>
        (Finset.univ.filter fun t : Fin l => w t = i₀) = S).card =
      (Fintype.card c - 1) ^ (l - K) := by
    intro S hS
    have hScard : S.card = K := (Finset.mem_powersetCard.mp hS).2
    let e : {w : Fin l → c // (Finset.univ.filter fun t : Fin l => w t = i₀) = S} ≃
        ({t : Fin l // t ∉ S} → {x : c // x ≠ i₀}) :=
      { toFun := fun w t => ⟨w.1 t.1, by
          intro h
          have hmem : t.1 ∈ Finset.univ.filter fun t' => w.1 t' = i₀ := by simp [h]
          rw [w.2] at hmem
          exact t.2 hmem⟩
        invFun := fun g => ⟨fun t => if ht : t ∈ S then i₀ else (g ⟨t, ht⟩).1, by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with ht
          · simp [ht]
          · exact ⟨fun h => absurd h (g ⟨t, ht⟩).2, fun h => absurd h ht⟩⟩
        left_inv := fun w => Subtype.ext <| funext fun t => by
          dsimp only
          split_ifs with ht
          · have hmem : t ∈ Finset.univ.filter fun t' => w.1 t' = i₀ := by rwa [w.2]
            exact (Finset.mem_filter.mp hmem).2.symm
          · rfl
        right_inv := fun g => funext fun t => Subtype.ext <| by
          simp [t.2] }
    have hcard_eq : Fintype.card {x : c // x = i₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
    rw [← Fintype.card_coe,
      Fintype.card_congr ((Equiv.subtypeEquivRight fun w => by simp).trans e),
      Fintype.card_fun, Fintype.card_subtype_compl, hcard_eq,
      Fintype.card_subtype_compl, Fintype.card_coe, hScard, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((u + t) * a)) = a⁻¹ * Real.exp (-(u * a)) := by
  let F : ℝ → ℝ := fun t => -(a⁻¹ * Real.exp (-((u + t) * a)))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-((u + t) * a))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => -((u + x) * a)) (-a) t := by
      have h1 : HasDerivAt (fun x : ℝ => u + x) 1 t := (hasDerivAt_id t).const_add u
      have h2 := (h1.mul_const a).neg
      simpa only [one_mul] using h2
    refine ((hlin.exp.const_mul a⁻¹).neg).congr_deriv ?_
    field_simp
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ => (u + t) * a) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_left _ u Filter.tendsto_id).atTop_mul_const ha
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-((u + t) * a))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa only [mul_zero, neg_zero] using (hexp.const_mul a⁻¹).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t _ => (Real.exp_pos _).le) htend
  dsimp only [F] at h
  simpa only [add_zero, sub_neg_eq_add, zero_add] using h

private theorem integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    ∫ t in Set.Ioi u, t * Real.exp (-(a * t)) =
      (u / a + 1 / a ^ 2) * Real.exp (-(a * u)) := by
  let G : ℝ → ℝ := fun t => -((t / a + 1 / a ^ 2) * Real.exp (-(a * t)))
  have hderiv : ∀ t ∈ Set.Ici u, HasDerivAt G (t * Real.exp (-(a * t))) t := by
    intro t _
    have hp : HasDerivAt (fun x : ℝ => x / a + 1 / a ^ 2) (1 / a) t := by
      have h1 := (hasDerivAt_id t).div_const a
      simpa only [add_zero] using h1.add (hasDerivAt_const t (1 / a ^ 2))
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (-a * Real.exp (-(a * t))) t := by
      have h1 := ((hasDerivAt_id t).const_mul a).neg
      simpa only [mul_one, mul_comm] using h1.exp
    refine ((hp.mul he).neg).congr_deriv ?_
    field_simp
    ring
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ => a * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop ha
    have h1 : Filter.Tendsto (fun t : ℝ => t / a * Real.exp (-(a * t))) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x)) Filter.atTop (nhds 0) := by
        simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := (hpow.comp hmul).const_mul (1 / a ^ 2)
      rw [mul_zero] at hcomp
      refine hcomp.congr fun t => ?_
      dsimp only [Function.comp_apply]
      field_simp
    have h2 : Filter.Tendsto (fun t : ℝ => (1 / a ^ 2) * Real.exp (-(a * t)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).const_mul (1 / a ^ 2)
    have hsum := (h1.add h2).neg
    rw [add_zero, neg_zero] at hsum
    refine hsum.congr fun t => ?_
    dsimp only [G]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht => mul_nonneg (hu.trans ht.le) (Real.exp_pos _).le) htend
  dsimp only [G] at h
  simpa only [sub_neg_eq_add, zero_add] using h

private theorem lintegral_sq_sub_sq_pos_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Y : Ω → ℝ) (hYm : Measurable Y) (hYnn : ∀ g, 0 ≤ Y g)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ g, ENNReal.ofReal (max (Y g ^ 2 - u ^ 2) 0) ∂μ =
      ∫⁻ t in Set.Ioi u, ENNReal.ofReal (2 * t) * μ {g | t < Y g} := by
  have hS_meas : MeasurableSet {p : Ω × ℝ | p.2 < Y p.1} :=
    measurableSet_lt measurable_snd (hYm.comp measurable_fst)
  have hF_meas : Measurable (fun p : Ω × ℝ =>
      Set.indicator {q : Ω × ℝ | q.2 < Y q.1} (fun q => ENNReal.ofReal (2 * q.2)) p) :=
    (measurable_const.mul measurable_snd).ennreal_ofReal.indicator hS_meas
  have hpt : ∀ g : Ω, ENNReal.ofReal (max (Y g ^ 2 - u ^ 2) 0) =
      ∫⁻ t in Set.Ioi u,
        Set.indicator {q : Ω × ℝ | q.2 < Y q.1} (fun q => ENNReal.ofReal (2 * q.2)) (g, t) := by
    intro g
    by_cases hgu : u < Y g
    · have hnn : 0 ≤ Y g ^ 2 - u ^ 2 := by nlinarith
      have heq_set : ∀ t ∈ Set.Ioi u,
          Set.indicator {q : Ω × ℝ | q.2 < Y q.1} (fun q => ENNReal.ofReal (2 * q.2)) (g, t) =
            Set.indicator (Set.Ioo u (Y g)) (fun x => ENNReal.ofReal (2 * x)) t := by
        intro t ht
        by_cases hlt : t < Y g
        · have h1 : (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1} := hlt
          have h2 : t ∈ Set.Ioo u (Y g) := ⟨ht, hlt⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : (g, t) ∉ {q : Ω × ℝ | q.2 < Y q.1} := hlt
          have h2 : t ∉ Set.Ioo u (Y g) := fun h => hlt h.2
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [max_eq_left hnn, setLIntegral_congr_fun measurableSet_Ioi heq_set,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
      have hint_2t : IntegrableOn (fun x : ℝ => 2 * x) (Set.Ioo u (Y g)) volume :=
        (continuous_const.mul continuous_id).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_2t]
      · congr 1
        rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hgu.le]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => by simpa using hasDerivAt_pow 2 x)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)).symm
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
          show (0 : ℝ) ≤ 2 * x by linarith [hx.1]
    · push Not at hgu
      have hzero : max (Y g ^ 2 - u ^ 2) 0 = 0 := max_eq_right (by nlinarith [hYnn g])
      rw [hzero, ENNReal.ofReal_zero]
      symm
      rw [setLIntegral_eq_zero_iff measurableSet_Ioi]
      · exact ae_of_all _ fun t ht => by
          have hnot : (g, t) ∉ {q : Ω × ℝ | q.2 < Y q.1} := by
            show ¬ t < Y g
            linarith [ht.out]
          exact Set.indicator_of_notMem hnot _
      · have hslice_m : MeasurableSet {t : ℝ | (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1}} :=
          measurable_prodMk_left hS_meas
        have hfn : (fun t : ℝ =>
            Set.indicator {q : Ω × ℝ | q.2 < Y q.1} (fun q => ENNReal.ofReal (2 * q.2)) (g, t)) =
            Set.indicator {t : ℝ | (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1}}
              (fun t => ENNReal.ofReal (2 * t)) := by
          funext t
          by_cases h : (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1}
          · have h' : t ∈ {t : ℝ | (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1}} := h
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
          · have h' : t ∉ {t : ℝ | (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1}} := h
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
        rw [hfn]
        exact (measurable_const.mul measurable_id).ennreal_ofReal.indicator hslice_m
  simp_rw [hpt]
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hslice : (fun g : Ω =>
      Set.indicator {q : Ω × ℝ | q.2 < Y q.1} (fun q => ENNReal.ofReal (2 * q.2)) (g, t)) =
      Set.indicator {g : Ω | t < Y g} (fun _ => ENNReal.ofReal (2 * t)) := by
    funext g
    by_cases hlt : t < Y g
    · have h1 : (g, t) ∈ {q : Ω × ℝ | q.2 < Y q.1} := hlt
      have h2 : g ∈ {g : Ω | t < Y g} := hlt
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : (g, t) ∉ {q : Ω × ℝ | q.2 < Y q.1} := hlt
      have h2 : g ∉ {g : Ω | t < Y g} := hlt
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hslice, lintegral_indicator_const (measurableSet_lt measurable_const hYm)]

end LAppGeneratorAux

/-- **`[H25](4)`**: `‖M(g)‖ ≤ 2 ‖A_l(g)‖ / n` for every `l` and `g`. -/
theorem norm_supplyM_le (l : ℕ) (g : c × c → ℂ) :
    ‖supplyM g‖ ≤ 2 * ‖supplyA l g‖ / Fintype.card c := by
  rcases isEmpty_or_nonempty c with h | h
  · have hM0 : supplyM g = 0 := by ext i; exact isEmptyElim i
    rw [hM0, norm_zero, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
  · have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
    set A := supplyA l g
    have hdiag : ∀ i : c, ‖A i i‖ ≤ ‖A‖ := fun i => by
      let e : EuclideanSpace ℂ c := EuclideanSpace.single i (1 : ℂ)
      have he : ‖e‖ = 1 := by simp [e]
      have he_eq : WithLp.ofLp e = Pi.single i (1 : ℂ) := by
        ext j
        simp [e, PiLp.single_apply, Pi.single_apply]
      have hq : ((reQuad A e : ℝ) : ℂ) = A i i := by
        rw [ofReal_reQuad (supplyA_isHermitian l g), he_eq]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, star_one, one_mul]
          rw [Finset.sum_eq_single i]
          · simp [A]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hq, Complex.norm_real]
      have habs := abs_reQuad_le A e
      rwa [he, one_pow, mul_one] at habs
    have htr : ‖A.trace‖ ≤ (Fintype.card c : ℝ) * ‖A‖ := by
      calc ‖A.trace‖ = ‖∑ i : c, A i i‖ := rfl
        _ ≤ ∑ i : c, ‖A i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : c, ‖A‖ := Finset.sum_le_sum fun i _ => hdiag i
        _ = (Fintype.card c : ℝ) * ‖A‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hav : ‖(Fintype.card c : ℂ)⁻¹ * A.trace‖ ≤ ‖A‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (Fintype.card c : ℝ)⁻¹ * ‖A.trace‖
          ≤ (Fintype.card c : ℝ)⁻¹ * ((Fintype.card c : ℝ) * ‖A‖) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hn.le)
        _ = ‖A‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    rw [supplyM_eq_supplyA_sub_av l g, norm_smul, norm_inv, Complex.norm_natCast]
    calc (Fintype.card c : ℝ)⁻¹ *
            ‖A - ((Fintype.card c : ℂ)⁻¹ * A.trace) • (1 : Matrix c c ℂ)‖
        ≤ (Fintype.card c : ℝ)⁻¹ *
            (‖A‖ + ‖((Fintype.card c : ℂ)⁻¹ * A.trace) • (1 : Matrix c c ℂ)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hn.le)
      _ ≤ (Fintype.card c : ℝ)⁻¹ * (‖A‖ + ‖A‖ * 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (inv_nonneg.mpr hn.le)
          rw [norm_smul]
          exact mul_le_mul hav LAppGeneratorAux.norm_one_le_one (norm_nonneg _) (norm_nonneg _)
      _ = 2 * ‖A‖ / Fintype.card c := by ring

theorem continuous_norm_supplyA (l : ℕ) :
    Continuous fun g : c × c → ℂ => ‖supplyA l g‖ :=
  LAppGeneratorAux.continuous_norm_of_continuous_entries (supplyA l) fun i j => by
    simp only [supplyA, Matrix.sub_apply]
    exact (LAppGeneratorAux.continuous_gaussD_entry i j).sub continuous_const

theorem continuous_norm_supplyM :
    Continuous fun g : c × c → ℂ => ‖supplyM (c := c) g‖ :=
  LAppGeneratorAux.continuous_norm_of_continuous_entries (supplyM (c := c)) fun i j => by
    have heq : (fun g : c × c → ℂ => supplyM g i j) = fun g =>
        (Fintype.card c : ℂ)⁻¹ *
          (gaussD g i j - ((Fintype.card c : ℂ)⁻¹ * ∑ k : c, gaussD g k k) *
            (1 : Matrix c c ℂ) i j) := by
      funext g
      simp only [supplyM, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.trace,
        Matrix.diag]
    rw [heq]
    exact continuous_const.mul ((LAppGeneratorAux.continuous_gaussD_entry i j).sub
      ((continuous_const.mul (continuous_finsetSum _ fun k _ =>
        LAppGeneratorAux.continuous_gaussD_entry k k)).mul continuous_const))

/-! ### Binomial count law and directional MGF (`[H25](1)–(2)`) -/

/-- **Binomial count law in any unit direction (`[H25](1)`).** Under the Haar supply of `l` pairs
(`supplyPurif l`), the retained halves average to `(I/n)^{⊗l}`, so the count in any unit direction
`z` has the `Bin(l, 1/n)` distribution:
`‖(1 ⊗ P_K^{(z)}) ξ_l‖² = C(l, K) (1/n)^K (1 - 1/n)^{l - K}`. -/
theorem countWeight_supplyPurif [Nonempty c] (l : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (K : ℕ) :
    countWeight l z K (supplyPurif (c := c) l) =
      (Nat.choose l K : ℝ) * ((Fintype.card c : ℝ)⁻¹) ^ K *
        (1 - (Fintype.card c : ℝ)⁻¹) ^ (l - K) := by
  by_cases hKl : K ≤ l
  · apply Complex.ofReal_injective
    obtain ⟨i₀⟩ := ‹Nonempty c›
    obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
    let R := ICO.MHSymmetric.occupationRotation (legUnitary V) l
    let D : Matrix (TensorPowerProfile (c × c) l) (TensorPowerProfile (c × c) l) ℂ :=
      Matrix.diagonal fun p => if rowCount i₀ p = K then (1 : ℂ) else 0
    have hconjρ : Rᴴ * supplyState (c := c) l * R = supplyState l :=
      supplyState_conj_retained l V (legUnitary V) rfl
    have htr : (countProj l z K * supplyState (c := c) l).trace =
        ∑ p : TensorPowerProfile (c × c) l,
          (if retainedCount p i₀ = K then (1 : ℂ) else 0) * supplyState l p p := by
      rw [countProj_eq_conj l V i₀ hV K]
      change (R * D * Rᴴ * supplyState l).trace = _
      calc (R * D * Rᴴ * supplyState l).trace
          = (Rᴴ * supplyState l * (R * D)).trace := by
            rw [Matrix.mul_assoc (R * D), Matrix.trace_mul_comm]
        _ = (Rᴴ * supplyState l * R * D).trace := by
            simp only [Matrix.mul_assoc]
        _ = (D * supplyState l).trace := by
            rw [hconjρ, Matrix.trace_mul_comm]
        _ = ∑ p : TensorPowerProfile (c × c) l,
              (if retainedCount p i₀ = K then (1 : ℂ) else 0) * supplyState l p p := by
            simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul, rowCount, retainedCount]
            rfl
    have hsum : (countProj l z K * supplyState (c := c) l).trace =
        ((Nat.choose l K * (Fintype.card c - 1) ^ (l - K) : ℕ) : ℂ) /
          (Fintype.card c : ℂ) ^ l := by
      rw [htr, sum_retainedCount_supplyState l (fun f => if f i₀ = K then (1 : ℂ) else 0)]
      congr 1
      rw [Finset.sum_boole, LAppGeneratorAux.card_words_count_eq l i₀ K]
    rw [countWeight_eq_inner l hz K (supplyPurif l), inner_kronecker_supplyPurif, hsum]
    have hn_pos : 0 < Fintype.card c := Fintype.card_pos
    have hn : (Fintype.card c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsub : ((Fintype.card c - 1 : ℕ) : ℝ) / Fintype.card c = 1 - (Fintype.card c : ℝ)⁻¹ := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one, sub_div, div_self hn, one_div]
    have hreal : ((Nat.choose l K * (Fintype.card c - 1) ^ (l - K) : ℕ) : ℝ) /
          (Fintype.card c : ℝ) ^ l =
        (Nat.choose l K : ℝ) * ((Fintype.card c : ℝ)⁻¹) ^ K *
          (1 - (Fintype.card c : ℝ)⁻¹) ^ (l - K) := by
      have hlK : (Fintype.card c : ℝ) ^ l =
          (Fintype.card c : ℝ) ^ K * (Fintype.card c : ℝ) ^ (l - K) := by
        rw [← pow_add, Nat.add_sub_cancel' hKl]
      rw [Nat.cast_mul, Nat.cast_pow, hlK]
      calc (Nat.choose l K : ℝ) * ((Fintype.card c - 1 : ℕ) : ℝ) ^ (l - K) /
            ((Fintype.card c : ℝ) ^ K * (Fintype.card c : ℝ) ^ (l - K))
          = (Nat.choose l K : ℝ) * ((Fintype.card c : ℝ)⁻¹) ^ K *
              (((Fintype.card c - 1 : ℕ) : ℝ) / Fintype.card c) ^ (l - K) := by
            rw [inv_pow, div_pow]
            field_simp
        _ = (Nat.choose l K : ℝ) * ((Fintype.card c : ℝ)⁻¹) ^ K *
              (1 - (Fintype.card c : ℝ)⁻¹) ^ (l - K) := by rw [hsub]
    rw [← hreal]
    push_cast
    rfl
  · have hlt : l < K := Nat.lt_of_not_ge hKl
    rw [countWeight_eq_zero l hz hlt, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- **Directional MGF under the supply measure (`[H25](1)`).** For any unit direction `z` and
`s < 1`, the quadratic form `z† D_l z` under `supplyMeasure l` has gamma shape `n + Bin(l, 1/n)`:
`mgf (z† D_l z) (supplyMeasure l) s = (1 - s)^{-n} (1 - 1/n + (1/n)(1 - s)⁻¹)^l`. -/
theorem mgf_gaussDirVar_supplyMeasure [Nonempty c] (l : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1)
    {s : ℝ} (hs : s < 1) :
    ProbabilityTheory.mgf (gaussDirVar z) (supplyMeasure (c := c) l) s =
      (1 - s) ^ (-(Fintype.card c : ℝ)) *
        (1 - (Fintype.card c : ℝ)⁻¹ + (Fintype.card c : ℝ)⁻¹ * (1 - s)⁻¹) ^ l := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  rw [supplyMeasure, mgf_gaussDirVar l hz hs]
  simp_rw [countWeight_supplyPurif l hz]
  have hterm : ∀ K : ℕ,
      (Nat.choose l K : ℝ) * ((Fintype.card c : ℝ)⁻¹) ^ K *
          (1 - (Fintype.card c : ℝ)⁻¹) ^ (l - K) *
          (1 - s) ^ (-((Fintype.card c : ℝ) + K)) =
        (1 - s) ^ (-(Fintype.card c : ℝ)) *
          (((Fintype.card c : ℝ)⁻¹ * (1 - s)⁻¹) ^ K *
            (1 - (Fintype.card c : ℝ)⁻¹) ^ (l - K) * (Nat.choose l K : ℝ)) := by
    intro K
    rw [neg_add, Real.rpow_add h1s, Real.rpow_neg h1s.le, Real.rpow_neg h1s.le,
      Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← inv_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← add_pow, add_comm]

/-- **Directional tail of `A_l` (`[H25](2)`).** For any unit vector `z : EuclideanSpace ℂ c`
and `t ≥ 0`,
`P(|z† A_l z| ≥ t) ≤ 2 exp(-t² / (2 (n + 2l/n + t)))`
under `supplyMeasure l`, from `LAppChernoff.gamma_binomial_tail`. -/
theorem directional_tail_supplyA [Nonempty c] (l : ℕ) {z : EuclideanSpace ℂ c} (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (supplyMeasure (c := c) l).real {g | t ≤ |reQuad (supplyA l g) z|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((Fintype.card c : ℝ) + 2 * (l : ℝ) / Fintype.card c + t))) := by
  have hz' : star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 :=
    LAppGeneratorAux.star_ofLp_dotProduct_ofLp hz
  have h1n : (1 : ℝ) ≤ Fintype.card c := Nat.one_le_cast.mpr Fintype.card_pos
  have hgb := gamma_binomial_tail (μ := supplyMeasure (c := c) l)
    (X := gaussDirVar (WithLp.ofLp z))
    (h := (Fintype.card c : ℝ)) (q := (Fintype.card c : ℝ)⁻¹) (M := 1) (l := l)
    (by linarith) (by positivity) (inv_le_one_of_one_le₀ h1n)
    (fun s hs => integrable_exp_gaussDirVar l hz' (lt_of_le_of_lt (le_abs_self s) hs) _)
    (fun s hs => by
      rw [mgf_gaussDirVar_supplyMeasure l hz' (lt_of_le_of_lt (le_abs_self s) hs), one_mul])
    ht
  have hset : {g : c × c → ℂ | t ≤ |reQuad (supplyA l g) z|} =
      {g | t ≤ |gaussDirVar (WithLp.ofLp z) g -
        ((Fintype.card c : ℝ) + (l : ℝ) * (Fintype.card c : ℝ)⁻¹)|} := by
    ext g
    simp only [Set.mem_setOf_eq, reQuad_supplyA, hz, one_pow, mul_one, div_eq_mul_inv]
  rw [hset]
  convert hgb using 2
  ring

/-! ### Operator-norm tails `eq:gen` (`[H25]`) -/

/-- **`eq:gen`, first bound (`[H25]`, plan: `gen_tail`).** For `l ≤ 2m` pairs drawn from the Haar
supply (`n² ≤ m`, `n = card c ≥ 1`) and `u ≥ genU0 = 60`,
`Pr{‖A_l‖ > u √m} ≤ 2 exp(-u n / 12)`.
Covers both `l = m` (the reserve in `LAppReserve`) and `l = 2m` (the full supply for `M(g)`), and
applies equally to `B`'s `2ℓ` pairs in the two-list setting since `ℓ ≥ N = n²`. -/
theorem gen_tail [Nonempty c] {m l : ℕ} (hm : Fintype.card c ^ 2 ≤ m) (hl : l ≤ 2 * m)
    {u : ℝ} (hu : genU0 ≤ u) :
    (supplyMeasure (c := c) l).real {g | u * Real.sqrt m < ‖supplyA l g‖} ≤
      2 * Real.exp (-(u * Fintype.card c / 12)) := by
  have hu60 : (60 : ℝ) ≤ u := hu
  have hupos : 0 < u := by linarith
  have h1n : (1 : ℝ) ≤ Fintype.card c := Nat.one_le_cast.mpr Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card c := by linarith
  have hm_r : (Fintype.card c : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hl_r : (l : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hsq_ge : (Fintype.card c : ℝ) ≤ Real.sqrt m :=
    (Real.le_sqrt hn.le hm_pos.le).mpr hm_r
  have hsq_le : Real.sqrt m ≤ (m : ℝ) / Fintype.card c := by
    rw [le_div_iff₀ hn]
    calc Real.sqrt m * Fintype.card c ≤ Real.sqrt m * Real.sqrt m :=
          mul_le_mul_of_nonneg_left hsq_ge (Real.sqrt_nonneg _)
      _ = m := Real.mul_self_sqrt hm_pos.le
  have hn_le : (Fintype.card c : ℝ) ≤ (m : ℝ) / Fintype.card c :=
    hsq_ge.trans hsq_le
  set t : ℝ := u * Real.sqrt m
  have ht : 0 ≤ t := mul_nonneg hupos.le (Real.sqrt_nonneg _)
  have hnet_enn := measure_lt_norm_le_sum (supplyMeasure (c := c) l) (supplyA l)
    (supplyA_isHermitian l) ht Set.univ
  simp only [Set.inter_univ] at hnet_enn
  have hnet : (supplyMeasure (c := c) l).real {g | t < ‖supplyA l g‖} ≤
      ∑ z ∈ sphereNet c,
        (supplyMeasure (c := c) l).real {g | t / 2 < |reQuad (supplyA l g) z|} := by
    rw [measureReal_def]
    calc ((supplyMeasure (c := c) l) {g | t < ‖supplyA l g‖}).toReal
        ≤ (∑ z ∈ sphereNet c,
            (supplyMeasure (c := c) l) {g | t / 2 < |reQuad (supplyA l g) z|}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hnet_enn
      _ = ∑ z ∈ sphereNet c,
            (supplyMeasure (c := c) l).real {g | t / 2 < |reQuad (supplyA l g) z|} :=
          ENNReal.toReal_sum fun _ _ => measure_ne_top _ _
  have hexp_le : -((t / 2) ^ 2) /
      (2 * ((Fintype.card c : ℝ) + 2 * (l : ℝ) / Fintype.card c + t / 2)) ≤
      -(u * Fintype.card c / 6) := by
    have h2l : 2 * (l : ℝ) / Fintype.card c ≤ 4 * ((m : ℝ) / Fintype.card c) := by
      have : 2 * (l : ℝ) / Fintype.card c ≤ (4 * (m : ℝ)) / Fintype.card c :=
        div_le_div_of_nonneg_right (by linarith) hn.le
      linarith [mul_div_assoc (4 : ℝ) (m : ℝ) (Fintype.card c : ℝ)]
    have ht2 : t / 2 ≤ (u / 2) * ((m : ℝ) / Fintype.card c) := by
      dsimp only [t]
      nlinarith
    have hden_le : 2 * ((Fintype.card c : ℝ) + 2 * (l : ℝ) / Fintype.card c + t / 2) ≤
        (3 / 2) * u * ((m : ℝ) / Fintype.card c) := by
      have hmn : (0 : ℝ) < (m : ℝ) / Fintype.card c := div_pos hm_pos hn
      nlinarith
    have hden_pos : 0 < 2 * ((Fintype.card c : ℝ) + 2 * (l : ℝ) / Fintype.card c + t / 2) := by
      have : (0 : ℝ) ≤ 2 * (l : ℝ) / Fintype.card c := by positivity
      linarith
    have hnum : (t / 2) ^ 2 = u ^ 2 * (m : ℝ) / 4 := by
      dsimp only [t]
      rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
      ring
    have hquot : u * Fintype.card c / 6 ≤
        (t / 2) ^ 2 / (2 * ((Fintype.card c : ℝ) + 2 * (l : ℝ) / Fintype.card c + t / 2)) := by
      have h1 : (t / 2) ^ 2 / ((3 / 2) * u * ((m : ℝ) / Fintype.card c)) ≤
          (t / 2) ^ 2 / (2 * ((Fintype.card c : ℝ) + 2 * (l : ℝ) / Fintype.card c + t / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      have h2 : (t / 2) ^ 2 / ((3 / 2) * u * ((m : ℝ) / Fintype.card c)) =
          u * Fintype.card c / 6 := by
        rw [hnum]
        field_simp
        ring
      linarith
    rw [neg_div]
    linarith
  calc (supplyMeasure (c := c) l).real {g | t < ‖supplyA l g‖}
      ≤ ∑ z ∈ sphereNet c,
          (supplyMeasure (c := c) l).real {g | t / 2 < |reQuad (supplyA l g) z|} := hnet
    _ ≤ ∑ z ∈ sphereNet c,
          (supplyMeasure (c := c) l).real {g | t / 2 ≤ |reQuad (supplyA l g) z|} :=
        Finset.sum_le_sum fun z _ => measureReal_mono fun _ (h : t / 2 < _) => le_of_lt h
    _ ≤ ∑ _z ∈ sphereNet c, (2 * Real.exp (-(u * Fintype.card c / 6))) :=
        Finset.sum_le_sum fun z hz =>
          (directional_tail_supplyA l (norm_of_mem_sphereNet hz) (by linarith)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
    _ = ((sphereNet c).card : ℝ) * (2 * Real.exp (-(u * Fintype.card c / 6))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (5 * Fintype.card c) * (2 * Real.exp (-(u * Fintype.card c / 6))) :=
        mul_le_mul_of_nonneg_right (card_sphereNet_le_exp c) (by positivity)
    _ = 2 * Real.exp (5 * Fintype.card c + -(u * Fintype.card c / 6)) := by
        rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-(u * Fintype.card c / 12)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

/-- **`eq:gen`, second bound, in terms of `m`** (`[H25]`): for `n² ≤ m` and `u ≥ genU0`,
`Pr{‖M(g)‖ > 2 u √m / n} ≤ 2 exp(-u n / 12)` under `supplyMeasure (2 * m)`. -/
theorem M_tail_div [Nonempty c] {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m) {u : ℝ} (hu : genU0 ≤ u) :
    (supplyMeasure (c := c) (2 * m)).real
        {g | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM g‖} ≤
      2 * Real.exp (-(u * Fintype.card c / 12)) := by
  have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {g : c × c → ℂ | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM g‖} ⊆
      {g | u * Real.sqrt m < ‖supplyA (2 * m) g‖} := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    have hle := norm_supplyM_le (c := c) (2 * m) g
    have hlt : 2 * u * (Real.sqrt m / Fintype.card c) < 2 * ‖supplyA (2 * m) g‖ / Fintype.card c :=
      lt_of_lt_of_le hg hle
    have hmul : 2 * u * Real.sqrt m < 2 * ‖supplyA (2 * m) g‖ := by
      have h1 : 2 * u * (Real.sqrt m / Fintype.card c) =
          (2 * u * Real.sqrt m) / Fintype.card c := by ring
      rw [h1, div_lt_div_iff_of_pos_right hn] at hlt
      exact hlt
    linarith
  exact (measureReal_mono hsub).trans (gen_tail hm le_rfl hu)

/-- **`eq:gen`, second bound (`[H25]`, plan: `M_tail`).** With `m = b n²` and `b ≥ 1` (covering
both `m = b N` at box `A` and `ℓ = β N` at box `B`) and `u ≥ genU0`,
`Pr{‖M(g)‖ > 2 u √b} ≤ 2 exp(-u n / 12)` under `supplyMeasure (2 * m)`. -/
theorem M_tail [Nonempty c] {m : ℕ} {b : ℝ} (hb : (m : ℝ) = b * (Fintype.card c : ℝ) ^ 2)
    (hb1 : 1 ≤ b) {u : ℝ} (hu : genU0 ≤ u) :
    (supplyMeasure (c := c) (2 * m)).real {g | 2 * u * Real.sqrt b < ‖supplyM g‖} ≤
      2 * Real.exp (-(u * Fintype.card c / 12)) := by
  have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hm : Fintype.card c ^ 2 ≤ m := by
    have h1 : ((Fintype.card c ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_pow, hb]
      nlinarith [sq_nonneg (Fintype.card c : ℝ)]
    exact_mod_cast h1
  have hsq : Real.sqrt m / Fintype.card c = Real.sqrt b := by
    rw [hb, Real.sqrt_mul (by linarith), Real.sqrt_sq hn.le, mul_div_cancel_right₀ _ hn.ne']
  simpa only [hsq] using M_tail_div (c := c) hm hu

/-! ### Integrability and moment bounds (for `LAppReserve` and `LAppDerivUV`) -/

/-- Every power `‖A_l(g)‖^p` is integrable under `supplyMeasure l`. -/
theorem integrable_norm_supplyA_pow [Nonempty c] (l p : ℕ) :
    Integrable (fun g => ‖supplyA (c := c) l g‖ ^ p) (supplyMeasure (c := c) l) := by
  have hρ_cont : Continuous fun g : c × c → ℂ =>
      ∑ q, ‖(supplySqrt (c := c) l *ᵥ gaussQ l g) q‖ ^ 2 :=
    continuous_finsetSum _ fun q _ =>
      (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_gaussQ l r)).norm.pow 2
  have hmeas : Measurable fun g : c × c → ℂ =>
      ENNReal.ofReal (∑ q, ‖(supplySqrt (c := c) l *ᵥ gaussQ l g) q‖ ^ 2) :=
    hρ_cont.measurable.ennreal_ofReal
  rw [supplyMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  set C₁ : ℝ := 1 + (Fintype.card c : ℝ) + (l : ℝ) / Fintype.card c
  set C₂ : ℝ := ∑ q, (∑ r, ‖supplySqrt (c := c) l q r‖) ^ 2
  refine integrable_cgaussPi_of_norm_le_poly (C := C₂ * C₁ ^ p) (m := 2 * l + p) ?_ fun g => ?_
  · exact (hρ_cont.mul ((continuous_norm_supplyA l).pow p)).aestronglyMeasurable.congr
      (ae_of_all _ fun g => by
        simp only [Pi.mul_apply, smul_eq_mul,
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)])
  · simp only [smul_eq_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (pow_nonneg (norm_nonneg _) _))]
    have h1g : 0 ≤ 1 + gaussNormSq g := add_nonneg zero_le_one (gaussNormSq_nonneg g)
    have hρ : ∑ q, ‖(supplySqrt (c := c) l *ᵥ gaussQ l g) q‖ ^ 2 ≤
        C₂ * (1 + gaussNormSq g) ^ (2 * l) := by
      dsimp only [C₂]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [mul_comm 2 l, pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_gaussQ_le l g r) (norm_nonneg _)
    have hA : ‖supplyA l g‖ ≤ C₁ * (1 + gaussNormSq g) := by
      have h1 : ‖supplyA l g‖ ≤ ‖gaussD g‖ +
          ((Fintype.card c : ℝ) + (l : ℝ) / Fintype.card c) * ‖(1 : Matrix c c ℂ)‖ := by
        simpa only [supplyA, norm_smul,
          Real.norm_of_nonneg (show (0 : ℝ) ≤ (Fintype.card c : ℝ) + (l : ℝ) / Fintype.card c by
            positivity)] using
          norm_sub_le (gaussD g)
            (((Fintype.card c : ℝ) + (l : ℝ) / Fintype.card c) • (1 : Matrix c c ℂ))
      have h2 := LAppGeneratorAux.norm_gaussD_le_gaussNormSq g
      have h3 := LAppGeneratorAux.norm_one_le_one (c := c)
      dsimp only [C₁]
      nlinarith [gaussNormSq_nonneg g,
        show (0 : ℝ) ≤ (Fintype.card c : ℝ) + (l : ℝ) / Fintype.card c by positivity]
    have hAp : ‖supplyA l g‖ ^ p ≤ C₁ ^ p * (1 + gaussNormSq g) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hA p
    calc (∑ q, ‖(supplySqrt (c := c) l *ᵥ gaussQ l g) q‖ ^ 2) * ‖supplyA l g‖ ^ p
        ≤ (C₂ * (1 + gaussNormSq g) ^ (2 * l)) * (C₁ ^ p * (1 + gaussNormSq g) ^ p) :=
          mul_le_mul hρ hAp (pow_nonneg (norm_nonneg _) _) (by
            exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg h1g _))
      _ = C₂ * C₁ ^ p * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * l + p) := by
          rw [pow_add]
          change _ = C₂ * C₁ ^ p * ((1 + gaussNormSq g) ^ (2 * l) * (1 + gaussNormSq g) ^ p)
          ring

/-- Every power `‖M(g)‖^p` is integrable under `supplyMeasure l`. -/
theorem integrable_norm_supplyM_pow [Nonempty c] (l p : ℕ) :
    Integrable (fun g => ‖supplyM (c := c) g‖ ^ p) (supplyMeasure (c := c) l) := by
  have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  refine ((integrable_norm_supplyA_pow (c := c) l p).const_mul ((2 / (Fintype.card c : ℝ)) ^ p)).mono'
    ((continuous_norm_supplyM.pow p).aestronglyMeasurable) (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ p
  have h := norm_supplyM_le l g
  rwa [mul_div_right_comm] at h

/-- **Excess tail expectation of `A_l`** (for `LAppReserve`, `[H26](3)` `eq:reserve`):
for `l ≤ 2m`, `n² ≤ m` and `u ≥ genU0`,
`E[(‖A_l‖ / √m - u)_+] ≤ (24 / n) exp(-u n / 12)` under `supplyMeasure l`. -/
theorem integral_excess_supplyA_le [Nonempty c] {m l : ℕ} (hm : Fintype.card c ^ 2 ≤ m)
    (hl : l ≤ 2 * m) {u : ℝ} (hu : genU0 ≤ u) :
    ∫ g, max (‖supplyA l g‖ / Real.sqrt m - u) 0 ∂supplyMeasure (c := c) l ≤
      (24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12)) := by
  have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (Fintype.card c : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let μ := supplyMeasure (c := c) l
  let X : (c × c → ℂ) → ℝ := fun g => max (‖supplyA l g‖ / Real.sqrt m - u) 0
  have hX_meas : Measurable X :=
    (((continuous_norm_supplyA l).div_const _).sub continuous_const).max continuous_const
      |>.measurable
  have hX_nn : 0 ≤ᵐ[μ] X := ae_of_all _ fun g => le_max_right _ _
  have hrhs_int : IntegrableOn (fun t : ℝ => 2 * Real.exp (-((u + t) * (Fintype.card c / 12))))
      (Set.Ioi 0) volume := by
    have h1 := integrableOn_Ioi_deriv_of_nonneg'
      (a := 0) (l := 0)
      (g := fun t : ℝ => -((24 / Fintype.card c) *
        Real.exp (-((u + t) * (Fintype.card c / 12)))))
      (g' := fun t : ℝ => 2 * Real.exp (-((u + t) * (Fintype.card c / 12))))
      (fun t _ => by
        have hlin : HasDerivAt (fun x : ℝ => -((u + x) * ((Fintype.card c : ℝ) / 12)))
            (-((Fintype.card c : ℝ) / 12)) t := by
          have h1 := ((hasDerivAt_const t u).add (hasDerivAt_id t)).mul_const
            ((Fintype.card c : ℝ) / 12)
          simpa only [one_mul, zero_add] using h1.neg
        refine ((hlin.exp.const_mul (24 / (Fintype.card c : ℝ))).neg).congr_deriv ?_
        field_simp
        ring)
      (fun t _ => by positivity)
      (by
        have hlin : Filter.Tendsto (fun t : ℝ => (u + t) * ((Fintype.card c : ℝ) / 12))
            Filter.atTop Filter.atTop :=
          (Filter.tendsto_atTop_add_const_left _ u Filter.tendsto_id).atTop_mul_const
            (by positivity)
        simpa only [mul_zero, neg_zero] using
          ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul
            (24 / (Fintype.card c : ℝ))).neg)
    exact h1
  have hrhs_val : ∫ t in Set.Ioi (0 : ℝ), 2 * Real.exp (-((u + t) * (Fintype.card c / 12))) =
      (24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12)) := by
    rw [integral_const_mul,
      LAppGeneratorAux.integral_exp_neg_mul_Ioi (show (0 : ℝ) < Fintype.card c / 12 by positivity) u]
    have hmul : u * ((Fintype.card c : ℝ) / 12) = u * Fintype.card c / 12 := by ring
    rw [hmul]
    field_simp
    ring
  have hlint : ∫⁻ g, ENNReal.ofReal (X g) ∂μ ≤
      ENNReal.ofReal ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12))) := by
    rw [lintegral_eq_lintegral_meas_lt μ hX_nn hX_meas.aemeasurable, ← hrhs_val,
      ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun _ => by positivity)]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
    have ht_pos : 0 < t := ht
    have hset : {g | t < X g} = {g | (u + t) * Real.sqrt m < ‖supplyA l g‖} := by
      ext g
      simp only [Set.mem_setOf_eq, X, lt_max_iff]
      constructor
      · rintro (h | h)
        · have : u + t < ‖supplyA l g‖ / Real.sqrt m := by linarith
          exact (lt_div_iff₀ hsq_pos).mp this
        · linarith
      · intro h
        left
        have := (lt_div_iff₀ hsq_pos).mpr h
        linarith
    rw [hset]
    have htail := gen_tail (c := c) hm hl (show genU0 ≤ u + t by linarith)
    rw [show (u + t) * (Fintype.card c : ℝ) / 12 = (u + t) * ((Fintype.card c : ℝ) / 12) by ring]
      at htail
    rw [measureReal_def] at htail
    calc μ {g | (u + t) * Real.sqrt m < ‖supplyA l g‖}
        = ENNReal.ofReal (μ {g | (u + t) * Real.sqrt m < ‖supplyA l g‖}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((u + t) * ((Fintype.card c : ℝ) / 12)))) :=
          ENNReal.ofReal_le_ofReal htail
  rw [integral_eq_lintegral_of_nonneg_ae hX_nn hX_meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Tail second moment of `M(g)`** (for `LAppDerivUV`, `[H27]`): for `n² ≤ m` and `u ≥ genU0`,
`∫_{‖M(g)‖ > 2 u √m / n} ‖M(g)‖² ∂supplyMeasure (2m) ≤ 16 u² (m / n²) exp(-u n / 12)`. -/
theorem integral_sq_supplyM_tail_le [Nonempty c] {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m)
    {u : ℝ} (hu : genU0 ≤ u) :
    ∫ g in {g | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM g‖}, ‖supplyM g‖ ^ 2
        ∂supplyMeasure (c := c) (2 * m) ≤
      16 * u ^ 2 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) *
        Real.exp (-(u * Fintype.card c / 12)) := by
  have hu60 : (60 : ℝ) ≤ u := hu
  have hupos : 0 < u := by linarith
  have h1n : (1 : ℝ) ≤ Fintype.card c := Nat.one_le_cast.mpr Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card c := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (Fintype.card c : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let μ := supplyMeasure (c := c) (2 * m)
  set s : ℝ := 2 * (Real.sqrt m / Fintype.card c)
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 4 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
    dsimp only [s]
    rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
    ring
  let Y : (c × c → ℂ) → ℝ := fun g => ‖supplyM g‖ / s
  have hY_meas : Measurable Y := (continuous_norm_supplyM.div_const s).measurable
  have hY_nn : ∀ g, 0 ≤ Y g := fun g => div_nonneg (norm_nonneg _) hs_pos.le
  let S : Set (c × c → ℂ) := {g | u < Y g}
  have hS_eq : {g : c × c → ℂ | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM g‖} = S := by
    ext g
    simp only [Set.mem_setOf_eq, S, Y, lt_div_iff₀ hs_pos]
    dsimp only [s]
    constructor <;> intro h <;> linarith
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hY_meas
  have hY2_int : Integrable (fun g => Y g ^ 2) μ := by
    have heq : (fun g => Y g ^ 2) = fun g => (s ^ 2)⁻¹ * ‖supplyM g‖ ^ 2 := by
      funext g
      dsimp only [Y]
      rw [div_pow, inv_mul_eq_div]
    rw [heq]
    exact (integrable_norm_supplyM_pow (2 * m) 2).const_mul _
  have hZ_eq : ∫ g in S, (Y g ^ 2 - u ^ 2) ∂μ = ∫ g, max (Y g ^ 2 - u ^ 2) 0 ∂μ := by
    have heq : (fun g => max (Y g ^ 2 - u ^ 2) 0) = S.indicator (fun g => Y g ^ 2 - u ^ 2) := by
      funext g
      by_cases hg : g ∈ S
      · have hgt : u < Y g := hg
        have hnn : 0 ≤ Y g ^ 2 - u ^ 2 := by nlinarith
        rw [Set.indicator_of_mem hg, max_eq_left hnn]
      · have hle : Y g ≤ u := not_lt.mp hg
        have hnp : Y g ^ 2 - u ^ 2 ≤ 0 := by nlinarith [hY_nn g]
        rw [Set.indicator_of_notMem hg, max_eq_right hnp]
    rw [heq, integral_indicator hS_meas]
  have hsplit : ∫ g in S, Y g ^ 2 ∂μ =
      u ^ 2 * μ.real S + ∫ g, max (Y g ^ 2 - u ^ 2) 0 ∂μ := by
    rw [← hZ_eq]
    have hconst_int : IntegrableOn (fun _ : c × c → ℂ => u ^ 2) S μ :=
      integrableOn_const (hs := measure_ne_top μ S)
    have hsub_int : IntegrableOn (fun g => Y g ^ 2 - u ^ 2) S μ :=
      hY2_int.integrableOn.sub hconst_int
    have hadd := integral_add hconst_int hsub_int
    have hfun : (fun g => u ^ 2 + (Y g ^ 2 - u ^ 2)) = fun g => Y g ^ 2 := by
      funext g; ring
    rw [hfun, setIntegral_const, smul_eq_mul, mul_comm] at hadd
    exact hadd
  have htail_u : μ.real S ≤ 2 * Real.exp (-(u * Fintype.card c / 12)) := by
    rw [← hS_eq]
    exact M_tail_div hm hu
  set a : ℝ := (Fintype.card c : ℝ) / 12
  have ha : 0 < a := by positivity
  have hrhs_int : IntegrableOn (fun t : ℝ => 4 * t * Real.exp (-(a * t))) (Set.Ioi u) volume := by
    have h1 := integrableOn_Ioi_deriv_of_nonneg'
      (a := u) (l := 0)
      (g := fun t : ℝ => -(4 * ((t / a + 1 / a ^ 2) * Real.exp (-(a * t)))))
      (g' := fun t : ℝ => 4 * t * Real.exp (-(a * t)))
      (fun t _ => by
        have hp : HasDerivAt (fun x : ℝ => x / a + 1 / a ^ 2) (1 / a) t := by
          simpa only [add_zero] using ((hasDerivAt_id t).div_const a).add
            (hasDerivAt_const t (1 / a ^ 2))
        have he : HasDerivAt (fun x : ℝ => Real.exp (-(a * x)))
            (-a * Real.exp (-(a * t))) t := by
          have hlin : HasDerivAt (fun x : ℝ => -(a * x)) (-a) t := by
            simpa only [mul_one] using ((hasDerivAt_id t).const_mul a).neg
          exact hlin.exp.congr_deriv (by ring)
        refine (((hp.mul he).const_mul 4).neg).congr_deriv ?_
        field_simp
        ring)
      (fun t ht => mul_nonneg (by linarith [ht.out]) (Real.exp_pos _).le)
      (by
        have hmul : Filter.Tendsto (fun t : ℝ => a * t) Filter.atTop Filter.atTop :=
          Filter.tendsto_id.const_mul_atTop ha
        have h1 : Filter.Tendsto (fun t : ℝ => t / a * Real.exp (-(a * t)))
            Filter.atTop (nhds 0) := by
          have hpow : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x)) Filter.atTop (nhds 0) := by
            simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hcomp := (hpow.comp hmul).const_mul (1 / a ^ 2)
          rw [mul_zero] at hcomp
          refine hcomp.congr fun t => ?_
          dsimp only [Function.comp_apply]
          field_simp
        have h2 : Filter.Tendsto (fun t : ℝ => (1 / a ^ 2) * Real.exp (-(a * t)))
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).const_mul (1 / a ^ 2)
        have hsum := ((h1.add h2).const_mul 4).neg
        rw [add_zero, mul_zero, neg_zero] at hsum
        refine hsum.congr fun t => by ring)
    exact h1
  have hrhs_val : ∫ t in Set.Ioi u, 4 * t * Real.exp (-(a * t)) =
      (48 * u / Fintype.card c + 576 / (Fintype.card c : ℝ) ^ 2) *
        Real.exp (-(u * Fintype.card c / 12)) := by
    have heq : (fun t : ℝ => 4 * t * Real.exp (-(a * t))) =
        fun t => 4 * (t * Real.exp (-(a * t))) := funext fun t => by ring
    rw [heq, integral_const_mul, LAppGeneratorAux.integral_mul_exp_neg_mul_Ioi ha hupos.le]
    have hmul : a * u = u * Fintype.card c / 12 := by dsimp only [a]; ring
    rw [hmul]
    dsimp only [a]
    field_simp
    ring
  have hZ_bound : ∫ g, max (Y g ^ 2 - u ^ 2) 0 ∂μ ≤
      2 * u ^ 2 * Real.exp (-(u * Fintype.card c / 12)) := by
    have hZ_meas : Measurable fun g => max (Y g ^ 2 - u ^ 2) 0 :=
      ((hY_meas.pow_const 2).sub measurable_const).max measurable_const
    have hlint : ∫⁻ g, ENNReal.ofReal (max (Y g ^ 2 - u ^ 2) 0) ∂μ ≤
        ENNReal.ofReal ((48 * u / Fintype.card c + 576 / (Fintype.card c : ℝ) ^ 2) *
          Real.exp (-(u * Fintype.card c / 12))) := by
      rw [LAppGeneratorAux.lintegral_sq_sub_sq_pos_eq μ Y hY_meas hY_nn hupos.le, ← hrhs_val,
        ofReal_integral_eq_lintegral_ofReal hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
            mul_nonneg (by linarith [ht.out]) (Real.exp_pos _).le)]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
      have ht_u : u < t := ht
      have hset_t : {g | t < Y g} = {g | 2 * t * (Real.sqrt m / Fintype.card c) < ‖supplyM g‖} := by
        ext g
        simp only [Set.mem_setOf_eq, Y, lt_div_iff₀ hs_pos]
        dsimp only [s]
        constructor <;> intro h <;> linarith
      have htail_t := M_tail_div (c := c) hm (show genU0 ≤ t by linarith)
      rw [← hset_t, measureReal_def,
        show t * (Fintype.card c : ℝ) / 12 = a * t by dsimp only [a]; ring] at htail_t
      have hμ_le : μ {g | t < Y g} ≤ ENNReal.ofReal (2 * Real.exp (-(a * t))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal htail_t
      calc ENNReal.ofReal (2 * t) * μ {g | t < Y g}
          ≤ ENNReal.ofReal (2 * t) * ENNReal.ofReal (2 * Real.exp (-(a * t))) :=
            mul_le_mul_right hμ_le _
        _ = ENNReal.ofReal (4 * t * Real.exp (-(a * t))) := by
            rw [← ENNReal.ofReal_mul (by linarith)]
            congr 1
            ring
    have hcoeff : 48 * u / (Fintype.card c : ℝ) + 576 / (Fintype.card c : ℝ) ^ 2 ≤ 2 * u ^ 2 := by
      have h1 : 48 * u / (Fintype.card c : ℝ) ≤ 48 * u :=
        div_le_self (by linarith) h1n
      have h2 : 576 / (Fintype.card c : ℝ) ^ 2 ≤ 576 :=
        div_le_self (by norm_num) (by nlinarith)
      nlinarith
    have hZ_nn : (0 : (c × c → ℂ) → ℝ) ≤ᵐ[μ] fun g => max (Y g ^ 2 - u ^ 2) 0 :=
      ae_of_all _ fun _ => le_max_right _ _
    rw [integral_eq_lintegral_of_nonneg_ae hZ_nn hZ_meas.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans
      ((ENNReal.toReal_ofReal (by positivity)).trans_le
        (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le))
  have hY2_bound : ∫ g in S, Y g ^ 2 ∂μ ≤ 4 * u ^ 2 * Real.exp (-(u * Fintype.card c / 12)) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left htail_u (sq_nonneg u)
    linarith
  have hrewrite : ∫ g in S, ‖supplyM g‖ ^ 2 ∂μ = s ^ 2 * ∫ g in S, Y g ^ 2 ∂μ := by
    have heq : (fun g => ‖supplyM g‖ ^ 2) = fun g => s ^ 2 * Y g ^ 2 := by
      funext g
      dsimp only [Y]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hs_pos.ne')]
    rw [heq, integral_const_mul]
  rw [hS_eq, hrewrite]
  calc s ^ 2 * ∫ g in S, Y g ^ 2 ∂μ
      ≤ s ^ 2 * (4 * u ^ 2 * Real.exp (-(u * Fintype.card c / 12))) :=
        mul_le_mul_of_nonneg_left hY2_bound (sq_nonneg s)
    _ = 16 * u ^ 2 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) *
          Real.exp (-(u * Fintype.card c / 12)) := by
        rw [hs_sq]
        ring

/-- **Second moment of `M(g)`** (for `LAppDerivUV`, `[H27]`): for `n² ≤ m`,
`∫ ‖M(g)‖² ∂supplyMeasure (2m) ≤ 72000 (m / n²)`. -/
theorem integral_sq_supplyM_le [Nonempty c] {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m) :
    ∫ g, ‖supplyM g‖ ^ 2 ∂supplyMeasure (c := c) (2 * m) ≤
      72000 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (Fintype.card c : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let μ := supplyMeasure (c := c) (2 * m)
  let S : Set (c × c → ℂ) := {g | 2 * genU0 * (Real.sqrt m / Fintype.card c) < ‖supplyM g‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm_supplyM).measurableSet
  have hM2_int := integrable_norm_supplyM_pow (c := c) (2 * m) 2
  rw [← integral_add_compl hS hM2_int]
  have htail : ∫ g in S, ‖supplyM g‖ ^ 2 ∂μ ≤ 57600 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
    have h := integral_sq_supplyM_tail_le (c := c) hm (u := genU0) le_rfl
    have hexp : Real.exp (-(genU0 * Fintype.card c / 12)) ≤ 1 := by
      rw [Real.exp_le_one_iff, genU0_eq]
      linarith
    calc ∫ g in S, ‖supplyM g‖ ^ 2 ∂μ
        ≤ 16 * genU0 ^ 2 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) *
            Real.exp (-(genU0 * Fintype.card c / 12)) := h
      _ ≤ 16 * genU0 ^ 2 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 57600 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
          rw [genU0_eq]; ring
  have hbulk : ∫ g in Sᶜ, ‖supplyM g‖ ^ 2 ∂μ ≤ 14400 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
    calc ∫ g in Sᶜ, ‖supplyM g‖ ^ 2 ∂μ
        ≤ ∫ _g in Sᶜ, (14400 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2)) ∂μ := by
          refine setIntegral_mono_on hM2_int.integrableOn
            (integrableOn_const (hs := measure_ne_top μ Sᶜ)) hS.compl fun g hg => ?_
          have hle : ‖supplyM g‖ ≤ 2 * genU0 * (Real.sqrt m / Fintype.card c) := not_lt.mp hg
          calc ‖supplyM g‖ ^ 2
              ≤ (2 * genU0 * (Real.sqrt m / Fintype.card c)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = 14400 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
                rw [genU0_eq, mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
                ring
      _ = μ.real Sᶜ * (14400 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (14400 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right
            ((measureReal_mono (Set.subset_univ _)).trans_eq (supplyMeasure_real_univ (2 * m)))
            (by positivity)
      _ = 14400 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := one_mul _
  linarith

end

end Indefinite.LApp
