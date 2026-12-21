import Indefinite.LAppReserveA

/-!
# Controlling the bias with unused pairs (`LAppReserve`, `[H26]`)

Tier C module `LAppReserve` (claim `[H26]`). The first part (`Indefinite.LAppReserveA`: the
normalized generator contraction `normSupplyM`, reserve exchangeability, the first-moment identity,
`reserve_bias`, and the reserve-excess expectation bound `E r_i ≤ (24/n) exp(-u n / 12)`) is
imported and re-exported here; consumers import only this module.

**Paper.** Appendix E (`sections/sampling.tex`), subsection `app:reserve` ("Controlling the bias
with unused pairs", lines 538–569) gives the following estimates (flag
FL15):
* "For the unsigned count we may include `g` in the past. Indeed, the single-register bound in
  Appendix `app:counts` allows arbitrary inputs and only needs the sampling coin to be fresh. Thus
  on good samples the sum of conditional hit probabilities is at most `C u T₀` except with
  probability `C e^{-c u b}`, for `u` sufficiently large. This also bounds `∑_i p_i` up to a
  constant."
* "Markov's inequality gives `∑_i r_i ≤ m / n` except with probability `C n e^{-c u n}`. The total
  absolute bias is thus at most `C n (u ∑_i p_i + ∑_i r_i) / √m ≤ C' u² √m`."
* "Stop the centered count at the unsigned budget `C u T₀`. Freedman's inequality at deviation
  `u √m` gives a tail `C e^{-c u n}` since `T₀ = m / n` and `√m ≥ n`. The actual unsigned count is
  `O(u T₀)` outside the same tail, and the gamma fluctuations are `O(u √m)`."
* "Apply these directional bounds to the marginals of the matrix in `eq:signed` and take a net.
  For `M(g) / max(1, ‖M(g)‖)`, the norm in `eq:signed` is at most `C u² √b` on good samples except
  with probability `C e^{-c' u n}`."
* Product tail for `LAppDerivUV` (`[H27](a)`): "By `eq:gen` and the preceding bound, the product of
  the two norms exceeds `C u³ b` on good samples with probability at most `C e^{-c' u n}` ...
  Integrating the tails separately at each `t` costs `O(m b² e^{-c' n}) = O(b³)`."

**Plan.**
* lower-bound appendix outline:
  * claim `[H26]` (Part 1.D) and proof steps (4)–(6) (Part 2.D); flag FL15 (the unsigned budget
    grows with `u`, `C u T₀`);
  * §5.4 entry `LAppReserve` (`reserve_bias`, `unsigned_budget`, `signed_reserve_norm`), consumed
    by `LAppDerivUV` (`[H27]`).
* Tier C outline: Part 5.8 (row `LAppReserve`: imports `LAppGenerator`, `LAppFreedman`,
  `LAppRecord`; consumer `LAppDerivUV`), Part 6 row X3 (Freedman).

## Names (plan or paper → Lean)

| plan or paper | here |
|---|---|
| `reserve_bias` (`eq:reserve`, `[H26](1)–(3)`) | `reserve_bias`, `reserve_bias_unnorm`, `reserve_excess_expect_le` (`LAppReserveA`) |
| good-sample event (no reset, `I + a S_t ⪰ 3I/4`) | `GoodList` |
| telescoping `∑ C_i X_i C_i ⪯ (2/λ) T₀ I` (self-contained `[H10]`) | `telescoping_sum_le` |
| fresh coin + 3-design sample marginal (arbitrary inputs) | `HasDesignMarginal`, `hasDesignMarginal_recordLaw` |
| `unsigned_budget` (`[H26](4)`, FL15) | `unsigned_budget`, `unsigned_budget_of_le` |
| two-list Gaussian resolution `D_+, D_-` and gamma tail | `res_gaussBra2`, `res_gaussNu2`, `res_sectorVec2`, `res_countWeight2`, `gaussNu2_diff_tail`, `gaussNu2_mixture_diff_tail`, `reQuad_transpose_gaussD` |
| directional signed-count tail with reserve bias (`[H26](4)–(5)`) | `directional_signed_count_tail`, `ReserveDirCoupling` |
| threshold `u₀` for `signed_reserve_norm` | `reserveU0` (`= 1020`) |
| `signed_reserve_norm` (`[H26](6)`) | `signed_reserve_norm`, `signed_reserve_norm_b` |
| product tail with `max(1, ‖M(g)‖)` and tail square integral (`[H27](a)`) | `product_reserve_norm_tail`, `integrableOn_sq_product_tail`, `integral_sq_product_tail_le` |

## Conventions

* Because `LAppReserve` sits on the parallel branch `LAppSupply → LAppGenerator → LAppReserve`
  (importing only `LAppGenerator`, `LAppFreedman`, and `LAppRecord`), it does not import
  `LAppGoodSamples`, `LAppTelescoping`, `LAppCountsDir`, `LAppSymExt`, or `LAppSignedL`. Instead:
  * `GoodList` captures the no-reset lower bound `(3/4) I ⪯ I + a S_t` (`∀ t ≤ L`), which
    `LAppGoodSamples.on_good` supplies in `LAppDerivUV`;
  * `HasDesignMarginal` captures the fresh-coin 3-design marginal on a list (holding for
    `LAppRecord.recordLaw` and for any combined measurement device in `LAppDerivUV` that splits
    only the `none` tails branch, even at fixed `g` with correlated supply inputs);
  * `res_gaussNu2` is the two-list Gaussian measure for independent resolutions of the `+` and `-`
    surviving lists, fed by `LAppSymExt` in `LAppDerivUV`.
* Scaling the Freedman and gamma deviations by `C_u ≥ 1` keeps every decay exponent independent of
  `λ` (`≥ u n / 102`), so the `1/4`-net (`|𝒩| ≤ e^{5n}`) is absorbed at the absolute threshold
  `reserveU0 = 1020`, giving decay `exp(-u n / 204)` (`exp(-5n)` at `u = reserveU0`).
* In `signed_reserve_norm`, the signed matrix is `(Fintype.card c : ℂ)⁻¹ • ((D_pos ω)ᵀ - (D_neg ω)ᵀ)`,
  matching `eq:signed` (`(D_+ᵀ - D_-ᵀ) / n`). Its quadratic form at `z` is
  `(gaussDirVar (star z) g_+ - gaussDirVar (star z) g_-) / n`.

## Consumers

* `LAppDerivUV` (`[H27](a)`):
  * `normSupplyM`, `supplyM_eq_max_smul_normSupplyM`, `norm_normSupplyM_le_one`,
    `normSupplyM_isHermitian` to reduce `L_t(M(g))` to `max(1, ‖M(g)‖) • L_t(M̃(g))`;
  * `reserve_bias`, `reserve_signed_drift_le`, `reserve_excess_lintegral_le` (from `LAppReserveA`)
    for the signed drift of `U_h` at `A` slots;
  * `unsigned_budget_of_le` for the `u`-growing unsigned budget on `GoodList`;
  * `res_gaussNu2`, `gaussNu2_mixture_diff_tail`, `signed_reserve_norm` / `signed_reserve_norm_b`,
    `product_reserve_norm_tail`, and `integral_sq_product_tail_le` to bound the product
    `max(1, ‖M(g)‖) · ‖(D_+ᵀ - D_-ᵀ)/n‖` and integrate its squared tail over `g` and `t`.

## Proof routes

* `norm_Ci_le_two`: classical split on `Ci`: on reset `Ci = 1` (`‖1‖ ≤ 2`); otherwise
  `(1/2) • 1 ≤ 1 + a S` implies all eigenvalues of `1 + a S` are `≥ 1/2`, so the eigenvalues of
  its inverse lie in `(0, 2]`, hence `‖Ci‖ ≤ 2` via `exists_unit_abs_reQuad_eq_norm`.
* `telescoping_sum_le`: on `GoodList`, no reset occurs (`1/2 ≤ 3/4`), so `C_i = (1 + a S_i)⁻¹`
  with `0 ≤ C_i ≤ (4/3) • 1` for all `i ≤ L`. Exact identity
  `C_i - C_{i+1} = a C_i X_i C_i - a² C_i X_i C_{i+1} X_i C_i` (`Si_succ` from `LAppRecord`),
  `X_i² = (n - 1) X_i + n I` (`LAppDesign.shadow_mul_self` on sampled slots in list `ℓ`, `0`
  otherwise), and `C_{i+1} ≤ (4/3) • 1`, `C_i² ≤ (16/9) • 1`. Sum over `i : Fin L` (telescoping
  `C_0 - C_L = 1 - C_L ≤ 1`) to get `c • S ≤ d • 1` with `c = a (1 - (4/3) a (2^k - 1)) ≥ (2/3) a > 0`
  and `d = 1 + (64/27) a² 2^k L_list ≤ 4/3` (using `2^k ≤ b`, `L_list ≤ 2 b 4^k`, `lam ≤ 1/4`).
  Divide directly by `c > 0` (linear, no positivity of `S` needed) and use `d / c ≤ (4/3) / ((2/3) a) = 2 / a`.
* `hasDesignMarginal_recordLaw`: at `prefixMass i r = 0` take `ρ = 0`; otherwise divide
  `QIT.partialTraceB` (for `.uA`/`.uB`) or `QIT.partialTraceA` (for `.v`) of `envPairState` by
  `prefixMass i r`, using `recordLaw_sum_u`, `recordLaw_sum_v`, `envPairState_posSemidef`,
  `trace_envPairState_le`, `norm_slotOp_mulVec_le`, and `Records.condProb_next_eq`.
* `condExp_weightedEstQuad_sq_le` / `condExp_weightedEstQuad_nonneg`: on slots in list `ℓ`,
  `Ci i` is predictable (`Ci_dependsBefore`), so it pulls out of `condExp` (`condExp_eq_sum_update`).
  Group outcomes by the active design index `k₀ : Fin des.K` (`none` contributes `0`), substitute
  `HasDesignMarginal`, and apply `Design.shadow_second` (resp. `Design.shadow_mean_re` /
  `Design.shadow_mean_conj`) to `y = Ci *ᵥ z` (conjugated at `B` on `.v`, using `Design.quad_star`),
  noting `‖y‖ ≤ 2` from `norm_Ci_le_two`.
* `unsigned_budget`: apply `Records.freedman_centered_final` (`LAppFreedman`) to
  `f i r = weightedEstQuad ... z i (sampSeq r)` with `M = 4 * 2^k` (`abs_shadow_le`,
  `norm_Ci_le_two`), variance proxy `V i = if inList pat ℓ i then 24 else 0`
  (`condExp_weightedEstQuad_sq_le`, sum `≤ 48 m = 48 · 2^k · T₀`), and `t = u T₀`. On `GoodList`,
  `∑ f_i ≤ (2/lam) T₀` (`telescoping_sum_le`), so `∑ condExp f_i > (2/lam + 1) u T₀` forces
  `|∑ (f_i - condExp f_i)| ≥ u T₀`; check `(u T₀)² / (2 (48 n T₀ + (8/3) n u T₀)) ≥ u b / 102`.
* `res_gaussNu2` / `mgf_fst_gaussNu2_sector` / `mgf_snd_gaussNu2_sector` / `gaussNu2_diff_tail`:
  Fubini (`Measure.prod`, `integral_prod`) integrates out the unused factor via
  `integral_normSq_gaussBra` (`LAppGaussRes`), reducing each marginal MGF to
  `LAppGaussMGF.mgf_gaussDirVar_sector`. Split `res_gaussNu2` over sectors `(K₁, K₂)` using
  `countProj_commute_gaussTs` and `countProj_mul_countProj` on each factor. On
  `K₁ + K₂ ≤ B_tot ∧ |K₁ - K₂| ≤ B_diff`, `|X₁ - X₂| > B_diff + 2 t_gam` forces
  `|X₁ - (n + K₁)| ≥ t_gam` or `|X₂ - (n + K₂)| ≥ t_gam`; apply `LAppChernoff.tail_of_mgf` to each
  marginal (monotonicity in shape `n + K_j ≤ n + B_tot`).
* `directional_signed_count_tail`: split both events on `∑ condExp X_tot ≤ C_u u T₀` (`hub`,
  with `m / n² ≥ n` from `n³ ≤ m`). On the unsigned budget: (a) `Records.count_le_of_predictable_budget`
  at `B = t = C_u u T₀` bounds `{2 C_u u T₀ < ∑ X_tot}` by `exp(-(3/8) C_u u T₀) ≤ exp(-u n / 102)`;
  (b) Markov (`Records.toOuterMeasure_le_ofReal_expect_div`) integrated over `g` bounds
  `{m / n < ∑ R_i}` by `C_r exp(-u n / 12)`; (c) on `∑ condExp X_tot ≤ C_u u T₀ ∧ ∑ R_i ≤ m / n`,
  `hdrift` bounds `∑ |condExp Y_i| ≤ C_dr (C_u + 1) u² √m`, and `Records.freedman_final_of_le` at
  `R = 2`, `σ² = C_u u T₀`, `t = C_u u √m` gives `2 exp(-(3/10) u n) ≤ 2 exp(-u n / 102)`.
* `signed_reserve_norm`: apply `LAppNet.measure_lt_norm_le` (`LAppNet`) to the Hermitian matrix
  `n⁻¹ • (D_posᵀ - D_negᵀ)`. For each `z ∈ sphereNet c`, combine the coupling inequality with
  `directional_signed_count_tail` and check the gamma exponent `min(t_gam²/(n + B_tot), t_gam)/4 ≥ u n / 12`
  (using `n ≤ √m ≤ m / n`, `C_u ≥ 1`, `u ≥ 1`). Multiply by `|sphereNet c| ≤ exp(5n)`
  (`card_sphereNet_le_exp`) and use `5n ≤ u n / 204` for `u ≥ reserveU0 = 1020`.
* `product_reserve_norm_tail`: union bound against `{2 u (√m / n) < ‖supplyM (g ω)‖}`, whose
  measure equals `(supplyMeasure (2m)).real {2 u (√m / n) < ‖supplyM ·‖} ≤ 2 exp(-u n / 12)` by
  `M_tail_div` (`LAppGenerator`) and `continuous_norm_supplyM`.
* `integral_sq_product_tail_le`: layer cake on `Z = Y / (A b)` (`t = u⁶`, `dt = 6 u⁵ du` on
  `[u₀, ∞)`), using exact integration by parts for `∫_{u₀}^∞ u⁵ exp(-α u) du` with
  `α = n / 204`, `α u₀ = 5 n ≥ 5`, giving `≤ (1 + 6 * 0.70208) C_tail u₀⁶ exp(-5n) ≤ 7 C_tail u₀⁶ exp(-5n)`.

Private helpers go in the namespace `Indefinite.LApp.LAppReserveAux`.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace LAppReserveAux

private theorem real_smul_eq_complex_smul {α : Type*} (r : ℝ) (M : Matrix α α ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

private theorem norm_one_le_one {α : Type*} [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := α) (𝕜 := ℂ) 1]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, map_one, ContinuousLinearMap.one_apply]

private theorem card_dat (k : ℕ) : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by
  simp [TC.Dat]

private theorem inv_spec_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hle : (c : ℂ) • (1 : Matrix α α ℂ) ≤ M) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ M⁻¹.IsHermitian ∧
      0 ≤ M⁻¹ ∧ M⁻¹ ≤ (c⁻¹ : ℝ) • (1 : Matrix α α ℂ) ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  let U : Matrix α α ℂ := (hM.eigenvectorUnitary : Matrix α α ℂ)
  let ev : α → ℝ := hM.eigenvalues
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U :=
    hM.spectral_theorem
  have hUU : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2)
  have hU'U : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2)
  have hev : ∀ i : α, c ≤ ev i := by
    intro i
    let vi : EuclideanSpace ℂ α := hM.eigenvectorBasis i
    have hvi : ‖vi‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (WithLp.ofLp vi)
    have hmv : M *ᵥ WithLp.ofLp vi = (ev i : ℂ) • WithLp.ofLp vi :=
      hM.mulVec_eigenvectorBasis i
    have hre := (Complex.nonneg_iff.mp hq).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hmv, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re] at hre
    have hv1 : star (WithLp.ofLp vi) ⬝ᵥ WithLp.ofLp vi = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hvi]
      simp
    rw [hv1, mul_one, mul_one, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith
  have hev_pos : ∀ i : α, 0 < ev i := fun i => lt_of_lt_of_le hc (hev i)
  let N : Matrix α α ℂ := U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U
  have hdiag_mul : Matrix.diagonal (RCLike.ofReal ∘ ev) *
      Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hev_pos i).ne')]
  have hdiag_mul' : Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) *
      Matrix.diagonal (RCLike.ofReal ∘ ev) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hev_pos i).ne')]
  have hMN : M * N = 1 := by
    rw [hspec]
    dsimp [N]
    calc U * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U *
            (U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U)
        = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * (star U * U) *
            Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ ev) *
            Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ))) * star U := by
          rw [hU'U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_mul, Matrix.mul_one, hUU]
  have hNM : N * M = 1 := by
    rw [hspec]
    dsimp [N]
    calc U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * star U *
            (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U)
        = U * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * (star U * U) *
            Matrix.diagonal (RCLike.ofReal ∘ ev) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ ev)) * star U := by
          rw [hU'U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_mul', Matrix.mul_one, hUU]
  have hinv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  have hNh : N.IsHermitian := by
    show Nᴴ = N
    dsimp [N]
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
      Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hN0 : 0 ≤ N := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hd : (Matrix.diagonal fun i => ((ev i)⁻¹ : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [show ((ev i)⁻¹ : ℂ) = (((ev i)⁻¹ : ℝ) : ℂ) by simp]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr (hev_pos i).le)
    have h1 := hd.mul_mul_conjTranspose_same U
    simpa only [Matrix.star_eq_conjTranspose] using h1
  have hNle : N ≤ (c⁻¹ : ℝ) • (1 : Matrix α α ℂ) := by
    rw [Matrix.le_iff]
    have hsub : (c⁻¹ : ℝ) • (1 : Matrix α α ℂ) - N =
        U * Matrix.diagonal (fun i => ((c⁻¹ - (ev i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (c⁻¹ : ℝ) • (1 : Matrix α α ℂ) =
          U * Matrix.diagonal (fun _ => ((c⁻¹ : ℝ) : ℂ)) * Uᴴ := by
        have hd_eq : Matrix.diagonal (fun _ : α => ((c⁻¹ : ℝ) : ℂ)) =
            ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hd_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          ← Matrix.star_eq_conjTranspose, hUU, real_smul_eq_complex_smul]
      rw [h1]
      dsimp [N]
      rw [Matrix.star_eq_conjTranspose, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_sub, Complex.ofReal_inv]
      · simp [hij]
    rw [hsub]
    have hd : (Matrix.diagonal fun i => ((c⁻¹ - (ev i)⁻¹ : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      refine Complex.zero_le_real.mpr (sub_nonneg.mpr ?_)
      exact inv_anti₀ hc (hev i)
    exact hd.mul_mul_conjTranspose_same U
  have hNnorm : ‖N‖ ≤ c⁻¹ := by
    by_cases hα : Nonempty α
    · obtain ⟨z, hz, hnorm⟩ := exists_unit_abs_reQuad_eq_norm hNh
      rw [← hnorm, abs_of_nonneg (reQuad_nonneg (Matrix.nonneg_iff_posSemidef.mp hN0) z)]
      have hle_q : reQuad N z ≤ reQuad ((c⁻¹ : ℝ) • (1 : Matrix α α ℂ)) z := by
        have h := reQuad_nonneg (Matrix.le_iff.mp hNle) z
        rw [reQuad_sub] at h
        linarith
      rw [reQuad_smul, reQuad_one, hz, one_pow, mul_one] at hle_q
      exact hle_q
    · haveI : IsEmpty α := not_nonempty_iff.mp hα
      have hNzero : N = 0 := by ext i; exact isEmptyElim i
      rw [hNzero, norm_zero]
      exact inv_nonneg.mpr hc.le
  rw [hinv]
  exact ⟨hMN, hNM, hNh, hN0, hNle, hNnorm⟩

private theorem est_eq_zero_of_not_inList {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (i : Fin L) (h : inList pat ℓ i ≠ true) (x : SampleRec des) :
    est des pat ℓ i x = 0 := by
  cases ℓ with
  | uA =>
    cases hp : pat i
    · simp [inList, hp] at h
    · simp [est, hp]
  | uB =>
    cases hp : pat i
    · simp [est, hp]
    · simp [inList, hp] at h
  | v => simp [inList] at h

private theorem est_unit_of_some {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (i : Fin L) (h : inList pat ℓ i = true) (ku kv : Fin des.K) :
    ∃ g : TC.Dat k → ℂ, star g ⬝ᵥ g = 1 ∧ est des pat ℓ i (some (ku, kv)) = shadow g := by
  cases ℓ with
  | uA =>
    cases hp : pat i
    · exact ⟨des.g ku, des.g_unit ku, by simp [est, estU, hp]⟩
    · simp [inList, hp] at h
  | uB =>
    cases hp : pat i
    · simp [inList, hp] at h
    · exact ⟨des.g ku, des.g_unit ku, by simp [est, estU, hp]⟩
  | v =>
    cases hp : pat i
    · exact ⟨des.g kv, des.g_unit kv, by simp [est, estV, hp]⟩
    · exact ⟨star (des.g kv), des.conj.g_unit kv, by simp [est, estV, hp, shadow_star]⟩

private theorem est_mul_self_of_inList {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (i : Fin L) (h : inList pat ℓ i = true) (x : SampleRec des) :
    est des pat ℓ i x * est des pat ℓ i x =
      ((2 : ℝ) ^ k - 1 : ℝ) • est des pat ℓ i x +
        if x.isSome = true then ((2 : ℝ) ^ k : ℝ) • (1 : CMatrix (TC.Dat k)) else 0 := by
  cases x with
  | none => simp [est_none]
  | some p =>
    obtain ⟨g, hg, he⟩ := est_unit_of_some des pat ℓ i h p.1 p.2
    rw [he, shadow_mul_self hg]
    simp only [Option.isSome_some, ↓reduceIte, real_smul_eq_complex_smul, TC.card_dat,
      Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]

private theorem norm_est_quad_le {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (i : Fin L) (x : SampleRec des) (y : EuclideanSpace ℂ (TC.Dat k)) :
    |reQuad (est des pat ℓ i x) y| ≤ (2 : ℝ) ^ k * ‖y‖ ^ 2 := by
  by_cases h : inList pat ℓ i = true
  · cases x with
    | none =>
      rw [est_none, reQuad_zero, abs_zero]
      positivity
    | some p =>
      obtain ⟨g, hg, he⟩ := est_unit_of_some des pat ℓ i h p.1 p.2
      rw [he]
      have h1 := abs_shadow_le hg (WithLp.ofLp y)
      have hn : (star (WithLp.ofLp y) ⬝ᵥ WithLp.ofLp y).re = ‖y‖ ^ 2 := by
        rw [← reQuad_one y, reQuad_def, Matrix.one_mulVec]
      rw [hn, card_dat] at h1
      simpa only [reQuad_def] using h1
  · rw [est_eq_zero_of_not_inList des pat ℓ i h x, reQuad_zero, abs_zero]
    positivity

private theorem partialTraceB_posSemidef {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Pmat : Matrix (α × β) (α × β) ℂ} (hP : Pmat.PosSemidef) :
    (QIT.partialTraceB Pmat).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun y => ?_⟩
  · ext u u'
    simp only [Matrix.conjTranspose_apply, QIT.partialTraceB, star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := congrFun (congrFun hP.isHermitian.eq (u, v)) (u', v)
    simpa [Matrix.conjTranspose_apply] using this
  · have heq : star y ⬝ᵥ (QIT.partialTraceB Pmat *ᵥ y) =
        ∑ v : β, star (fun p : α × β => if p.2 = v then y p.1 else 0) ⬝ᵥ
          (Pmat *ᵥ fun p : α × β => if p.2 = v then y p.1 else 0) := by
      simp only [dotProduct, Matrix.mulVec, QIT.partialTraceB, Pi.star_apply,
        Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      calc ∑ u : α, ∑ u' : α, ∑ v : β, star (y u) * (Pmat (u, v) (u', v) * y u')
          = ∑ v : β, ∑ u : α, ∑ u' : α, star (y u) * (Pmat (u, v) (u', v) * y u') :=
            (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single v]
            · simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun u' _ => ?_
              rw [Finset.sum_eq_single v]
              · simp
              · intro v' _ hv'; simp [hv']
              · intro h0; exact absurd (Finset.mem_univ v) h0
            · intro v' _ hv'; simp [hv']
            · intro h0; exact absurd (Finset.mem_univ v) h0
    rw [heq]
    exact Finset.sum_nonneg fun v _ => hP.dotProduct_mulVec_nonneg _

private theorem partialTraceA_posSemidef {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Pmat : Matrix (α × β) (α × β) ℂ} (hP : Pmat.PosSemidef) :
    (QIT.partialTraceA Pmat).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun y => ?_⟩
  · ext v v'
    simp only [Matrix.conjTranspose_apply, QIT.partialTraceA, star_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := congrFun (congrFun hP.isHermitian.eq (u, v)) (u, v')
    simpa [Matrix.conjTranspose_apply] using this
  · have heq : star y ⬝ᵥ (QIT.partialTraceA Pmat *ᵥ y) =
        ∑ u : α, star (fun p : α × β => if p.1 = u then y p.2 else 0) ⬝ᵥ
          (Pmat *ᵥ fun p : α × β => if p.1 = u then y p.2 else 0) := by
      simp only [dotProduct, Matrix.mulVec, QIT.partialTraceA, Pi.star_apply,
        Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      calc ∑ v : β, ∑ v' : β, ∑ u : α, star (y v) * (Pmat (u, v) (u, v') * y v')
          = ∑ u : α, ∑ v : β, ∑ v' : β, star (y v) * (Pmat (u, v) (u, v') * y v') :=
            (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun v _ => ?_
              simp only [↓reduceIte]
              rw [Finset.sum_eq_single u]
              · simp
              · intro u' _ hu'; simp [hu']
              · intro h0; exact absurd (Finset.mem_univ u) h0
            · intro u' _ hu'; simp [hu']
            · intro h0; exact absurd (Finset.mem_univ u) h0
    rw [heq]
    exact Finset.sum_nonneg fun u _ => hP.dotProduct_mulVec_nonneg _

private theorem reQuad_conj_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {C : Matrix α α ℂ} (hC : C.IsHermitian) (M : Matrix α α ℂ) (z : EuclideanSpace ℂ α) :
    reQuad (C * M * C) z = (star (C *ᵥ WithLp.ofLp z) ⬝ᵥ (M *ᵥ (C *ᵥ WithLp.ofLp z))).re := by
  rw [reQuad_def, Matrix.star_mulVec, hC.eq, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem norm_mulVec_le_opNorm {α : Type*} [Fintype α] [DecidableEq α]
    (C : Matrix α α ℂ) (z : EuclideanSpace ℂ α) :
    (star (C *ᵥ WithLp.ofLp z) ⬝ᵥ (C *ᵥ WithLp.ofLp z)).re ≤ ‖C‖ ^ 2 * ‖z‖ ^ 2 := by
  let w : EuclideanSpace ℂ α := Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) C z
  have hw : WithLp.ofLp w = C *ᵥ WithLp.ofLp z := rfl
  have h1 : (star (C *ᵥ WithLp.ofLp z) ⬝ᵥ (C *ᵥ WithLp.ofLp z)).re = ‖w‖ ^ 2 := by
    rw [← hw, ← reQuad_one w, reQuad_def, Matrix.one_mulVec]
  rw [h1, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg w) ?_ 2
  calc ‖w‖ ≤ ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) C‖ * ‖z‖ :=
        (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) C).le_opNorm z
    _ = ‖C‖ * ‖z‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]

private theorem quad_shadow_star_eq {α : Type*} [Fintype α] [DecidableEq α]
    (g y : α → ℂ) :
    (star y ⬝ᵥ (shadow (star g) *ᵥ y)).re = (star (star y) ⬝ᵥ (shadow g *ᵥ star y)).re := by
  rw [shadow_star]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end LAppReserveAux

/-! ### Good-list event, telescoping and the `u`-growing unsigned budget (FL15, `[H26](4)`) -/

section UnsignedBudget

variable {k L : ℕ}

/-- The no-reset good-sample event on list `ℓ` (`[H9]`, `[H10]`, `[H26]`):
`I + a S_t ⪰ (3/4) I` at every time `t ≤ L`. Supplied by `LAppGoodSamples.on_good` in
`LAppDerivUV`. -/
def GoodList (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) :
    Set (SampleSeq L des) :=
  {r | ∀ t : ℕ, t ≤ L →
    (3 / 4 : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r}

/-- The sample weight `C_i` always has operator norm at most `2` (even off `GoodList`, because of
the reset rule `I + a S ⋡ I/2`). -/
theorem norm_Ci_le_two (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (t : ℕ) (r : SampleSeq L des) : ‖Ci des pat a ℓ t r‖ ≤ 2 := by
  by_cases h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r
  · rw [Ci_of_le des pat a ℓ t r h]
    have hM : (1 + (a : ℂ) • Si des pat ℓ t r).IsHermitian :=
      Matrix.isHermitian_one.add
        ((Si_isHermitian des pat ℓ t r).smul (show IsSelfAdjoint (a : ℂ) by simp [IsSelfAdjoint]))
    have hle : ((2⁻¹ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r := by
      simpa only [show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num] using h
    have hb := (LAppReserveAux.inv_spec_bounds hM (by norm_num : (0 : ℝ) < 2⁻¹) hle).2.2.2.2.2
    norm_num at hb
    exact hb
  · rw [Ci_of_not_le des pat a ℓ t r h]
    exact LAppReserveAux.norm_one_le_one.trans (by norm_num)

/-- **Self-contained telescoping (`[H10]`)**: on `GoodList`, for `0 < λ ≤ 1/4`, `2^k ≤ b`,
`m = b · 4^k`, `a = λ / (b · 2^k)`, and list length `≤ 2 m`,
`∑ i, C_i X_i C_i ⪯ (2 / λ) T₀ I` with `T₀ = b · 2^k`. -/
theorem telescoping_sum_le (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    {lam b : ℝ} {m : ℕ} (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (hb : (2 : ℝ) ^ k ≤ b)
    (hm : (m : ℝ) = b * (4 : ℝ) ^ k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * m)
    {r : SampleSeq L des} (hr : r ∈ GoodList des pat (lam / (b * (2 : ℝ) ^ k)) ℓ) :
    ∑ i : Fin L,
        Ci des pat (lam / (b * (2 : ℝ) ^ k)) ℓ i r * est des pat ℓ i (r i) *
          Ci des pat (lam / (b * (2 : ℝ) ^ k)) ℓ i r ≤
      (((2 / lam) * (b * (2 : ℝ) ^ k) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  set n : ℝ := (2 : ℝ) ^ k
  have hn_pos : 0 < n := by positivity
  have hn_ge1 : 1 ≤ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hb_pos : 0 < b := lt_of_lt_of_le hn_pos hb
  set a : ℝ := lam / (b * n)
  have ha_pos : 0 < a := by positivity
  let M : ℕ → CMatrix (TC.Dat k) := fun t => 1 + (a : ℂ) • Si des pat ℓ t r
  let C : ℕ → CMatrix (TC.Dat k) := fun t => Ci des pat a ℓ t r
  have hM_herm : ∀ t, (M t).IsHermitian := fun t =>
    Matrix.isHermitian_one.add
      ((Si_isHermitian des pat ℓ t r).smul (show IsSelfAdjoint (a : ℂ) by simp [IsSelfAdjoint]))
  have hC_spec : ∀ t, t ≤ L →
      M t * C t = 1 ∧ C t * M t = 1 ∧ (C t).IsHermitian ∧
        0 ≤ C t ∧ C t ≤ (4 / 3 : ℝ) • (1 : CMatrix (TC.Dat k)) := by
    intro t ht
    have h34 : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ M t := by
      simpa only [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by norm_num] using hr t ht
    have h12 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ M t := by
      refine le_trans ?_ h34
      rw [Matrix.le_iff]
      have hsub : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) -
          (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) =
          ((1 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
        rw [← sub_smul]; congr 1; norm_num
      rw [hsub]
      exact (Matrix.PosSemidef.one).smul (Complex.zero_le_real.mpr (by norm_num))
    have hCeq : C t = (M t)⁻¹ := Ci_of_le des pat a ℓ t r h12
    rw [hCeq]
    have hbnd := LAppReserveAux.inv_spec_bounds (hM_herm t) (by norm_num : (0 : ℝ) < 3 / 4) h34
    exact ⟨hbnd.1, hbnd.2.1, hbnd.2.2.1, hbnd.2.2.2.1, by simpa only [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] using hbnd.2.2.2.2.1⟩
  have hstep : ∀ i : Fin L,
      (a * (1 - (4 / 3) * a * (n - 1))) • (C i * est des pat ℓ i (r i) * C i) ≤
        (C i - C (i.1 + 1)) +
          (if inList pat ℓ i = true then ((64 / 27) * a ^ 2 * n) • (1 : CMatrix (TC.Dat k)) else 0) := by
    intro i
    set X := est des pat ℓ i (r i)
    have hXh : X.IsHermitian := est_isHermitian des pat ℓ i (r i)
    have hMi1 : M (i.1 + 1) = M i + (a : ℂ) • X := by
      dsimp [M]
      rw [Si_succ, dif_pos i.2, smul_add, add_assoc]
    have hCi := hC_spec i (le_of_lt i.2)
    have hCi1 := hC_spec (i.1 + 1) i.2
    have hdiff_R : C i - C (i.1 + 1) = (a : ℂ) • (C i * X * C (i.1 + 1)) := by
      calc C i - C (i.1 + 1)
          = C i * (M (i.1 + 1) * C (i.1 + 1)) - (C i * M i) * C (i.1 + 1) := by
            rw [hCi1.1, hCi.2.1, Matrix.mul_one, Matrix.one_mul]
        _ = C i * (M (i.1 + 1) - M i) * C (i.1 + 1) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (a : ℂ) • (C i * X * C (i.1 + 1)) := by
            rw [hMi1, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
    have hdiff_L : C i - C (i.1 + 1) = (a : ℂ) • (C (i.1 + 1) * X * C i) := by
      calc C i - C (i.1 + 1)
          = (C (i.1 + 1) * M (i.1 + 1)) * C i - C (i.1 + 1) * (M i * C i) := by
            rw [hCi1.2.1, hCi.1, Matrix.one_mul, Matrix.mul_one]
        _ = C (i.1 + 1) * (M (i.1 + 1) - M i) * C i := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (a : ℂ) • (C (i.1 + 1) * X * C i) := by
            rw [hMi1, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
    have htel : C i - C (i.1 + 1) =
        (a : ℂ) • (C i * X * C i) - (a ^ 2 : ℝ) • (C i * X * C (i.1 + 1) * X * C i) := by
      have h1 : (a : ℂ) • (C i * X * C i) - (C i - C (i.1 + 1)) =
          (a : ℂ) • (C i * X * (C i - C (i.1 + 1))) := by
        conv_lhs => arg 2; rw [hdiff_R]
        rw [← smul_sub, ← Matrix.mul_sub]
      rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
      symm
      rw [h1, hdiff_L, Matrix.mul_smul, smul_smul, LAppReserveAux.real_smul_eq_complex_smul]
      congr 1
      · push_cast; ring
      · simp only [Matrix.mul_assoc]
    by_cases hin : inList pat ℓ i = true
    · rw [if_pos hin]
      have hquad_le : C i * X * C (i.1 + 1) * X * C i ≤
          (4 / 3 : ℝ) • (C i * (X * X) * C i) := by
        rw [Matrix.le_iff]
        have heq : (4 / 3 : ℝ) • (C i * (X * X) * C i) - C i * X * C (i.1 + 1) * X * C i =
            (X * C i)ᴴ * ((4 / 3 : ℝ) • (1 : CMatrix (TC.Dat k)) - C (i.1 + 1)) * (X * C i) := by
          rw [Matrix.conjTranspose_mul, hCi.2.2.1.eq, hXh.eq]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
        rw [heq]
        exact (Matrix.le_iff.mp hCi1.2.2.2.2).conjTranspose_mul_mul_same (X * C i)
      have hX2 : X * X ≤ (n - 1) • X + n • (1 : CMatrix (TC.Dat k)) := by
        rw [LAppReserveAux.est_mul_self_of_inList des pat ℓ i hin (r i)]
        split_ifs
        · exact le_rfl
        · rw [Matrix.le_iff, add_zero, add_sub_cancel_left]
          exact Matrix.PosSemidef.one.smul hn_pos.le
      have hCX2 : C i * (X * X) * C i ≤
          (n - 1) • (C i * X * C i) + n • (C i * C i) := by
        rw [Matrix.le_iff]
        have heq : ((n - 1) • (C i * X * C i) + n • (C i * C i)) - C i * (X * X) * C i =
            (C i)ᴴ * (((n - 1) • X + n • (1 : CMatrix (TC.Dat k))) - X * X) * C i := by
          rw [hCi.2.2.1.eq]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
        rw [heq]
        exact (Matrix.le_iff.mp hX2).conjTranspose_mul_mul_same (C i)
      have hC2 : C i * C i ≤ (16 / 9 : ℝ) • (1 : CMatrix (TC.Dat k)) := by
        rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun y => ?_⟩
        · exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint (16 / 9 : ℝ) by rfl)).sub
            (by show (C i * C i)ᴴ = C i * C i; rw [Matrix.conjTranspose_mul, hCi.2.2.1.eq])
        · have hnormC : ‖C i‖ ≤ 4 / 3 := by
            obtain ⟨z, hz, hnm⟩ := exists_unit_abs_reQuad_eq_norm hCi.2.2.1
            rw [← hnm, abs_of_nonneg (reQuad_nonneg (Matrix.nonneg_iff_posSemidef.mp hCi.2.2.2.1) z)]
            have hq := reQuad_nonneg (Matrix.le_iff.mp hCi.2.2.2.2) z
            rw [reQuad_sub, reQuad_smul, reQuad_one, hz, one_pow, mul_one] at hq
            linarith
          let zy : EuclideanSpace ℂ (TC.Dat k) := WithLp.toLp 2 y
          have hle_q := LAppReserveAux.norm_mulVec_le_opNorm (C i) zy
          have hsq : ‖C i‖ ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith [norm_nonneg (C i)]
          have hy2 : (star y ⬝ᵥ y).re = ‖zy‖ ^ 2 := by
            rw [← reQuad_one zy, reQuad_def, Matrix.one_mulVec]
          have him : ∀ v : TC.Dat k → ℂ, (star v ⬝ᵥ v).im = 0 := fun v => by
            simp only [dotProduct, Pi.star_apply, Complex.im_sum]
            exact Finset.sum_eq_zero fun x _ => by
              change (starRingEnd ℂ (v x) * v x).im = 0
              rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
          have hquad : star y ⬝ᵥ ((C i * C i) *ᵥ y) = star (C i *ᵥ y) ⬝ᵥ (C i *ᵥ y) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hCi.2.2.1.eq]
          have heq : star y ⬝ᵥ (((16 / 9 : ℝ) • (1 : CMatrix (TC.Dat k)) - C i * C i) *ᵥ y) =
              (((16 / 9 : ℝ) * (star y ⬝ᵥ y).re - (star (C i *ᵥ y) ⬝ᵥ (C i *ᵥ y)).re : ℝ) : ℂ) := by
            rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_smul, hquad, Complex.real_smul]
            apply Complex.ext
            · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
            · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, him y, him (C i *ᵥ y), mul_zero, sub_self]
          rw [heq]
          exact Complex.zero_le_real.mpr (by rw [hy2]; nlinarith [sq_nonneg ‖zy‖])
      have hterm : C i * X * C (i.1 + 1) * X * C i ≤
          ((4 / 3) * (n - 1)) • (C i * X * C i) + ((64 / 27) * n) • (1 : CMatrix (TC.Dat k)) := by
        calc C i * X * C (i.1 + 1) * X * C i
            ≤ (4 / 3 : ℝ) • (C i * (X * X) * C i) := hquad_le
          _ ≤ (4 / 3 : ℝ) • ((n - 1) • (C i * X * C i) + n • (C i * C i)) := by
              rw [Matrix.le_iff, ← smul_sub]
              exact (Matrix.le_iff.mp hCX2).smul (by norm_num : (0 : ℝ) ≤ 4 / 3)
          _ = ((4 / 3) * (n - 1)) • (C i * X * C i) + ((4 / 3) * n) • (C i * C i) := by
              simp only [smul_add, smul_smul]
          _ ≤ ((4 / 3) * (n - 1)) • (C i * X * C i) +
                ((4 / 3) * n) • ((16 / 9 : ℝ) • (1 : CMatrix (TC.Dat k))) := by
              rw [Matrix.le_iff, add_sub_add_left_eq_sub, ← smul_sub]
              exact (Matrix.le_iff.mp hC2).smul (by positivity : (0 : ℝ) ≤ 4 / 3 * n)
          _ = _ := by rw [smul_smul]; congr 2; ring
      have hscaled : (a ^ 2 : ℝ) • (C i * X * C (i.1 + 1) * X * C i) ≤
          ((4 / 3) * a ^ 2 * (n - 1)) • (C i * X * C i) +
            ((64 / 27) * a ^ 2 * n) • (1 : CMatrix (TC.Dat k)) := by
        rw [Matrix.le_iff]
        have h := (Matrix.le_iff.mp hterm).smul (sq_nonneg a)
        convert h using 1
        simp only [smul_sub, smul_add, smul_smul, LAppReserveAux.real_smul_eq_complex_smul]
        congr 2 <;> congr 1 <;> push_cast <;> ring
      rw [Matrix.le_iff] at hscaled ⊢
      convert hscaled using 1
      rw [htel, ← LAppReserveAux.real_smul_eq_complex_smul]
      simp only [LAppReserveAux.real_smul_eq_complex_smul]
      module
    · rw [if_neg hin, add_zero]
      have hX0 : X = 0 := LAppReserveAux.est_eq_zero_of_not_inList des pat ℓ i hin (r i)
      rw [hX0] at htel ⊢
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero] at htel ⊢
      rw [htel]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  rw [← Finset.smul_sum, Finset.sum_add_distrib] at hsum
  have htel_sum : ∑ i : Fin L, (C i - C (i.1 + 1)) ≤ 1 := by
    have heq : ∑ i : Fin L, (C i - C (i.1 + 1)) = C 0 - C L := by
      have h := Finset.sum_range_sub' C L
      exact (Fin.sum_univ_eq_sum_range (fun t => C t - C (t + 1)) L).trans h
    have hC0 : C 0 = 1 := by
      have h0 : M 0 = 1 := by simp [M, Si_zero]
      have h := (hC_spec 0 (Nat.zero_le L)).1
      rwa [h0, Matrix.one_mul] at h
    rw [heq, hC0, Matrix.le_iff, sub_sub_cancel]
    exact Matrix.nonneg_iff_posSemidef.mp (hC_spec L le_rfl).2.2.2.1
  have hconst_sum : ∑ i : Fin L,
      (if inList pat ℓ i = true then ((64 / 27) * a ^ 2 * n) • (1 : CMatrix (TC.Dat k)) else 0) ≤
      (1 / 3 : ℝ) • (1 : CMatrix (TC.Dat k)) := by
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hcard_r : ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) ≤ 2 * m := by
      exact_mod_cast hcard
    have hcoeff : ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) *
        ((64 / 27) * a ^ 2 * n) ≤ 1 / 3 := by
      have ha2 : a ^ 2 * n * (2 * m) = 2 * lam ^ 2 * (n / b) := by
        dsimp [a]
        rw [hm, show (4 : ℝ) ^ k = n ^ 2 by dsimp [n]; rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp [hb_pos.ne', hn_pos.ne']
      have hnb : n / b ≤ 1 := (div_le_one hb_pos).mpr hb
      have hl2 : lam ^ 2 ≤ 1 / 16 := by nlinarith
      calc ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) *
              ((64 / 27) * a ^ 2 * n)
          ≤ (2 * m) * ((64 / 27) * a ^ 2 * n) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (64 / 27) * (a ^ 2 * n * (2 * m)) := by ring
        _ = (64 / 27) * (2 * lam ^ 2 * (n / b)) := by rw [ha2]
        _ ≤ (64 / 27) * (2 * (1 / 16) * 1) := by gcongr
        _ ≤ 1 / 3 := by norm_num
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcoeff)
  set c : ℝ := a * (1 - (4 / 3) * a * (n - 1))
  have hc_ge : (2 / 3) * a ≤ c := by
    have han : a * (n - 1) ≤ 1 / 4 := by
      have h1 : a * n = lam / b := by dsimp [a]; field_simp [hb_pos.ne', hn_pos.ne']
      have h2 : lam / b ≤ lam := div_le_self hlam0.le (hn_ge1.trans hb)
      nlinarith
    dsimp [c]
    nlinarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
  have hS_le : c • ∑ i : Fin L, (C i * est des pat ℓ i (r i) * C i) ≤
      (4 / 3 : ℝ) • (1 : CMatrix (TC.Dat k)) := by
    calc c • ∑ i : Fin L, (C i * est des pat ℓ i (r i) * C i)
        ≤ (∑ i : Fin L, (C i - C (i.1 + 1))) +
            ∑ i : Fin L, (if inList pat ℓ i = true then ((64 / 27) * a ^ 2 * n) • 1 else 0) := hsum
      _ ≤ 1 + (1 / 3 : ℝ) • (1 : CMatrix (TC.Dat k)) := add_le_add htel_sum hconst_sum
      _ = (4 / 3 : ℝ) • (1 : CMatrix (TC.Dat k)) := by
          conv_lhs => arg 1; rw [← one_smul ℝ (1 : CMatrix (TC.Dat k))]
          rw [← add_smul]
          norm_num
  have hdiv : ∑ i : Fin L, (C i * est des pat ℓ i (r i) * C i) ≤
      ((4 / 3) / c) • (1 : CMatrix (TC.Dat k)) := by
    rw [Matrix.le_iff]
    have h := (Matrix.le_iff.mp hS_le).smul (inv_nonneg.mpr hc_pos.le)
    convert h using 1
    simp only [smul_sub, smul_smul]
    rw [show c⁻¹ * (4 / 3 : ℝ) = (4 / 3) / c by ring, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hcoeff_fin : (4 / 3) / c ≤ (2 / lam) * (b * n) := by
    have h1 : (4 / 3) / c ≤ (4 / 3) / ((2 / 3) * a) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hc_ge
    have h2 : (4 / 3) / ((2 / 3) * a) = (2 / lam) * (b * n) := by
      dsimp [a]
      field_simp [hlam0.ne', hb_pos.ne', hn_pos.ne']
      ring
    exact h1.trans_eq h2
  calc ∑ i : Fin L, (C i * est des pat ℓ i (r i) * C i)
      ≤ ((4 / 3) / c) • (1 : CMatrix (TC.Dat k)) := hdiv
    _ ≤ ((2 / lam) * (b * n)) • (1 : CMatrix (TC.Dat k)) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcoeff_fin)
    _ = (((2 / lam) * (b * (2 : ℝ) ^ k) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) :=
        LAppReserveAux.real_smul_eq_complex_smul _ _

/-- The weighted directional sample increment `z† C_i X_i C_i z` at slot `i` (`app:counts`,
`app:reserve`). -/
def weightedEstQuad (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (z : EuclideanSpace ℂ (TC.Dat k)) (i : Fin L) (r : SampleSeq L des) : ℝ :=
  reQuad (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r) z

/-- A finite record process `P` with sample projection `samp` has a fresh fair-coin 3-design sample
marginal on list `ℓ` if, at every slot `i` in list `ℓ` and every past `r`, there is a
subnormalized positive semidefinite state `ρ` (`Tr ρ ≤ 1`) whose 3-design POVM probabilities match
half the conditional probabilities of the list's sample outcomes. This allows arbitrary (including
`g`-conditioned supply) inputs and arbitrary extra measurements on the `none` tails branch. -/
def HasDesignMarginal {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)] (des : Design (TC.Dat k))
    (P : Records L Rec) (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool)
    (ℓ : SampleList) : Prop :=
  ∀ (i : Fin L) (r : (j : Fin L) → Rec j), inList pat ℓ i = true →
    ∃ ρ : CMatrix (TC.Dat k), ρ.PosSemidef ∧ ρ.trace.re ≤ 1 ∧
      ∀ k₀ : Fin des.K,
        P.condProb i {r' | match ℓ, samp i (r' i) with
          | .uA, some (ku, _) => ku = k₀
          | .uB, some (ku, _) => ku = k₀
          | .v,  some (_, kv) => kv = k₀
          | _,   none         => False} r =
          2⁻¹ * (des.povm k₀ * ρ).trace.re

namespace LAppReserveAux

private def listSampleEq {k : ℕ} (des : Design (TC.Dat k)) (ℓ : SampleList) (k₀ : Fin des.K) :
    SampleRec des → Prop
  | none          => False
  | some (ku, kv) => match ℓ with | .uA => ku = k₀ | .uB => ku = k₀ | .v => kv = k₀

end LAppReserveAux

/-- The sample law of `LAppRecord` has a fresh 3-design marginal on every list (`uA`, `uB`, `v`),
for any isometric boxes `VA, VB` and unit input `ψ`. -/
theorem hasDesignMarginal_recordLaw {D : ℕ} {In Out R : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (ℓ : SampleList) :
    HasDesignMarginal des (recordLaw P des VA VB hA hB ψ hψ) (fun _ x => x) P.pattern ℓ := by
  intro i r _
  let Llaw := recordLaw P des VA VB hA hB ψ hψ
  let v := LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i
  let Pmat := envPairState P i v
  set Z := Llaw.prefixMass i r
  by_cases hZ0 : Z = 0
  · refine ⟨0, Matrix.PosSemidef.zero, by simp, fun k₀ => ?_⟩
    unfold Records.condProb
    rw [Llaw.condExp_of_prefixMass_eq_zero hZ0]
    simp
  · have hZpos : 0 < Z := lt_of_le_of_ne (Llaw.prefixMass_nonneg i r) (Ne.symm hZ0)
    have hP_psd : Pmat.PosSemidef := envPairState_posSemidef P i v
    have hP_tr : Pmat.trace.re ≤ Z := by
      have h1 : Pmat.trace.re ≤ ∑ ω, ‖v ω‖ ^ 2 := trace_envPairState_le P i v
      have h2 : ∑ ω, ‖v ω‖ ^ 2 ≤ ∑ ω, ‖recHistory P des VA VB ψ r i ω‖ ^ 2 :=
        norm_slotOp_mulVec_le P VA VB hA hB i _
      have h3 : ∑ ω, ‖recHistory P des VA VB ψ r i ω‖ ^ 2 = Z :=
        (recordLaw_prefixMass P des VA VB hA hB ψ hψ i r).symm
      linarith
    let ρ0 : CMatrix (TC.Dat k) :=
      match ℓ with
      | .uA => QIT.partialTraceB Pmat
      | .uB => QIT.partialTraceB Pmat
      | .v  => QIT.partialTraceA Pmat
    have hρ0_psd : ρ0.PosSemidef := by
      cases ℓ
      · exact LAppReserveAux.partialTraceB_posSemidef hP_psd
      · exact LAppReserveAux.partialTraceB_posSemidef hP_psd
      · exact LAppReserveAux.partialTraceA_posSemidef hP_psd
    have hρ0_tr : ρ0.trace = Pmat.trace := by
      cases ℓ
      · simp only [ρ0, Matrix.trace, Matrix.diag_apply, QIT.partialTraceB, Fintype.sum_prod_type]
      · simp only [ρ0, Matrix.trace, Matrix.diag_apply, QIT.partialTraceB, Fintype.sum_prod_type]
      · simp only [ρ0, Matrix.trace, Matrix.diag_apply, QIT.partialTraceA, Fintype.sum_prod_type]
        exact Finset.sum_comm
    refine ⟨((Z⁻¹ : ℝ) : ℂ) • ρ0, hρ0_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hZpos.le)),
      ?_, fun k₀ => ?_⟩
    · rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hρ0_tr]
      calc Z⁻¹ * Pmat.trace.re ≤ Z⁻¹ * Z := mul_le_mul_of_nonneg_left hP_tr (inv_nonneg.mpr hZpos.le)
        _ = 1 := inv_mul_cancel₀ hZ0
    · let S : Set (SampleSeq P.L des) :=
        {r' | LAppReserveAux.listSampleEq des ℓ k₀ (r' i)}
      have had : Records.DependsUpTo i (S.indicator fun _ => (1 : ℝ)) := by
        intro r1 r2 h
        have hi : r1 i = r2 i := h i le_rfl
        have hiff : r1 ∈ S ↔ r2 ∈ S := by simp only [S, Set.mem_setOf_eq, hi]
        by_cases h1 : r1 ∈ S
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
      unfold Records.condProb
      dsimp only
      refine (Llaw.condExp_congr (g := S.indicator fun _ => (1 : ℝ)) fun r' _ => ?_).trans ?_
      · classical
        rw [Set.indicator_apply, Set.indicator_apply]
        exact if_congr (by cases ℓ <;> cases hri : r' i <;> simp [S, LAppReserveAux.listSampleEq, hri]) rfl rfl
      rw [Llaw.condExp_eq_sum_update had r, Fintype.sum_option]
      have hnone : Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i none) *
          S.indicator (fun _ => (1 : ℝ)) (Function.update r i none) = 0 := by
        rw [Set.indicator_of_notMem (by cases ℓ <;> simp [S, LAppReserveAux.listSampleEq]), mul_zero]
      rw [hnone, zero_add, Fintype.sum_prod_type]
      have hmul_tr : (des.povm k₀ * (((Z⁻¹ : ℝ) : ℂ) • ρ0)).trace.re =
          Z⁻¹ * (des.povm k₀ * ρ0).trace.re := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hmul_tr]
      cases ℓ with
      | uA =>
        rw [Finset.sum_eq_single k₀]
        · have hsum_kv : ∑ kv : Fin des.K,
              Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i (some (k₀, kv))) *
                S.indicator (fun _ => (1 : ℝ)) (Function.update r i (some (k₀, kv))) =
              ∑ kv : Fin des.K, Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i (some (k₀, kv))) :=
            Finset.sum_congr rfl fun kv _ => by
              rw [Set.indicator_of_mem (by simp [S, LAppReserveAux.listSampleEq]), mul_one]
          rw [hsum_kv, recordLaw_sum_u]
          ring
        · intro ku _ hku
          refine Finset.sum_eq_zero fun kv _ => ?_
          rw [Set.indicator_of_notMem (by simp [S, LAppReserveAux.listSampleEq, hku]), mul_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      | uB =>
        rw [Finset.sum_eq_single k₀]
        · have hsum_kv : ∑ kv : Fin des.K,
              Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i (some (k₀, kv))) *
                S.indicator (fun _ => (1 : ℝ)) (Function.update r i (some (k₀, kv))) =
              ∑ kv : Fin des.K, Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i (some (k₀, kv))) :=
            Finset.sum_congr rfl fun kv _ => by
              rw [Set.indicator_of_mem (by simp [S, LAppReserveAux.listSampleEq]), mul_one]
          rw [hsum_kv, recordLaw_sum_u]
          ring
        · intro ku _ hku
          refine Finset.sum_eq_zero fun kv _ => ?_
          rw [Set.indicator_of_notMem (by simp [S, LAppReserveAux.listSampleEq, hku]), mul_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      | v =>
        rw [Finset.sum_comm, Finset.sum_eq_single k₀]
        · have hsum_ku : ∑ ku : Fin des.K,
              Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, k₀))) *
                S.indicator (fun _ => (1 : ℝ)) (Function.update r i (some (ku, k₀))) =
              ∑ ku : Fin des.K, Llaw.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, k₀))) :=
            Finset.sum_congr rfl fun ku _ => by
              rw [Set.indicator_of_mem (by simp [S, LAppReserveAux.listSampleEq]), mul_one]
          rw [hsum_ku, recordLaw_sum_v]
          ring
        · intro kv _ hkv
          refine Finset.sum_eq_zero fun ku _ => ?_
          rw [Set.indicator_of_notMem (by simp [S, LAppReserveAux.listSampleEq, hkv]), mul_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0

namespace LAppReserveAux

private def listShadow {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (i : Fin L) (k₀ : Fin des.K) : CMatrix (TC.Dat k) :=
  match ℓ with
  | .uA => shadow (des.g k₀)
  | .uB => shadow (des.g k₀)
  | .v  => if pat i then shadow (star (des.g k₀)) else shadow (des.g k₀)

private theorem condExp_design_sum {k L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (P : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (ℓ : SampleList) (hmar : HasDesignMarginal des P samp pat ℓ)
    (i : Fin L) (r : (j : Fin L) → Rec j) (hℓ : inList pat ℓ i = true)
    (fn : CMatrix (TC.Dat k) → ℝ) (hfn0 : fn 0 = 0) :
    ∃ ρ : CMatrix (TC.Dat k), ρ.PosSemidef ∧ ρ.trace.re ≤ 1 ∧
      P.condExp i (fun r' => fn (est des pat ℓ i (samp i (r' i)))) r =
        (2⁻¹ : ℝ) * ∑ k₀ : Fin des.K,
          ((Fintype.card (TC.Dat k) : ℝ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re) *
            fn (listShadow des pat ℓ i k₀) := by
  obtain ⟨ρ, hρ_psd, hρ_tr, hρ_prob⟩ := hmar i r hℓ
  refine ⟨ρ, hρ_psd, hρ_tr, ?_⟩
  let E : Fin des.K → Set ((j : Fin L) → Rec j) := fun k₀ =>
    {r' | listSampleEq des ℓ k₀ (samp i (r' i))}
  let gval : Fin des.K → CMatrix (TC.Dat k) := listShadow des pat ℓ i
  have hpt : ∀ r', fn (est des pat ℓ i (samp i (r' i))) =
      ∑ k₀ : Fin des.K, (E k₀).indicator (fun _ => fn (gval k₀)) r' := by
    intro r'
    cases hx : samp i (r' i) with
    | none =>
      rw [est_none, hfn0]
      symm
      refine Finset.sum_eq_zero fun k₀ _ => Set.indicator_of_notMem ?_ _
      cases ℓ <;> simp [E, listSampleEq, hx]
    | some p =>
      cases ℓ with
      | uA =>
        have hp : pat i = false := by cases h : pat i <;> simp [inList, h] at hℓ ⊢
        rw [Finset.sum_eq_single p.1]
        · rw [Set.indicator_of_mem (show r' ∈ E p.1 by simp [E, listSampleEq, hx])]
          simp [est, estU, hp, gval, listShadow]
        · intro k₀ _ hk₀
          exact Set.indicator_of_notMem (by simp [E, listSampleEq, hx, Ne.symm hk₀]) _
        · intro h0; exact absurd (Finset.mem_univ _) h0
      | uB =>
        have hp : pat i = true := by cases h : pat i <;> simp [inList, h] at hℓ ⊢
        rw [Finset.sum_eq_single p.1]
        · rw [Set.indicator_of_mem (show r' ∈ E p.1 by simp [E, listSampleEq, hx])]
          simp [est, estU, hp, gval, listShadow]
        · intro k₀ _ hk₀
          exact Set.indicator_of_notMem (by simp [E, listSampleEq, hx, Ne.symm hk₀]) _
        · intro h0; exact absurd (Finset.mem_univ _) h0
      | v =>
        rw [Finset.sum_eq_single p.2]
        · rw [Set.indicator_of_mem (show r' ∈ E p.2 by simp [E, listSampleEq, hx])]
          cases hp : pat i <;> simp [est, estV, hp, gval, listShadow]
        · intro k₀ _ hk₀
          exact Set.indicator_of_notMem (by simp [E, listSampleEq, hx, Ne.symm hk₀]) _
        · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [P.condExp_congr (fun r' _ => hpt r'), P.condExp_sum]
  calc ∑ k₀ : Fin des.K, P.condExp i ((E k₀).indicator (fun _ => fn (gval k₀))) r
      = ∑ k₀ : Fin des.K, fn (gval k₀) * P.condProb i (E k₀) r := by
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        have hind : (E k₀).indicator (fun _ => fn (gval k₀)) =
            fun r' => fn (gval k₀) * (E k₀).indicator (fun _ => (1 : ℝ)) r' := by
          funext r'
          by_cases hm : r' ∈ E k₀ <;> simp [hm]
        rw [hind, P.condExp_const_mul]
        rfl
    _ = ∑ k₀ : Fin des.K, fn (gval k₀) * (2⁻¹ * (des.povm k₀ * ρ).trace.re) :=
        Finset.sum_congr rfl fun k₀ _ => by
          rw [← hρ_prob k₀]
          congr 1
          unfold Records.condProb
          refine P.condExp_congr fun r' _ => ?_
          classical
          rw [Set.indicator_apply, Set.indicator_apply]
          exact if_congr (by cases ℓ <;> cases hs : samp i (r' i) <;> simp [E, listSampleEq, hs]) rfl rfl
    _ = 2⁻¹ * ∑ k₀ : Fin des.K,
          ((Fintype.card (TC.Dat k) : ℝ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re) *
            fn (gval k₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        have htr : (des.povm k₀ * ρ).trace.re =
            (Fintype.card (TC.Dat k) : ℝ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re := by
          rw [des.trace_povm_mul ρ k₀]
          simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [htr]
        ring

end LAppReserveAux

/-- Under `HasDesignMarginal`, the conditional expectation of `z† C_i X_i C_i z` is nonnegative
at every slot (on both `A` and `B` slots, including the conjugated estimates at `B` on `.v`). -/
theorem condExp_weightedEstQuad_nonneg {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (P : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (hmar : HasDesignMarginal des P samp pat ℓ)
    (z : EuclideanSpace ℂ (TC.Dat k)) (i : Fin L) (r : (j : Fin L) → Rec j) :
    0 ≤ P.condExp i
      (fun r' => weightedEstQuad des pat a ℓ z i (fun j => samp j (r' j))) r := by
  by_cases hℓ : inList pat ℓ i = true
  · let C₀ := Ci des pat a ℓ i (fun j => samp j (r j))
    let y : TC.Dat k → ℂ := C₀ *ᵥ WithLp.ofLp z
    let fn : CMatrix (TC.Dat k) → ℝ := fun M => (star y ⬝ᵥ (M *ᵥ y)).re
    have hcongr : P.condExp i
          (fun r' => weightedEstQuad des pat a ℓ z i (fun j => samp j (r' j))) r =
        P.condExp i (fun r' => fn (est des pat ℓ i (samp i (r' i)))) r := by
      refine P.condExp_congr fun r' hr' => ?_
      have hCeq : Ci des pat a ℓ i (fun j => samp j (r' j)) = C₀ :=
        Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg (samp j) (hr' j hj)
      rw [weightedEstQuad, hCeq,
        LAppReserveAux.reQuad_conj_mul_self (Ci_isHermitian des pat a ℓ i _)]
    rw [hcongr]
    obtain ⟨ρ, hρ_psd, -, hval⟩ := LAppReserveAux.condExp_design_sum des P samp pat ℓ hmar i r hℓ fn
      (by simp [fn])
    rw [hval]
    refine mul_nonneg (by norm_num) ?_
    cases ℓ with
    | uA =>
      dsimp only [fn, LAppReserveAux.listShadow]
      rw [des.shadow_mean_re ρ y]
      exact (Complex.nonneg_iff.mp (hρ_psd.dotProduct_mulVec_nonneg y)).1
    | uB =>
      dsimp only [fn, LAppReserveAux.listShadow]
      rw [des.shadow_mean_re ρ y]
      exact (Complex.nonneg_iff.mp (hρ_psd.dotProduct_mulVec_nonneg y)).1
    | v =>
      cases hp : pat i
      · simp only [LAppReserveAux.listShadow, hp, Bool.false_eq_true, ↓reduceIte, fn]
        rw [des.shadow_mean_re ρ y]
        exact (Complex.nonneg_iff.mp (hρ_psd.dotProduct_mulVec_nonneg y)).1
      · simp only [LAppReserveAux.listShadow, hp, ↓reduceIte, fn]
        simp_rw [LAppReserveAux.quad_shadow_star_eq _ y]
        rw [des.shadow_mean_re ρ (star y)]
        exact (Complex.nonneg_iff.mp (hρ_psd.dotProduct_mulVec_nonneg (star y))).1
  · have hzero : P.condExp i
          (fun r' => weightedEstQuad des pat a ℓ z i (fun j => samp j (r' j))) r =
        P.condExp i (fun _ => (0 : ℝ)) r :=
      P.condExp_congr fun r' _ => by
        rw [weightedEstQuad, LAppReserveAux.est_eq_zero_of_not_inList des pat ℓ i hℓ,
          Matrix.mul_zero, Matrix.zero_mul, reQuad_zero]
    rw [hzero]
    exact P.condExp_nonneg (fun _ => le_rfl) r

/-- Under `HasDesignMarginal`, the conditional second moment of `z† C_i X_i C_i z` for unit `z`
is at most `24` on list `ℓ` and `0` off list `ℓ` (using `Design.shadow_second` and
`norm_Ci_le_two`, without requiring `GoodList`). -/
theorem condExp_weightedEstQuad_sq_le {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (P : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (hmar : HasDesignMarginal des P samp pat ℓ)
    {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1) (i : Fin L) (r : (j : Fin L) → Rec j) :
    P.condExp i
        (fun r' => weightedEstQuad des pat a ℓ z i (fun j => samp j (r' j)) ^ 2) r ≤
      if inList pat ℓ i = true then 24 else 0 := by
  by_cases hℓ : inList pat ℓ i = true
  · rw [if_pos hℓ]
    let C₀ := Ci des pat a ℓ i (fun j => samp j (r j))
    let y : TC.Dat k → ℂ := C₀ *ᵥ WithLp.ofLp z
    let fn : CMatrix (TC.Dat k) → ℝ := fun M => (star y ⬝ᵥ (M *ᵥ y)).re ^ 2
    have hcongr : P.condExp i
          (fun r' => weightedEstQuad des pat a ℓ z i (fun j => samp j (r' j)) ^ 2) r =
        P.condExp i (fun r' => fn (est des pat ℓ i (samp i (r' i)))) r := by
      refine P.condExp_congr fun r' hr' => ?_
      have hCeq : Ci des pat a ℓ i (fun j => samp j (r' j)) = C₀ :=
        Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg (samp j) (hr' j hj)
      rw [weightedEstQuad, hCeq,
        LAppReserveAux.reQuad_conj_mul_self (Ci_isHermitian des pat a ℓ i _)]
    rw [hcongr]
    obtain ⟨ρ, hρ_psd, hρ_tr, hval⟩ := LAppReserveAux.condExp_design_sum des P samp pat ℓ hmar i r hℓ fn
      (by simp [fn])
    rw [hval]
    dsimp only [fn]
    have hy4 : (star y ⬝ᵥ y).re ^ 2 ≤ 16 := by
      have hy2 : (star y ⬝ᵥ y).re ≤ 4 := by
        calc (star y ⬝ᵥ y).re ≤ ‖C₀‖ ^ 2 * ‖z‖ ^ 2 := LAppReserveAux.norm_mulVec_le_opNorm C₀ z
          _ ≤ 2 ^ 2 * 1 ^ 2 := by
              rw [hz]
              gcongr
              exact norm_Ci_le_two des pat a ℓ i _
          _ = 4 := by norm_num
      have hy0 : 0 ≤ (star y ⬝ᵥ y).re :=
        (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg y)).1
      nlinarith
    have htr0 : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ_psd.trace_nonneg).1
    have hsum_le : ∑ k₀ : Fin des.K,
        ((Fintype.card (TC.Dat k) : ℝ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re) *
          (star y ⬝ᵥ (LAppReserveAux.listShadow des pat ℓ i k₀ *ᵥ y)).re ^ 2 ≤
        3 * (star y ⬝ᵥ y).re ^ 2 * ρ.trace.re := by
      cases ℓ with
      | uA => exact des.shadow_second hρ_psd y
      | uB => exact des.shadow_second hρ_psd y
      | v =>
        cases hp : pat i
        · simp only [LAppReserveAux.listShadow, hp, Bool.false_eq_true, ↓reduceIte]
          exact des.shadow_second hρ_psd y
        · simp only [LAppReserveAux.listShadow, hp, ↓reduceIte]
          simp_rw [LAppReserveAux.quad_shadow_star_eq _ y]
          have hst : (star (star y) ⬝ᵥ star y).re = (star y ⬝ᵥ y).re := by
            simp only [dotProduct, Pi.star_apply, star_star, Complex.re_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
          simpa only [hst] using des.shadow_second hρ_psd (star y)
    have hres := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ (2⁻¹ : ℝ))
    calc (2⁻¹ : ℝ) * ∑ k₀ : Fin des.K,
          ((Fintype.card (TC.Dat k) : ℝ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re) *
            (star y ⬝ᵥ (LAppReserveAux.listShadow des pat ℓ i k₀ *ᵥ y)).re ^ 2
        ≤ (2⁻¹ : ℝ) * (3 * (star y ⬝ᵥ y).re ^ 2 * ρ.trace.re) := hres
      _ ≤ (2⁻¹ : ℝ) * (3 * 16 * 1) := by nlinarith
      _ = 24 := by norm_num
  · rw [if_neg hℓ]
    have hzero : P.condExp i
          (fun r' => weightedEstQuad des pat a ℓ z i (fun j => samp j (r' j)) ^ 2) r =
        P.condExp i (fun _ => (0 : ℝ)) r :=
      P.condExp_congr fun r' _ => by
        rw [weightedEstQuad, LAppReserveAux.est_eq_zero_of_not_inList des pat ℓ i hℓ,
          Matrix.mul_zero, Matrix.zero_mul, reQuad_zero, zero_pow two_ne_zero]
    rw [hzero]
    exact P.condExp_le_const le_rfl (fun _ => le_rfl) r

/-- **The `u`-growing unsigned budget (plan: `unsigned_budget`, FL15, `[H26](4)`)**: for any record
process `P` with a fresh 3-design sample marginal on list `ℓ` (including the supply-conditioned
circuit at fixed `g`), any `0 < λ ≤ 1/4`, `2^k ≤ b`, `m = b · 4^k`, list length `≤ 2 m`, `u ≥ 1`,
and unit `z`,
`P(GoodList ∧ ∑_i E[z† C_i X_i C_i z | before i] > (2/λ + 1) u T₀) ≤ 2 exp(-u b / 102)`. -/
theorem unsigned_budget {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (P : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (ℓ : SampleList) (hmar : HasDesignMarginal des P samp pat ℓ)
    {lam b u : ℝ} {m : ℕ} (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4)
    (hb : (2 : ℝ) ^ k ≤ b) (hm : (m : ℝ) = b * (4 : ℝ) ^ k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * m)
    (hu : 1 ≤ u) {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1) :
    P.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ GoodList des pat (lam / (b * (2 : ℝ) ^ k)) ℓ ∧
          (2 / lam + 1) * u * (b * (2 : ℝ) ^ k) <
            ∑ i, P.condExp i
              (fun r' => weightedEstQuad des pat (lam / (b * (2 : ℝ) ^ k)) ℓ z i
                (fun j => samp j (r' j))) r} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * b / 102))) := by
  set n : ℝ := (2 : ℝ) ^ k
  have hn_pos : 0 < n := by positivity
  have hb_pos : 0 < b := lt_of_lt_of_le hn_pos hb
  set T₀ : ℝ := b * n
  have hT₀_pos : 0 < T₀ := by positivity
  set a : ℝ := lam / T₀
  let f : Fin L → ((j : Fin L) → Rec j) → ℝ :=
    fun i r => weightedEstQuad des pat a ℓ z i (fun j => samp j (r j))
  let V : Fin L → ((j : Fin L) → Rec j) → ℝ :=
    fun i _ => if inList pat ℓ i = true then 24 else 0
  have had : ∀ i, Records.DependsUpTo i (f i) := by
    intro i r1 r2 h
    dsimp [f, weightedEstQuad]
    have hC : Ci des pat a ℓ i (fun j => samp j (r1 j)) =
        Ci des pat a ℓ i (fun j => samp j (r2 j)) :=
      Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg (samp j) (h j (le_of_lt hj))
    rw [hC, h i le_rfl]
  have hbd : ∀ i r, |f i r| ≤ 4 * n := by
    intro i r
    dsimp [f, weightedEstQuad]
    let C₀ := Ci des pat a ℓ i (fun j => samp j (r j))
    let w : EuclideanSpace ℂ (TC.Dat k) := WithLp.toLp 2 (C₀ *ᵥ WithLp.ofLp z)
    rw [LAppReserveAux.reQuad_conj_mul_self (Ci_isHermitian des pat a ℓ i _)]
    calc |reQuad (est des pat ℓ i (samp i (r i))) w|
        ≤ n * ‖w‖ ^ 2 := LAppReserveAux.norm_est_quad_le des pat ℓ i _ w
      _ = n * (star (C₀ *ᵥ WithLp.ofLp z) ⬝ᵥ (C₀ *ᵥ WithLp.ofLp z)).re := by
          congr 1; rw [← reQuad_one w, reQuad_def, Matrix.one_mulVec]
      _ ≤ n * (‖C₀‖ ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (LAppReserveAux.norm_mulVec_le_opNorm C₀ z) hn_pos.le
      _ ≤ n * (2 ^ 2 * 1 ^ 2) := by
          rw [hz]; gcongr; exact norm_Ci_le_two des pat a ℓ i _
      _ = 4 * n := by ring
  have hV : ∀ i r, P.condExp i (fun r' => f i r' ^ 2) r ≤ V i r :=
    fun i r => condExp_weightedEstQuad_sq_le des P samp pat a ℓ hmar hz i r
  have hsumV : ∀ r, ∑ i, V i r ≤ 48 * (m : ℝ) := fun r => by
    dsimp [V]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) ≤ 2 * m := by
      exact_mod_cast hcard
    linarith
  have hfree := P.freedman_centered_final (f := f) (V := V) (M := 4 * n) (u * T₀) (48 * (m : ℝ))
    had hbd hV (by positivity)
  have hsub : {r | (fun j => samp j (r j)) ∈ GoodList des pat a ℓ ∧
        (2 / lam + 1) * u * T₀ < ∑ i, P.condExp i (f i) r} ⊆
      {r | u * T₀ ≤ |∑ i, (f i r - P.condExp i (f i) r)| ∧ ∑ i, V i r ≤ 48 * (m : ℝ)} := by
    rintro r ⟨hgood, hlt⟩
    refine ⟨?_, hsumV r⟩
    have htel := telescoping_sum_le des pat ℓ hlam0 hlam hb hm hcard hgood
    have hsum_le : ∑ i, f i r ≤ (2 / lam) * T₀ := by
      have hq := reQuad_nonneg (Matrix.le_iff.mp htel) z
      rw [reQuad_sub, ← LAppReserveAux.real_smul_eq_complex_smul, reQuad_smul, reQuad_one, hz,
        one_pow, mul_one] at hq
      have hfsum : ∑ i, f i r = reQuad (∑ i : Fin L,
          Ci des pat a ℓ i (fun j => samp j (r j)) * est des pat ℓ i (samp i (r i)) *
            Ci des pat a ℓ i (fun j => samp j (r j))) z := by
        simp only [f, weightedEstQuad, reQuad_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      linarith
    have h1 : (2 / lam) * T₀ ≤ (2 / lam) * u * T₀ := by
      have : 0 ≤ (2 / lam) * T₀ := by positivity
      nlinarith
    rw [Finset.sum_sub_distrib, abs_sub_comm]
    exact (by linarith : u * T₀ ≤ ∑ i, P.condExp i (f i) r - ∑ i, f i r).trans (le_abs_self _)
  refine (MeasureTheory.measure_mono hsub).trans (hfree.trans (ENNReal.ofReal_le_ofReal ?_))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hm_eq : (m : ℝ) = n * T₀ := by
    dsimp [n, T₀]
    rw [hm, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    ring
  rw [hm_eq, neg_div]
  refine neg_le_neg ?_
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 102) (by positivity)]
  have hT_eq : T₀ = b * n := rfl
  rw [hT_eq]
  nlinarith [sq_nonneg n, sq_nonneg b, mul_nonneg (show 0 ≤ u - 1 by linarith) (mul_nonneg hb_pos.le hn_pos.le)]

/-- Corollary of `unsigned_budget` for any adapted hits `X_tot` whose conditional hit probabilities
are dominated by `C_hit` times the conditional sample expectations `E[z† C_i X_i C_i z | past]`. -/
theorem unsigned_budget_of_le {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (P : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (ℓ : SampleList) (hmar : HasDesignMarginal des P samp pat ℓ)
    {lam b u C_hit : ℝ} {m : ℕ} (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4)
    (hb : (2 : ℝ) ^ k ≤ b) (hm : (m : ℝ) = b * (4 : ℝ) ^ k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * m)
    (hu : 1 ≤ u) (hC : 0 ≤ C_hit) {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1)
    {X_tot : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hX : ∀ i r, P.condExp i (X_tot i) r ≤
      C_hit * P.condExp i
        (fun r' => weightedEstQuad des pat (lam / (b * (2 : ℝ) ^ k)) ℓ z i
          (fun j => samp j (r' j))) r) :
    P.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ GoodList des pat (lam / (b * (2 : ℝ) ^ k)) ℓ ∧
          C_hit * (2 / lam + 1) * u * (b * (2 : ℝ) ^ k) <
            ∑ i, P.condExp i (X_tot i) r} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * b / 102))) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · have hempty : {r | (fun j => samp j (r j)) ∈ GoodList des pat (lam / (b * (2 : ℝ) ^ k)) ℓ ∧
        0 * (2 / lam + 1) * u * (b * (2 : ℝ) ^ k) < ∑ i, P.condExp i (X_tot i) r} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
      have hsum : ∑ i, P.condExp i (X_tot i) r ≤ 0 :=
        (Finset.sum_le_sum fun i _ => hX i r).trans (by simp)
      have hlt := hr.2
      simp only [zero_mul] at hlt
      linarith
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  · refine (MeasureTheory.measure_mono ?_).trans
      (unsigned_budget des P samp pat ℓ hmar hlam0 hlam hb hm hcard hu hz)
    rintro r ⟨hgood, hlt⟩
    refine ⟨hgood, ?_⟩
    have hsum : ∑ i, P.condExp i (X_tot i) r ≤
        C_hit * ∑ i, P.condExp i
          (fun r' => weightedEstQuad des pat (lam / (b * (2 : ℝ) ^ k)) ℓ z i
            (fun j => samp j (r' j))) r := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hX i r
    have hmul : C_hit * ((2 / lam + 1) * u * (b * (2 : ℝ) ^ k)) <
        C_hit * ∑ i, P.condExp i
          (fun r' => weightedEstQuad des pat (lam / (b * (2 : ℝ) ^ k)) ℓ z i
            (fun j => samp j (r' j))) r := by
      calc C_hit * ((2 / lam + 1) * u * (b * (2 : ℝ) ^ k))
          = C_hit * (2 / lam + 1) * u * (b * (2 : ℝ) ^ k) := by ring
        _ < ∑ i, P.condExp i (X_tot i) r := hlt
        _ ≤ _ := hsum
    exact lt_of_mul_lt_mul_left hmul hCpos.le

end UnsignedBudget

/-! ### Two-list Gaussian resolution `res_gaussNu2` and directional gamma tails -/

section TwoListGauss

variable {c : Type} [Fintype c] [DecidableEq c] {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The two-list Gaussian analysis map `1_Z ⊗ ⟨q_{k₁}(g₁)| ⊗ ⟨q_{k₂}(g₂)|` for independent
Gaussian resolutions of the `+` and `-` surviving lists (`app:signed`, `app:reserve`). -/
def res_gaussBra2 (k₁ k₂ : ℕ) (g₁ g₂ : c × c → ℂ) :
    Matrix Z (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) ℂ :=
  Matrix.of fun z j =>
    if z = j.1 then conj (gaussQ k₁ g₁ j.2.1) * conj (gaussQ k₂ g₂ j.2.2) else 0

/-- The two-list Gaussian measure
`ν^{(2)}_ξ(dg₁, dg₂) = ‖(1 ⊗ ⟨q_{k₁}(g₁)| ⊗ ⟨q_{k₂}(g₂)|) ξ‖² dμ(g₁) dμ(g₂)` on pairs of
Gaussian matrices `(g₁, g₂)` (generating `D_+ = gaussD g₁` and `D_- = gaussD g₂`). -/
def res_gaussNu2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Measure ((c × c → ℂ) × (c × c → ℂ)) :=
  ((cgaussPi (c × c)).prod (cgaussPi (c × c))).withDensity fun p =>
    ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z‖ ^ 2)

/-- The component `(1_Z ⊗ P_{K₁}^{(w)} ⊗ P_{K₂}^{(w)}) ξ` of `ξ` with directional counts
`(K₁, K₂)` in direction `w` on the two lists. -/
def res_sectorVec2 (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂)) *ᵥ ξ

/-- The joint weight `‖(1_Z ⊗ P_{K₁}^{(w)} ⊗ P_{K₂}^{(w)}) ξ‖²` of directional counts `(K₁, K₂)`
in direction `w`. -/
def res_countWeight2 (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) : ℝ :=
  ∑ i, ‖res_sectorVec2 k₁ k₂ w K₁ K₂ ξ i‖ ^ 2

end TwoListGauss

namespace LAppReserveAux

section TwoListHelpers

variable {c : Type} [Fintype c] [DecidableEq c] {Z : Type*} [Fintype Z] [DecidableEq Z]

private def slice2 (k₁ k₂ : ℕ) (g₂ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Z × TensorPowerProfile (c × c) k₁ → ℂ :=
  fun p => ∑ q₂, conj (gaussQ k₂ g₂ q₂) * ξ (p.1, p.2, q₂)

private def slice1 (k₁ k₂ : ℕ) (g₁ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Z × TensorPowerProfile (c × c) k₂ → ℂ :=
  fun p => ∑ q₁, conj (gaussQ k₁ g₁ q₁) * ξ (p.1, q₁, p.2)

private theorem continuous_normSq_gaussBra {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (k : ℕ) (η : Z' × TensorPowerProfile (c × c) k → ℂ) :
    Continuous fun g : c × c → ℂ => ∑ z, ‖(gaussBra k g *ᵥ η) z‖ ^ 2 := by
  refine continuous_finsetSum _ fun z _ => ?_
  simp_rw [gaussBra_mulVec_apply]
  exact (continuous_finsetSum _ fun q _ =>
    (Complex.continuous_conj.comp (continuous_gaussQ k q)).mul continuous_const).norm.pow 2

private theorem res_gaussBra2_eq_slice2 (k₁ k₂ : ℕ) (g₁ g₂ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ = gaussBra k₁ g₁ *ᵥ slice2 k₁ k₂ g₂ ξ := by
  funext z
  have hL : (res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) z =
      ∑ q₁, ∑ q₂, conj (gaussQ k₁ g₁ q₁) * conj (gaussQ k₂ g₂ q₂) * ξ (z, q₁, q₂) := by
    simp only [Matrix.mulVec, dotProduct, res_gaussBra2, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hR : (gaussBra k₁ g₁ *ᵥ slice2 k₁ k₂ g₂ ξ) z =
      ∑ q₁, ∑ q₂, conj (gaussQ k₁ g₁ q₁) * conj (gaussQ k₂ g₂ q₂) * ξ (z, q₁, q₂) := by
    simp only [Matrix.mulVec, dotProduct, gaussBra, Matrix.of_apply, slice2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun q₁ _ => ?_
      simp only [↓reduceIte, Finset.mul_sum, mul_assoc]
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hL, hR]

private theorem res_gaussBra2_eq_slice1 (k₁ k₂ : ℕ) (g₁ g₂ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ = gaussBra k₂ g₂ *ᵥ slice1 k₁ k₂ g₁ ξ := by
  funext z
  have hL : (res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) z =
      ∑ q₂, ∑ q₁, conj (gaussQ k₁ g₁ q₁) * conj (gaussQ k₂ g₂ q₂) * ξ (z, q₁, q₂) := by
    simp only [Matrix.mulVec, dotProduct, res_gaussBra2, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]; exact Finset.sum_comm
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hR : (gaussBra k₂ g₂ *ᵥ slice1 k₁ k₂ g₁ ξ) z =
      ∑ q₂, ∑ q₁, conj (gaussQ k₁ g₁ q₁) * conj (gaussQ k₂ g₂ q₂) * ξ (z, q₁, q₂) := by
    simp only [Matrix.mulVec, dotProduct, gaussBra, Matrix.of_apply, slice1, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun q₂ _ => ?_
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => by ring
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hL, hR]

private theorem continuous_normSq_res_gaussBra2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Continuous fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z‖ ^ 2 := by
  refine continuous_finsetSum _ fun z _ => ?_
  have heq : ∀ p : (c × c → ℂ) × (c × c → ℂ), (res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z =
      ∑ q₁, ∑ q₂, conj (gaussQ k₁ p.1 q₁) * conj (gaussQ k₂ p.2 q₂) * ξ (z, q₁, q₂) := by
    rintro ⟨g₁, g₂⟩
    simp only [Matrix.mulVec, dotProduct, res_gaussBra2, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [heq]
  exact (continuous_finsetSum _ fun q₁ _ => continuous_finsetSum _ fun q₂ _ =>
    ((Complex.continuous_conj.comp ((continuous_gaussQ k₁ q₁).comp continuous_fst)).mul
      (Complex.continuous_conj.comp ((continuous_gaussQ k₂ q₂).comp continuous_snd))).mul
      continuous_const).norm.pow 2

private theorem normSq_slice2_eq_gaussBra (k₁ k₂ : ℕ) (g₂ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∑ p : Z × TensorPowerProfile (c × c) k₁, ‖slice2 k₁ k₂ g₂ ξ p‖ ^ 2 =
      ∑ p : Z × TensorPowerProfile (c × c) k₁,
        ‖(gaussBra k₂ g₂ *ᵥ (fun q : (Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂ =>
          ξ (q.1.1, q.1.2, q.2))) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun ⟨z, q₁⟩ _ => ?_
  rw [gaussBra_mulVec_apply]
  rfl

private theorem normSq_slice1_eq_gaussBra (k₁ k₂ : ℕ) (g₁ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∑ p : Z × TensorPowerProfile (c × c) k₂, ‖slice1 k₁ k₂ g₁ ξ p‖ ^ 2 =
      ∑ p : Z × TensorPowerProfile (c × c) k₂,
        ‖(gaussBra k₁ g₁ *ᵥ (fun q : (Z × TensorPowerProfile (c × c) k₂) × TensorPowerProfile (c × c) k₁ =>
          ξ (q.1.1, q.2, q.1.2))) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun ⟨z, q₂⟩ _ => ?_
  rw [gaussBra_mulVec_apply]
  rfl

private theorem integral_normSq_slice2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∫ g₂, ∑ p, ‖slice2 k₁ k₂ g₂ ξ p‖ ^ 2 ∂cgaussPi (c × c) = ∑ i, ‖ξ i‖ ^ 2 := by
  simp_rw [normSq_slice2_eq_gaussBra]
  rw [integral_normSq_gaussBra]
  exact (Equiv.prodAssoc Z (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₂)).sum_comp
    fun i => ‖ξ i‖ ^ 2

private theorem integrable_normSq_slice2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Integrable (fun g₂ => ∑ p, ‖slice2 k₁ k₂ g₂ ξ p‖ ^ 2) (cgaussPi (c × c)) := by
  simp_rw [normSq_slice2_eq_gaussBra]
  exact integrable_normSq_gaussBra k₂ _

private theorem integral_normSq_slice1 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∫ g₁, ∑ p, ‖slice1 k₁ k₂ g₁ ξ p‖ ^ 2 ∂cgaussPi (c × c) = ∑ i, ‖ξ i‖ ^ 2 := by
  simp_rw [normSq_slice1_eq_gaussBra]
  rw [integral_normSq_gaussBra]
  let e : (Z × TensorPowerProfile (c × c) k₂) × TensorPowerProfile (c × c) k₁ ≃
      Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ :=
    (Equiv.prodAssoc Z _ _).trans (Equiv.prodCongr (Equiv.refl Z) (Equiv.prodComm _ _))
  exact e.sum_comp fun i => ‖ξ i‖ ^ 2

private theorem integrable_normSq_slice1 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Integrable (fun g₁ => ∑ p, ‖slice1 k₁ k₂ g₁ ξ p‖ ^ 2) (cgaussPi (c × c)) := by
  simp_rw [normSq_slice1_eq_gaussBra]
  exact integrable_normSq_gaussBra k₁ _

private theorem lintegral_normSq_res_gaussBra2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∫⁻ p, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z‖ ^ 2)
      ∂((cgaussPi (c × c)).prod (cgaussPi (c × c))) =
      ENNReal.ofReal (∑ i, ‖ξ i‖ ^ 2) := by
  have hm := (continuous_normSq_res_gaussBra2 k₁ k₂ ξ).measurable.ennreal_ofReal
  rw [lintegral_prod_symm _ hm.aemeasurable]
  have hinner : ∀ g₂, ∫⁻ g₁, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) z‖ ^ 2)
      ∂cgaussPi (c × c) = ENNReal.ofReal (∑ p, ‖slice2 k₁ k₂ g₂ ξ p‖ ^ 2) := fun g₂ => by
    simp_rw [res_gaussBra2_eq_slice2]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normSq_gaussBra k₁ _)
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      integral_normSq_gaussBra]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normSq_slice2 k₁ k₂ ξ)
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    integral_normSq_slice2]

private def sectorVec2_fst (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ (1 : Matrix _ _ ℂ))) *ᵥ ξ

private def sectorVec2_snd (k₁ k₂ : ℕ) (w : c → ℂ) (K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix _ _ ℂ) ⊗ₖ countProj k₂ w K₂)) *ᵥ ξ

private theorem sectorVec2_snd_fst (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    sectorVec2_snd k₁ k₂ w K₂ (sectorVec2_fst k₁ k₂ w K₁ ξ) =
      res_sectorVec2 k₁ k₂ w K₁ K₂ ξ := by
  dsimp [sectorVec2_snd, sectorVec2_fst, res_sectorVec2]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

private theorem slice2_sectorVec2_fst (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ : ℕ) (g₂ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    slice2 k₁ k₂ g₂ (sectorVec2_fst k₁ k₂ w K₁ ξ) = sectorVec k₁ w K₁ (slice2 k₁ k₂ g₂ ξ) := by
  funext ⟨z, q₁⟩
  simp only [slice2, sectorVec2_fst, sectorVec, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ q₂, conj (gaussQ k₂ g₂ q₂) *
      ∑ z', ∑ q₁', ∑ q₂', (1 : Matrix Z Z ℂ) z z' *
        (countProj k₁ w K₁ q₁ q₁' * (1 : Matrix _ _ ℂ) q₂ q₂') * ξ (z', q₁', q₂') =
      ∑ q₁', countProj k₁ w K₁ q₁ q₁' * (conj (gaussQ k₂ g₂ q₂) * ξ (z, q₁', q₂)) from fun q₂ => by
    rw [Finset.sum_eq_single z]
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁' _ => ?_
      rw [Finset.sum_eq_single q₂]
      · simp only [Matrix.one_apply_eq, one_mul, mul_one]; ring
      · intro q₂' _ hq₂'; simp [Matrix.one_apply_ne hq₂'.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.one_apply_ne hz'.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0]
  rw [Finset.sum_comm, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun q₁' _ => ?_
    simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
  · intro z' _ hz'; simp [Matrix.one_apply_ne hz'.symm]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private theorem slice1_sectorVec2_snd (k₁ k₂ : ℕ) (w : c → ℂ) (K₂ : ℕ) (g₁ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    slice1 k₁ k₂ g₁ (sectorVec2_snd k₁ k₂ w K₂ ξ) = sectorVec k₂ w K₂ (slice1 k₁ k₂ g₁ ξ) := by
  funext ⟨z, q₂⟩
  simp only [slice1, sectorVec2_snd, sectorVec, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ q₁, conj (gaussQ k₁ g₁ q₁) *
      ∑ z', ∑ q₁', ∑ q₂', (1 : Matrix Z Z ℂ) z z' *
        ((1 : Matrix _ _ ℂ) q₁ q₁' * countProj k₂ w K₂ q₂ q₂') * ξ (z', q₁', q₂') =
      ∑ q₂', countProj k₂ w K₂ q₂ q₂' * (conj (gaussQ k₁ g₁ q₁) * ξ (z, q₁, q₂')) from fun q₁ => by
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single q₁]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        simp only [Matrix.one_apply_eq, one_mul]; ring
      · intro q₁' _ hq₁'; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.one_apply_ne hq₁'.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.one_apply_ne hz'.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0]
  rw [Finset.sum_comm, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun q₂' _ => ?_
    simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
  · intro z' _ hz'; simp [Matrix.one_apply_ne hz'.symm]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private theorem slice2_res_sectorVec2 (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (K₁ K₂ : ℕ) (g₂ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    slice2 k₁ k₂ g₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ) =
      sectorVec k₁ w K₁ (slice2 k₁ k₂ g₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) := by
  have heq : sectorVec2_fst k₁ k₂ w K₁ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ) =
      res_sectorVec2 k₁ k₂ w K₁ K₂ ξ := by
    dsimp [sectorVec2_fst, res_sectorVec2]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, countProj_mul_countProj k₁ hw K₁ K₁, if_pos rfl]
  rw [← slice2_sectorVec2_fst, heq]

private theorem slice1_res_sectorVec2 (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (K₁ K₂ : ℕ) (g₁ : c × c → ℂ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    slice1 k₁ k₂ g₁ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ) =
      sectorVec k₂ w K₂ (slice1 k₁ k₂ g₁ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) := by
  have heq : sectorVec2_snd k₁ k₂ w K₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ) =
      res_sectorVec2 k₁ k₂ w K₁ K₂ ξ := by
    dsimp [sectorVec2_snd, res_sectorVec2]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, countProj_mul_countProj k₂ hw K₂ K₂, if_pos rfl]
  rw [← slice1_sectorVec2_snd, heq]

private theorem integrable_exp_fst_gaussNu2 (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    {s : ℝ} (hs : s < 1) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Integrable (fun p => Real.exp (s * gaussDirVar w p.1))
      (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) := by
  let ξ' := res_sectorVec2 k₁ k₂ w K₁ K₂ ξ
  have hmeas_d : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2) :=
    (continuous_normSq_res_gaussBra2 k₁ k₂ ξ').measurable.ennreal_ofReal
  have hmeas_e : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      Real.exp (s * gaussDirVar w p.1) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_gaussDirVar w).measurable.comp measurable_fst))
  rw [res_gaussNu2, integrable_withDensity_iff_integrable_smul' hmeas_d
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ⟨(hmeas_d.ennreal_toReal.mul hmeas_e).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ p : (c × c → ℂ) × (c × c → ℂ),
      ‖(ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2)).toReal •
          Real.exp (s * gaussDirVar w p.1)‖ₑ =
        ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2) *
          ENNReal.ofReal (Real.exp (s * gaussDirVar w p.1)) := fun p => by
    have hnn : 0 ≤ ∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, Real.enorm_eq_ofReal (mul_nonneg hnn (Real.exp_pos _).le),
      ENNReal.ofReal_mul hnn]
  simp_rw [heq]
  rw [lintegral_prod_symm _ (hmeas_d.mul hmeas_e.ennreal_ofReal).aemeasurable]
  have hinner : ∀ g₂, ∫⁻ g₁, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
        ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) ∂cgaussPi (c × c) =
      ENNReal.ofReal ((∑ p, ‖slice2 k₁ k₂ g₂ ξ' p‖ ^ 2) *
        (1 - s) ^ (-((Fintype.card c : ℝ) + K₁))) := fun g₂ => by
    let η := slice2 k₁ k₂ g₂ ξ'
    have hη : η = sectorVec k₁ w K₁ η := slice2_res_sectorVec2 k₁ k₂ hw K₁ K₂ g₂ ξ
    have hint := integrable_exp_gaussDirVar k₁ hw hs η
    have hmgf := mgf_gaussDirVar_sector k₁ hw hs K₁ η
    have hcw : countWeight k₁ w K₁ η = ∑ p, ‖η p‖ ^ 2 := by
      unfold countWeight; rw [← hη]
    have hdens : Measurable fun g₁ => ENNReal.ofReal (∑ z, ‖(gaussBra k₁ g₁ *ᵥ η) z‖ ^ 2) :=
      (continuous_normSq_gaussBra k₁ η).measurable.ennreal_ofReal
    have hme : Measurable fun g₁ : c × c → ℂ => ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_gaussDirVar w).measurable)).ennreal_ofReal
    calc ∫⁻ g₁, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
            ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) ∂cgaussPi (c × c)
        = ∫⁻ g₁, ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) ∂gaussNu k₁ η := by
          rw [gaussNu, lintegral_withDensity_eq_lintegral_mul _ hdens hme]
          refine lintegral_congr fun g₁ => ?_
          simp only [res_gaussBra2_eq_slice2, η, Pi.mul_apply]
      _ = ENNReal.ofReal (ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₁ η) s) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal ((∑ p, ‖η p‖ ^ 2) * (1 - s) ^ (-((Fintype.card c : ℝ) + K₁))) := by
          rw [show ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₁ η) s =
            countWeight k₁ w K₁ η * (1 - s) ^ (-((Fintype.card c : ℝ) + K₁)) by
            rw [← hη] at hmgf; exact hmgf, hcw]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_normSq_slice2 k₁ k₂ ξ').mul_const _)
    (ae_of_all _ fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.rpow_nonneg (by linarith) _))]
  exact ENNReal.ofReal_lt_top

private theorem integrable_exp_snd_gaussNu2 (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    {s : ℝ} (hs : s < 1) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Integrable (fun p => Real.exp (s * gaussDirVar w p.2))
      (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) := by
  let ξ' := res_sectorVec2 k₁ k₂ w K₁ K₂ ξ
  have hmeas_d : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2) :=
    (continuous_normSq_res_gaussBra2 k₁ k₂ ξ').measurable.ennreal_ofReal
  have hmeas_e : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      Real.exp (s * gaussDirVar w p.2) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_gaussDirVar w).measurable.comp measurable_snd))
  rw [res_gaussNu2, integrable_withDensity_iff_integrable_smul' hmeas_d
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ⟨(hmeas_d.ennreal_toReal.mul hmeas_e).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ p : (c × c → ℂ) × (c × c → ℂ),
      ‖(ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2)).toReal •
          Real.exp (s * gaussDirVar w p.2)‖ₑ =
        ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2) *
          ENNReal.ofReal (Real.exp (s * gaussDirVar w p.2)) := fun p => by
    have hnn : 0 ≤ ∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, Real.enorm_eq_ofReal (mul_nonneg hnn (Real.exp_pos _).le),
      ENNReal.ofReal_mul hnn]
  simp_rw [heq]
  rw [lintegral_prod _ (hmeas_d.mul hmeas_e.ennreal_ofReal).aemeasurable]
  have hinner : ∀ g₁, ∫⁻ g₂, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
        ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) ∂cgaussPi (c × c) =
      ENNReal.ofReal ((∑ p, ‖slice1 k₁ k₂ g₁ ξ' p‖ ^ 2) *
        (1 - s) ^ (-((Fintype.card c : ℝ) + K₂))) := fun g₁ => by
    let η := slice1 k₁ k₂ g₁ ξ'
    have hη : η = sectorVec k₂ w K₂ η := slice1_res_sectorVec2 k₁ k₂ hw K₁ K₂ g₁ ξ
    have hint := integrable_exp_gaussDirVar k₂ hw hs η
    have hmgf := mgf_gaussDirVar_sector k₂ hw hs K₂ η
    have hcw : countWeight k₂ w K₂ η = ∑ p, ‖η p‖ ^ 2 := by
      unfold countWeight; rw [← hη]
    have hdens : Measurable fun g₂ => ENNReal.ofReal (∑ z, ‖(gaussBra k₂ g₂ *ᵥ η) z‖ ^ 2) :=
      (continuous_normSq_gaussBra k₂ η).measurable.ennreal_ofReal
    have hme : Measurable fun g₂ : c × c → ℂ => ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_gaussDirVar w).measurable)).ennreal_ofReal
    calc ∫⁻ g₂, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
            ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) ∂cgaussPi (c × c)
        = ∫⁻ g₂, ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) ∂gaussNu k₂ η := by
          rw [gaussNu, lintegral_withDensity_eq_lintegral_mul _ hdens hme]
          refine lintegral_congr fun g₂ => ?_
          simp only [res_gaussBra2_eq_slice1, η, Pi.mul_apply]
      _ = ENNReal.ofReal (ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₂ η) s) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal ((∑ p, ‖η p‖ ^ 2) * (1 - s) ^ (-((Fintype.card c : ℝ) + K₂))) := by
          rw [show ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₂ η) s =
            countWeight k₂ w K₂ η * (1 - s) ^ (-((Fintype.card c : ℝ) + K₂)) by
            rw [← hη] at hmgf; exact hmgf, hcw]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_normSq_slice1 k₁ k₂ ξ').mul_const _)
    (ae_of_all _ fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.rpow_nonneg (by linarith) _))]
  exact ENNReal.ofReal_lt_top

private theorem sum_res_countWeight2 (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∑ K₁ ∈ Finset.range (k₁ + 1), ∑ K₂ ∈ Finset.range (k₂ + 1),
      res_countWeight2 k₁ k₂ w K₁ K₂ ξ = ∑ i, ‖ξ i‖ ^ 2 := by
  have hinner : ∀ K₁, ∑ K₂ ∈ Finset.range (k₂ + 1), res_countWeight2 k₁ k₂ w K₁ K₂ ξ =
      ∑ i, ‖sectorVec2_fst k₁ k₂ w K₁ ξ i‖ ^ 2 := fun K₁ => by
    let e : (Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂ ≃
        Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ :=
      Equiv.prodAssoc Z (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₂)
    let η := fun q => sectorVec2_fst k₁ k₂ w K₁ ξ (e q)
    have heq : ∀ K₂, res_countWeight2 k₁ k₂ w K₁ K₂ ξ = countWeight k₂ w K₂ η := fun K₂ => by
      dsimp [res_countWeight2, countWeight]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun ⟨⟨z, q₁⟩, q₂⟩ _ => ?_
      congr 2
      rw [← sectorVec2_snd_fst]
      have hL : sectorVec2_snd k₁ k₂ w K₂ (sectorVec2_fst k₁ k₂ w K₁ ξ) (z, q₁, q₂) =
          ∑ q₂', countProj k₂ w K₂ q₂ q₂' * sectorVec2_fst k₁ k₂ w K₁ ξ (z, q₁, q₂') := by
        simp only [sectorVec2_snd, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single q₁]
          · congr 1; funext q₂'; simp only [Matrix.one_apply_eq, one_mul]
          · intro q₁' _ hq₁'; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.one_apply_ne hq₁'.symm]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Matrix.one_apply_ne hz'.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hR : sectorVec k₂ w K₂ η ((z, q₁), q₂) =
          ∑ q₂', countProj k₂ w K₂ q₂ q₂' * sectorVec2_fst k₁ k₂ w K₁ ξ (z, q₁, q₂') := by
        simp only [sectorVec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, η, e, Equiv.prodAssoc_apply]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single q₁]
          · congr 1; funext q₂'; simp only [Matrix.one_apply_eq, one_mul]
          · intro q₁' _ hq₁'; exact Finset.sum_eq_zero fun _ _ => by
              simp [Matrix.one_apply, Prod.mk.injEq, hq₁'.symm]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Matrix.one_apply, Prod.mk.injEq, hz'.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      dsimp only [e, Equiv.prodAssoc_apply]
      rw [hL, hR]
    simp_rw [heq]
    rw [sum_countWeight k₂ hw η]
    exact e.sum_comp fun i => ‖sectorVec2_fst k₁ k₂ w K₁ ξ i‖ ^ 2
  simp_rw [hinner]
  let e : (Z × TensorPowerProfile (c × c) k₂) × TensorPowerProfile (c × c) k₁ ≃
      Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ :=
    (Equiv.prodAssoc Z _ _).trans (Equiv.prodCongr (Equiv.refl Z) (Equiv.prodComm _ _))
  let η := fun q => ξ (e q)
  have houter : ∀ K₁, ∑ i, ‖sectorVec2_fst k₁ k₂ w K₁ ξ i‖ ^ 2 = countWeight k₁ w K₁ η := fun K₁ => by
    dsimp [countWeight]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨⟨z, q₂⟩, q₁⟩ _ => ?_
    congr 2
    have hL : sectorVec2_fst k₁ k₂ w K₁ ξ (z, q₁, q₂) =
        ∑ q₁', countProj k₁ w K₁ q₁ q₁' * ξ (z, q₁', q₂) := by
      simp only [sectorVec2_fst, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_comm, Finset.sum_eq_single q₂]
        · congr 1; funext q₁'; simp only [Matrix.one_apply_eq, one_mul, mul_one]
        · intro q₂' _ hq₂'; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.one_apply_ne hq₂'.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.one_apply_ne hz'.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : sectorVec k₁ w K₁ η ((z, q₂), q₁) =
        ∑ q₁', countProj k₁ w K₁ q₁ q₁' * ξ (z, q₁', q₂) := by
      simp only [sectorVec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, η, e, Equiv.trans_apply, Equiv.prodAssoc_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single q₂]
        · congr 1; funext q₁'; simp only [Matrix.one_apply_eq, one_mul]
        · intro q₂' _ hq₂'; exact Finset.sum_eq_zero fun _ _ => by
            simp [Matrix.one_apply, Prod.mk.injEq, hq₂'.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.one_apply, Prod.mk.injEq, hz'.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    dsimp only [e, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hL, hR]
  simp_rw [houter]
  rw [sum_countWeight k₁ hw η]
  exact e.sum_comp fun i => ‖ξ i‖ ^ 2

private theorem res_gaussNu2_real_eq_sum_sectors (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ)
    {rel : ℝ → ℝ → Prop} (hrel : MeasurableSet {p : ℝ × ℝ | rel p.1 p.2}) :
    (res_gaussNu2 k₁ k₂ ξ).real {p | rel (gaussDirVar w p.1) (gaussDirVar w p.2)} =
      ∑ K₁ ∈ Finset.range (k₁ + 1), ∑ K₂ ∈ Finset.range (k₂ + 1),
        (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)).real
          {p | rel (gaussDirVar w p.1) (gaussDirVar w p.2)} := by
  let S : Set ((c × c → ℂ) × (c × c → ℂ)) := {p | rel (gaussDirVar w p.1) (gaussDirVar w p.2)}
  have hS : MeasurableSet S :=
    ((continuous_gaussDirVar w).measurable.comp measurable_fst |>.prodMk
      ((continuous_gaussDirVar w).measurable.comp measurable_snd)) hrel
  have hsplit1 : ∀ η : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ,
      (res_gaussNu2 k₁ k₂ η) S =
        ∑ K₁ ∈ Finset.range (k₁ + 1), (res_gaussNu2 k₁ k₂ (sectorVec2_fst k₁ k₂ w K₁ η)) S := by
    intro η
    have hmeq : ∀ ζ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ,
        (res_gaussNu2 k₁ k₂ ζ) S =
          ∫⁻ g₂, (gaussNu k₁ (slice2 k₁ k₂ g₂ ζ)) {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)}
            ∂cgaussPi (c × c) := fun ζ => by
      rw [res_gaussNu2, withDensity_apply _ hS, ← lintegral_indicator hS,
        lintegral_prod_symm _ (((continuous_normSq_res_gaussBra2 k₁ k₂ ζ).measurable.ennreal_ofReal).indicator hS).aemeasurable]
      refine lintegral_congr fun g₂ => ?_
      have hSg : MeasurableSet {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} :=
        ((continuous_gaussDirVar w).measurable.prodMk measurable_const) hrel
      rw [gaussNu, withDensity_apply _ hSg, ← lintegral_indicator hSg]
      refine lintegral_congr fun g₁ => ?_
      by_cases hm : rel (gaussDirVar w g₁) (gaussDirVar w g₂)
      · rw [Set.indicator_of_mem (show (g₁, g₂) ∈ S from hm),
          Set.indicator_of_mem (show g₁ ∈ {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm)]
        simp only [res_gaussBra2_eq_slice2]
      · rw [Set.indicator_of_notMem (show (g₁, g₂) ∉ S from hm),
          Set.indicator_of_notMem (show g₁ ∉ {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm)]
    rw [hmeq η]
    have hpt : ∀ g₂,
        (gaussNu k₁ (slice2 k₁ k₂ g₂ η)) {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} =
          ∑ K₁ ∈ Finset.range (k₁ + 1),
            (gaussNu k₁ (slice2 k₁ k₂ g₂ (sectorVec2_fst k₁ k₂ w K₁ η)))
              {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} := fun g₂ => by
      let B : Set ℝ := {x | rel x (gaussDirVar w g₂)}
      have hB : MeasurableSet B := (measurable_id.prodMk measurable_const) hrel
      have hmap := congrArg (fun ν => ν B) (map_gaussDirVar_gaussNu k₁ hw (slice2 k₁ k₂ g₂ η))
      dsimp only at hmap
      rw [Measure.map_apply (continuous_gaussDirVar w).measurable hB,
        Measure.coe_finsetSum, Finset.sum_apply] at hmap
      refine hmap.trans (Finset.sum_congr rfl fun K₁ _ => ?_)
      rw [Measure.map_apply (continuous_gaussDirVar w).measurable hB, slice2_sectorVec2_fst]
      rfl
    simp_rw [hpt]
    rw [lintegral_finsetSum _ fun K₁ _ => ?_]
    · exact Finset.sum_congr rfl fun K₁ _ => (hmeq _).symm
    · have h : Measurable fun g₂ =>
          ∫⁻ g₁, Set.indicator S (fun p =>
            ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ
              sectorVec2_fst k₁ k₂ w K₁ η) z‖ ^ 2)) (g₁, g₂) ∂cgaussPi (c × c) :=
        (((continuous_normSq_res_gaussBra2 k₁ k₂ (sectorVec2_fst k₁ k₂ w K₁ η)).measurable.ennreal_ofReal).indicator hS).lintegral_prod_left'
      convert h using 1
      funext g₂
      have hSg : MeasurableSet {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} :=
        ((continuous_gaussDirVar w).measurable.prodMk measurable_const) hrel
      rw [gaussNu, withDensity_apply _ hSg, ← lintegral_indicator hSg]
      refine lintegral_congr fun g₁ => ?_
      by_cases hm : rel (gaussDirVar w g₁) (gaussDirVar w g₂)
      · rw [Set.indicator_of_mem (show g₁ ∈ {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm),
          Set.indicator_of_mem (show (g₁, g₂) ∈ S from hm)]
        simp only [res_gaussBra2_eq_slice2]
      · rw [Set.indicator_of_notMem (show g₁ ∉ {g₁ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm),
          Set.indicator_of_notMem (show (g₁, g₂) ∉ S from hm)]
  have hsplit2 : ∀ η : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ,
      (res_gaussNu2 k₁ k₂ η) S =
        ∑ K₂ ∈ Finset.range (k₂ + 1), (res_gaussNu2 k₁ k₂ (sectorVec2_snd k₁ k₂ w K₂ η)) S := by
    intro η
    have hmeq : ∀ ζ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ,
        (res_gaussNu2 k₁ k₂ ζ) S =
          ∫⁻ g₁, (gaussNu k₂ (slice1 k₁ k₂ g₁ ζ)) {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)}
            ∂cgaussPi (c × c) := fun ζ => by
      rw [res_gaussNu2, withDensity_apply _ hS, ← lintegral_indicator hS,
        lintegral_prod _ (((continuous_normSq_res_gaussBra2 k₁ k₂ ζ).measurable.ennreal_ofReal).indicator hS).aemeasurable]
      refine lintegral_congr fun g₁ => ?_
      have hSg : MeasurableSet {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} :=
        (measurable_const.prodMk (continuous_gaussDirVar w).measurable) hrel
      rw [gaussNu, withDensity_apply _ hSg, ← lintegral_indicator hSg]
      refine lintegral_congr fun g₂ => ?_
      by_cases hm : rel (gaussDirVar w g₁) (gaussDirVar w g₂)
      · rw [Set.indicator_of_mem (show (g₁, g₂) ∈ S from hm),
          Set.indicator_of_mem (show g₂ ∈ {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm)]
        simp only [res_gaussBra2_eq_slice1]
      · rw [Set.indicator_of_notMem (show (g₁, g₂) ∉ S from hm),
          Set.indicator_of_notMem (show g₂ ∉ {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm)]
    rw [hmeq η]
    have hpt : ∀ g₁,
        (gaussNu k₂ (slice1 k₁ k₂ g₁ η)) {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} =
          ∑ K₂ ∈ Finset.range (k₂ + 1),
            (gaussNu k₂ (slice1 k₁ k₂ g₁ (sectorVec2_snd k₁ k₂ w K₂ η)))
              {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} := fun g₁ => by
      let B : Set ℝ := {x | rel (gaussDirVar w g₁) x}
      have hB : MeasurableSet B := (measurable_const.prodMk measurable_id) hrel
      have hmap := congrArg (fun ν => ν B) (map_gaussDirVar_gaussNu k₂ hw (slice1 k₁ k₂ g₁ η))
      dsimp only at hmap
      rw [Measure.map_apply (continuous_gaussDirVar w).measurable hB,
        Measure.coe_finsetSum, Finset.sum_apply] at hmap
      refine hmap.trans (Finset.sum_congr rfl fun K₂ _ => ?_)
      rw [Measure.map_apply (continuous_gaussDirVar w).measurable hB, slice1_sectorVec2_snd]
      rfl
    simp_rw [hpt]
    rw [lintegral_finsetSum _ fun K₂ _ => ?_]
    · exact Finset.sum_congr rfl fun K₂ _ => (hmeq _).symm
    · have h : Measurable fun g₁ =>
          ∫⁻ g₂, Set.indicator S (fun p =>
            ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ
              sectorVec2_snd k₁ k₂ w K₂ η) z‖ ^ 2)) (g₁, g₂) ∂cgaussPi (c × c) :=
        (((continuous_normSq_res_gaussBra2 k₁ k₂ (sectorVec2_snd k₁ k₂ w K₂ η)).measurable.ennreal_ofReal).indicator hS).lintegral_prod_right'
      convert h using 1
      funext g₁
      have hSg : MeasurableSet {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} :=
        (measurable_const.prodMk (continuous_gaussDirVar w).measurable) hrel
      rw [gaussNu, withDensity_apply _ hSg, ← lintegral_indicator hSg]
      refine lintegral_congr fun g₂ => ?_
      by_cases hm : rel (gaussDirVar w g₁) (gaussDirVar w g₂)
      · rw [Set.indicator_of_mem (show g₂ ∈ {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm),
          Set.indicator_of_mem (show (g₁, g₂) ∈ S from hm)]
        simp only [res_gaussBra2_eq_slice1]
      · rw [Set.indicator_of_notMem (show g₂ ∉ {g₂ | rel (gaussDirVar w g₁) (gaussDirVar w g₂)} from hm),
          Set.indicator_of_notMem (show (g₁, g₂) ∉ S from hm)]
  have htot : (res_gaussNu2 k₁ k₂ ξ) S =
      ∑ K₁ ∈ Finset.range (k₁ + 1), ∑ K₂ ∈ Finset.range (k₂ + 1),
        (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) S := by
    rw [hsplit1 ξ]
    refine Finset.sum_congr rfl fun K₁ _ => ?_
    rw [hsplit2]
    refine Finset.sum_congr rfl fun K₂ _ => ?_
    rw [sectorVec2_snd_fst]
  have hfin : ∀ K₁ K₂, (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) S < ⊤ := fun K₁ K₂ => by
    calc (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) S
        ≤ (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) Set.univ :=
          measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (∑ i, ‖res_sectorVec2 k₁ k₂ w K₁ K₂ ξ i‖ ^ 2) := by
          rw [res_gaussNu2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            lintegral_normSq_res_gaussBra2]
      _ < ⊤ := ENNReal.ofReal_lt_top
  simp only [measureReal_def]
  rw [htot, ENNReal.toReal_sum fun K₁ _ =>
    (ENNReal.sum_lt_top.mpr fun K₂ _ => hfin K₁ K₂).ne]
  exact Finset.sum_congr rfl fun K₁ _ =>
    ENNReal.toReal_sum fun K₂ _ => (hfin K₁ K₂).ne

end TwoListHelpers

end LAppReserveAux

section TwoListGauss

variable {c : Type} [Fintype c] [DecidableEq c] {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem res_integrable_normSq_gaussBra2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Integrable (fun p : (c × c → ℂ) × (c × c → ℂ) => ∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z‖ ^ 2)
      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) := by
  refine ⟨(LAppReserveAux.continuous_normSq_res_gaussBra2 k₁ k₂ ξ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ p : (c × c → ℂ) × (c × c → ℂ),
      ‖∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z‖ ^ 2‖ₑ =
        ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ) z‖ ^ 2) := fun p =>
    Real.enorm_eq_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [heq]
  rw [LAppReserveAux.lintegral_normSq_res_gaussBra2]
  exact ENNReal.ofReal_lt_top

instance res_isFiniteMeasure_gaussNu2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    IsFiniteMeasure (res_gaussNu2 k₁ k₂ ξ) :=
  isFiniteMeasure_withDensity_ofReal (res_integrable_normSq_gaussBra2 k₁ k₂ ξ).2

theorem res_gaussNu2_real_univ (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    (res_gaussNu2 k₁ k₂ ξ).real Set.univ = ∑ i, ‖ξ i‖ ^ 2 := by
  rw [measureReal_def, res_gaussNu2, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, LAppReserveAux.lintegral_normSq_res_gaussBra2,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem res_countWeight2_nonneg (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    0 ≤ res_countWeight2 k₁ k₂ w K₁ K₂ ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Marginal MGF of `w† D_+ w` in count sector `(K₁, K₂)`: gamma of shape `n + K₁`. -/
theorem mgf_fst_gaussNu2_sector (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1) {s : ℝ}
    (hs : s < 1) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ProbabilityTheory.mgf (fun p => gaussDirVar w p.1)
        (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) s =
      res_countWeight2 k₁ k₂ w K₁ K₂ ξ * (1 - s) ^ (-((Fintype.card c : ℝ) + K₁)) := by
  let ξ' := res_sectorVec2 k₁ k₂ w K₁ K₂ ξ
  have hint := LAppReserveAux.integrable_exp_fst_gaussNu2 k₁ k₂ hw hs K₁ K₂ ξ
  have hmeas_d : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2) :=
    (LAppReserveAux.continuous_normSq_res_gaussBra2 k₁ k₂ ξ').measurable.ennreal_ofReal
  have hmeas_e : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (Real.exp (s * gaussDirVar w p.1)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_gaussDirVar w).measurable.comp measurable_fst))).ennreal_ofReal
  have hlint : ∫⁻ p, ENNReal.ofReal (Real.exp (s * gaussDirVar w p.1))
        ∂res_gaussNu2 k₁ k₂ ξ' =
      ENNReal.ofReal (res_countWeight2 k₁ k₂ w K₁ K₂ ξ * (1 - s) ^ (-((Fintype.card c : ℝ) + K₁))) := by
    rw [res_gaussNu2, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_e]
    simp_rw [Pi.mul_apply]
    rw [lintegral_prod_symm _ (hmeas_d.mul hmeas_e).aemeasurable]
    have hinner : ∀ g₂, ∫⁻ g₁, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
          ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) ∂cgaussPi (c × c) =
        ENNReal.ofReal ((∑ p, ‖LAppReserveAux.slice2 k₁ k₂ g₂ ξ' p‖ ^ 2) *
          (1 - s) ^ (-((Fintype.card c : ℝ) + K₁))) := fun g₂ => by
      let η := LAppReserveAux.slice2 k₁ k₂ g₂ ξ'
      have hη : η = sectorVec k₁ w K₁ η := LAppReserveAux.slice2_res_sectorVec2 k₁ k₂ hw K₁ K₂ g₂ ξ
      have hcw : countWeight k₁ w K₁ η = ∑ p, ‖η p‖ ^ 2 := by unfold countWeight; rw [← hη]
      have hd : Measurable fun g₁ => ENNReal.ofReal (∑ z, ‖(gaussBra k₁ g₁ *ᵥ η) z‖ ^ 2) :=
        (LAppReserveAux.continuous_normSq_gaussBra k₁ η).measurable.ennreal_ofReal
      have hme : Measurable fun g₁ : c × c → ℂ => ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_gaussDirVar w).measurable)).ennreal_ofReal
      calc ∫⁻ g₁, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
              ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) ∂cgaussPi (c × c)
          = ∫⁻ g₁, ENNReal.ofReal (Real.exp (s * gaussDirVar w g₁)) ∂gaussNu k₁ η := by
            rw [gaussNu, lintegral_withDensity_eq_lintegral_mul _ hd hme]
            refine lintegral_congr fun g₁ => ?_
            simp only [LAppReserveAux.res_gaussBra2_eq_slice2, η, Pi.mul_apply]
        _ = ENNReal.ofReal (ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₁ η) s) :=
            (ofReal_integral_eq_lintegral_ofReal (integrable_exp_gaussDirVar k₁ hw hs η)
              (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
        _ = ENNReal.ofReal ((∑ p, ‖η p‖ ^ 2) * (1 - s) ^ (-((Fintype.card c : ℝ) + K₁))) := by
            rw [show ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₁ η) s =
              countWeight k₁ w K₁ η * (1 - s) ^ (-((Fintype.card c : ℝ) + K₁)) by
              have hmgf := mgf_gaussDirVar_sector k₁ hw hs K₁ η
              rw [← hη] at hmgf; exact hmgf, hcw]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((LAppReserveAux.integrable_normSq_slice2 k₁ k₂ ξ').mul_const _)
      (ae_of_all _ fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Real.rpow_nonneg (by linarith) _)),
      integral_mul_const, LAppReserveAux.integral_normSq_slice2]
    rfl
  rw [ProbabilityTheory.mgf,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hint.aestronglyMeasurable,
    hlint,
    ENNReal.toReal_ofReal (mul_nonneg (res_countWeight2_nonneg k₁ k₂ w K₁ K₂ ξ)
      (Real.rpow_nonneg (by linarith) _))]

/-- Marginal MGF of `w† D_- w` in count sector `(K₁, K₂)`: gamma of shape `n + K₂`. -/
theorem mgf_snd_gaussNu2_sector (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1) {s : ℝ}
    (hs : s < 1) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ProbabilityTheory.mgf (fun p => gaussDirVar w p.2)
        (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)) s =
      res_countWeight2 k₁ k₂ w K₁ K₂ ξ * (1 - s) ^ (-((Fintype.card c : ℝ) + K₂)) := by
  let ξ' := res_sectorVec2 k₁ k₂ w K₁ K₂ ξ
  have hint := LAppReserveAux.integrable_exp_snd_gaussNu2 k₁ k₂ hw hs K₁ K₂ ξ
  have hmeas_d : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ') z‖ ^ 2) :=
    (LAppReserveAux.continuous_normSq_res_gaussBra2 k₁ k₂ ξ').measurable.ennreal_ofReal
  have hmeas_e : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (Real.exp (s * gaussDirVar w p.2)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_gaussDirVar w).measurable.comp measurable_snd))).ennreal_ofReal
  have hlint : ∫⁻ p, ENNReal.ofReal (Real.exp (s * gaussDirVar w p.2))
        ∂res_gaussNu2 k₁ k₂ ξ' =
      ENNReal.ofReal (res_countWeight2 k₁ k₂ w K₁ K₂ ξ * (1 - s) ^ (-((Fintype.card c : ℝ) + K₂))) := by
    rw [res_gaussNu2, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_e]
    simp_rw [Pi.mul_apply]
    rw [lintegral_prod _ (hmeas_d.mul hmeas_e).aemeasurable]
    have hinner : ∀ g₁, ∫⁻ g₂, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
          ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) ∂cgaussPi (c × c) =
        ENNReal.ofReal ((∑ p, ‖LAppReserveAux.slice1 k₁ k₂ g₁ ξ' p‖ ^ 2) *
          (1 - s) ^ (-((Fintype.card c : ℝ) + K₂))) := fun g₁ => by
      let η := LAppReserveAux.slice1 k₁ k₂ g₁ ξ'
      have hη : η = sectorVec k₂ w K₂ η := LAppReserveAux.slice1_res_sectorVec2 k₁ k₂ hw K₁ K₂ g₁ ξ
      have hcw : countWeight k₂ w K₂ η = ∑ p, ‖η p‖ ^ 2 := by unfold countWeight; rw [← hη]
      have hd : Measurable fun g₂ => ENNReal.ofReal (∑ z, ‖(gaussBra k₂ g₂ *ᵥ η) z‖ ^ 2) :=
        (LAppReserveAux.continuous_normSq_gaussBra k₂ η).measurable.ennreal_ofReal
      have hme : Measurable fun g₂ : c × c → ℂ => ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_gaussDirVar w).measurable)).ennreal_ofReal
      calc ∫⁻ g₂, ENNReal.ofReal (∑ z, ‖(res_gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ') z‖ ^ 2) *
              ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) ∂cgaussPi (c × c)
          = ∫⁻ g₂, ENNReal.ofReal (Real.exp (s * gaussDirVar w g₂)) ∂gaussNu k₂ η := by
            rw [gaussNu, lintegral_withDensity_eq_lintegral_mul _ hd hme]
            refine lintegral_congr fun g₂ => ?_
            simp only [LAppReserveAux.res_gaussBra2_eq_slice1, η, Pi.mul_apply]
        _ = ENNReal.ofReal (ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₂ η) s) :=
            (ofReal_integral_eq_lintegral_ofReal (integrable_exp_gaussDirVar k₂ hw hs η)
              (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
        _ = ENNReal.ofReal ((∑ p, ‖η p‖ ^ 2) * (1 - s) ^ (-((Fintype.card c : ℝ) + K₂))) := by
            rw [show ProbabilityTheory.mgf (gaussDirVar w) (gaussNu k₂ η) s =
              countWeight k₂ w K₂ η * (1 - s) ^ (-((Fintype.card c : ℝ) + K₂)) by
              have hmgf := mgf_gaussDirVar_sector k₂ hw hs K₂ η
              rw [← hη] at hmgf; exact hmgf, hcw]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((LAppReserveAux.integrable_normSq_slice1 k₁ k₂ ξ').mul_const _)
      (ae_of_all _ fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Real.rpow_nonneg (by linarith) _)),
      integral_mul_const, LAppReserveAux.integral_normSq_slice1]
    rfl
  rw [ProbabilityTheory.mgf,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hint.aestronglyMeasurable,
    hlint,
    ENNReal.toReal_ofReal (mul_nonneg (res_countWeight2_nonneg k₁ k₂ w K₁ K₂ ξ)
      (Real.rpow_nonneg (by linarith) _))]

/-- **Directional gamma difference tail for two lists (`[H22](3)`, `[H26](5)`)**:
`|w† D_+ w - w† D_- w| > B_diff + 2 t_gam` requires either total count `K₁ + K₂ > B_tot`, signed
count `|K₁ - K₂| > B_diff`, or a gamma fluctuation `≥ t_gam` from shape `n + K_j ≤ n + B_tot`
(the two offsets `n` cancel). -/
theorem gaussNu2_diff_tail [Nonempty c] (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ)
    {B_tot B_diff t_gam : ℝ} (hBt : 0 ≤ B_tot) (hBd : 0 ≤ B_diff) (ht : 0 ≤ t_gam) :
    (res_gaussNu2 k₁ k₂ ξ).real
        {p | B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|} ≤
      (∑ K₁ ∈ Finset.range (k₁ + 1), ∑ K₂ ∈ Finset.range (k₂ + 1),
        if B_tot < (K₁ : ℝ) + K₂ then res_countWeight2 k₁ k₂ w K₁ K₂ ξ else 0) +
      (∑ K₁ ∈ Finset.range (k₁ + 1), ∑ K₂ ∈ Finset.range (k₂ + 1),
        if B_diff < |(K₁ : ℝ) - K₂| then res_countWeight2 k₁ k₂ w K₁ K₂ ξ else 0) +
      4 * (∑ i, ‖ξ i‖ ^ 2) *
        Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
  have hφ : MeasurableSet {q : ℝ × ℝ | B_diff + 2 * t_gam < |q.1 - q.2|} :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs |>.measurableSet
  rw [LAppReserveAux.res_gaussNu2_real_eq_sum_sectors k₁ k₂ hw ξ
    (rel := fun x y => B_diff + 2 * t_gam < |x - y|) hφ]
  have hsec : ∀ K₁ K₂,
      (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)).real
          {p | B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|} ≤
        (if B_tot < (K₁ : ℝ) + K₂ then res_countWeight2 k₁ k₂ w K₁ K₂ ξ else 0) +
        (if B_diff < |(K₁ : ℝ) - K₂| then res_countWeight2 k₁ k₂ w K₁ K₂ ξ else 0) +
        4 * res_countWeight2 k₁ k₂ w K₁ K₂ ξ *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
    intro K₁ K₂
    set cw := res_countWeight2 k₁ k₂ w K₁ K₂ ξ
    have hcw0 : 0 ≤ cw := res_countWeight2_nonneg k₁ k₂ w K₁ K₂ ξ
    have he0 : 0 ≤ Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) :=
      (Real.exp_pos _).le
    have hmass : (res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)).real
        {p | B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|} ≤ cw :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (res_gaussNu2_real_univ k₁ k₂ _)
    by_cases h1 : B_tot < (K₁ : ℝ) + K₂
    · rw [if_pos h1]
      have h2nn : 0 ≤ if B_diff < |(K₁ : ℝ) - K₂| then cw else 0 := by split_ifs <;> linarith
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hcw0) he0]
    · by_cases h2 : B_diff < |(K₁ : ℝ) - K₂|
      · rw [if_neg h1, if_pos h2]
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hcw0) he0]
      · rw [if_neg h1, if_neg h2, zero_add, zero_add]
        push_neg at h1 h2
        let ν := res_gaussNu2 k₁ k₂ (res_sectorVec2 k₁ k₂ w K₁ K₂ ξ)
        have hsub : {p : (c × c → ℂ) × (c × c → ℂ) |
            B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|} ⊆
          {p | t_gam ≤ |gaussDirVar w p.1 - ((Fintype.card c : ℝ) + K₁)|} ∪
          {p | t_gam ≤ |gaussDirVar w p.2 - ((Fintype.card c : ℝ) + K₂)|} := by
          intro p hp
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hc
          have htri : |gaussDirVar w p.1 - gaussDirVar w p.2| ≤
              |gaussDirVar w p.1 - ((Fintype.card c : ℝ) + K₁)| +
              |gaussDirVar w p.2 - ((Fintype.card c : ℝ) + K₂)| +
              |(K₁ : ℝ) - K₂| := by
            calc |gaussDirVar w p.1 - gaussDirVar w p.2|
                = |(gaussDirVar w p.1 - ((Fintype.card c : ℝ) + K₁)) -
                    (gaussDirVar w p.2 - ((Fintype.card c : ℝ) + K₂)) +
                    ((K₁ : ℝ) - K₂)| := by congr 1; ring
              _ ≤ |(gaussDirVar w p.1 - ((Fintype.card c : ℝ) + K₁)) -
                    (gaussDirVar w p.2 - ((Fintype.card c : ℝ) + K₂))| +
                  |(K₁ : ℝ) - K₂| := abs_add_le _ _
              _ ≤ (|gaussDirVar w p.1 - ((Fintype.card c : ℝ) + K₁)| +
                    |gaussDirVar w p.2 - ((Fintype.card c : ℝ) + K₂)|) +
                  |(K₁ : ℝ) - K₂| := add_le_add (abs_sub _ _) le_rfl
          linarith [hp.out]
        have htail1 : ν.real {p | t_gam ≤ |gaussDirVar w p.1 - ((Fintype.card c : ℝ) + K₁)|} ≤
            2 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + K₁)) t_gam / 4)) :=
          tail_of_mgf
            (fun s hs => LAppReserveAux.integrable_exp_fst_gaussNu2 k₁ k₂ hw (by linarith [le_abs_self s]) K₁ K₂ ξ)
            (fun s hs => (mgf_fst_gaussNu2_sector k₁ k₂ hw (by linarith [le_abs_self s]) K₁ K₂ ξ).le)
            ht
        have htail2 : ν.real {p | t_gam ≤ |gaussDirVar w p.2 - ((Fintype.card c : ℝ) + K₂)|} ≤
            2 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + K₂)) t_gam / 4)) :=
          tail_of_mgf
            (fun s hs => LAppReserveAux.integrable_exp_snd_gaussNu2 k₁ k₂ hw (by linarith [le_abs_self s]) K₁ K₂ ξ)
            (fun s hs => (mgf_snd_gaussNu2_sector k₁ k₂ hw (by linarith [le_abs_self s]) K₁ K₂ ξ).le)
            ht
        have hn_pos : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
        have hm1 : Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + K₁)) t_gam / 4)) ≤
            Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) :=
          Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
            (min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg t_gam) (by positivity) (by linarith)))
            (by norm_num)))
        have hm2 : Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + K₂)) t_gam / 4)) ≤
            Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) :=
          Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
            (min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg t_gam) (by positivity) (by linarith)))
            (by norm_num)))
        calc ν.real {p | B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|}
            ≤ ν.real _ := measureReal_mono hsub
          _ ≤ ν.real _ + ν.real _ := measureReal_union_le _ _
          _ ≤ 2 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + K₁)) t_gam / 4)) +
                2 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + K₂)) t_gam / 4)) :=
              add_le_add htail1 htail2
          _ ≤ 2 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) +
                2 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
              gcongr
          _ = 4 * cw * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
              ring
  refine (Finset.sum_le_sum fun K₁ _ => Finset.sum_le_sum fun K₂ _ => hsec K₁ K₂).trans ?_
  simp_rw [Finset.sum_add_distrib]
  have hcw_sum : ∑ K₁ ∈ Finset.range (k₁ + 1), ∑ K₂ ∈ Finset.range (k₂ + 1),
      4 * res_countWeight2 k₁ k₂ w K₁ K₂ ξ *
        Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) =
      4 * (∑ i, ‖ξ i‖ ^ 2) *
        Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [LAppReserveAux.sum_res_countWeight2 k₁ k₂ hw ξ]
  rw [hcw_sum]

/-- Summed form of `gaussNu2_diff_tail` over a finite family of sample/split outcomes `s ∈ G_S`
(supplies the directional coupling hypothesis of `signed_reserve_norm` in `LAppDerivUV`). -/
theorem gaussNu2_mixture_diff_tail [Nonempty c] {S : Type*} [Fintype S] (G_S : Set S)
    [DecidablePred (· ∈ G_S)] (k₁ k₂ : S → ℕ) (Zs : S → Type*) [∀ s, Fintype (Zs s)]
    [∀ s, DecidableEq (Zs s)] {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (ξ : (s : S) → Zs s × TensorPowerProfile (c × c) (k₁ s) × TensorPowerProfile (c × c) (k₂ s) → ℂ)
    {B_tot B_diff t_gam : ℝ} (hBt : 0 ≤ B_tot) (hBd : 0 ≤ B_diff) (ht : 0 ≤ t_gam) :
    ∑ s : S, (if s ∈ G_S then
        (res_gaussNu2 (k₁ s) (k₂ s) (ξ s)).real
          {p | B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|} else 0) ≤
      (∑ s : S, if s ∈ G_S then
          ∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
            if B_tot < (K₁ : ℝ) + K₂ then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0
        else 0) +
      (∑ s : S, if s ∈ G_S then
          ∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
            if B_diff < |(K₁ : ℝ) - K₂| then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0
        else 0) +
      4 * (∑ s : S, ∑ i, ‖ξ s i‖ ^ 2) *
        Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
  have h1 : ∑ s : S, (if s ∈ G_S then
        (res_gaussNu2 (k₁ s) (k₂ s) (ξ s)).real
          {p | B_diff + 2 * t_gam < |gaussDirVar w p.1 - gaussDirVar w p.2|} else 0) ≤
      ∑ s : S, (if s ∈ G_S then
        (∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
          if B_tot < (K₁ : ℝ) + K₂ then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0) +
        (∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
          if B_diff < |(K₁ : ℝ) - K₂| then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0) +
        4 * (∑ i, ‖ξ s i‖ ^ 2) *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4))
      else 0) := by
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs
    · exact gaussNu2_diff_tail (k₁ s) (k₂ s) hw (ξ s) hBt hBd ht
    · exact le_rfl
  refine h1.trans ?_
  have hsplit : ∀ s : S, (if s ∈ G_S then
        (∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
          if B_tot < (K₁ : ℝ) + K₂ then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0) +
        (∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
          if B_diff < |(K₁ : ℝ) - K₂| then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0) +
        4 * (∑ i, ‖ξ s i‖ ^ 2) *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4))
      else 0) =
      (if s ∈ G_S then ∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
          if B_tot < (K₁ : ℝ) + K₂ then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0 else 0) +
      (if s ∈ G_S then ∑ K₁ ∈ Finset.range (k₁ s + 1), ∑ K₂ ∈ Finset.range (k₂ s + 1),
          if B_diff < |(K₁ : ℝ) - K₂| then res_countWeight2 (k₁ s) (k₂ s) w K₁ K₂ (ξ s) else 0 else 0) +
      (if s ∈ G_S then 4 * (∑ i, ‖ξ s i‖ ^ 2) *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) else 0) := by
    intro s
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  gcongr
  calc ∑ s : S, (if s ∈ G_S then 4 * (∑ i, ‖ξ s i‖ ^ 2) *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) else 0)
      ≤ ∑ s : S, 4 * (∑ i, ‖ξ s i‖ ^ 2) *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (Real.exp_pos _).le
    _ = 4 * (∑ s : S, ∑ i, ‖ξ s i‖ ^ 2) *
          Real.exp (-(min (t_gam ^ 2 / ((Fintype.card c : ℝ) + B_tot)) t_gam / 4)) := by
        rw [Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq c] in
/-- The quadratic form of `Dᵀ = (g g†)ᵀ` at `z` equals `gaussDirVar (star z) g`
(connects `reQuad ((D_pos)ᵀ - (D_neg)ᵀ) z` in `signed_reserve_norm` to `gaussNu2_diff_tail`). -/
theorem reQuad_transpose_gaussD (g : c × c → ℂ) (z : EuclideanSpace ℂ c) :
    reQuad (gaussD g)ᵀ z = gaussDirVar (star (WithLp.ofLp z)) g := by
  simp only [reQuad, gaussDirVar, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Pi.star_apply, star_star]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end TwoListGauss

/-! ### Directional signed-count tail and operator-norm tail (`signed_reserve_norm`, `[H26]`) -/

section SignedReserve

variable {c : Type} [Fintype c] [DecidableEq c]

/-- Absolute threshold `u₀ = 1020` for `signed_reserve_norm` (`[H26]`), absorbing the `1/4`-net
size `e^{5n}` against the exponent `u n / 102` (`5 n ≤ u n / 204`). -/
def reserveU0 : ℝ := 1020

theorem reserveU0_eq : reserveU0 = 1020 := rfl

theorem genU0_le_reserveU0 : genU0 ≤ reserveU0 := by
  norm_num [genU0, reserveU0]

/-- **Directional unsigned and signed count tails with reserve bias (`[H26](4)–(5)`)**: combines
the `u`-growing unsigned budget, Markov on `∑ R_i` (from `reserve_excess_lintegral_le`),
`Records.count_le_of_predictable_budget`, and `Records.freedman_final_of_le`, integrated over `g`
against `supplyMeasure (2 * m)`. -/
theorem directional_signed_count_tail [Nonempty c] {L : ℕ} {Rec : Fin L → Type*}
    [∀ j, Fintype (Rec j)] {m : ℕ} (hm : Fintype.card c ^ 3 ≤ m)
    {u C_u C_dr C_r : ℝ} (hu : 1 ≤ u) (hCu : 1 ≤ C_u) (hCdr : 0 ≤ C_dr) (hCr : 0 ≤ C_r)
    (P : (c × c → ℂ) → Records L Rec) (hP_meas : ∀ r, Measurable fun g => (P g).mass r)
    (G_dir : Set ((j : Fin L) → Rec j))
    {X_pos X_neg : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hXp_ad : ∀ i, Records.DependsUpTo i (X_pos i))
    (hXn_ad : ∀ i, Records.DependsUpTo i (X_neg i))
    (hXp0 : ∀ i r, 0 ≤ X_pos i r) (hXn0 : ∀ i r, 0 ≤ X_neg i r)
    (hXle : ∀ i r, X_pos i r + X_neg i r ≤ 1)
    (hub : ∀ g, (P g).law.toOuterMeasure
      ({r | C_u * u * ((m : ℝ) / Fintype.card c) <
          ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r} ∩ G_dir) ≤
      ENNReal.ofReal (2 * Real.exp (-(u * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) / 102))))
    {R : Fin L → (c × c → ℂ) → ((j : Fin L) → Rec j) → ℝ}
    (hR0 : ∀ i g r, 0 ≤ R i g r)
    (hR_meas : ∀ i r, Measurable fun g => R i g r)
    (hdrift : ∀ i g r, |(P g).condExp i (fun r' => X_pos i r' - X_neg i r') r| ≤
      C_dr * (Fintype.card c : ℝ) *
        (u * (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r + R i g r) / Real.sqrt m)
    (hR_exp : ∫⁻ g, ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r))
        ∂supplyMeasure (c := c) (2 * m) ≤
      ENNReal.ofReal (C_r * ((m : ℝ) / Fintype.card c) *
        Real.exp (-(u * Fintype.card c / 12)))) :
    ∫⁻ g, ((P g).law.toOuterMeasure
        ({r | 2 * C_u * u * ((m : ℝ) / Fintype.card c) <
            ∑ i, (X_pos i r + X_neg i r)} ∩ G_dir) +
        (P g).law.toOuterMeasure
        ({r | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m <
            |∑ i, (X_pos i r - X_neg i r)|} ∩ G_dir))
        ∂supplyMeasure (c := c) (2 * m) ≤
      ENNReal.ofReal ((7 + C_r) * Real.exp (-(u * Fintype.card c / 102))) := by
  have hn_pos : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card c := by exact_mod_cast Fintype.card_pos
  have hm_ge_n3 : (Fintype.card c : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge_n3
  set n : ℝ := (Fintype.card c : ℝ)
  set T₀ : ℝ := (m : ℝ) / n
  have hT₀_pos : 0 < T₀ := by positivity
  have hsqrt_ge_n : n ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq hn_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hT₀_ge_sqrt : Real.sqrt m ≤ T₀ := by
    dsimp [T₀]
    rw [le_div_iff₀ hn_pos]
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    nlinarith
  have hT₀_ge_n : n ≤ T₀ := hsqrt_ge_n.trans hT₀_ge_sqrt
  have hmn2_ge_n : n ≤ (m : ℝ) / n ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
    nlinarith
  have hsqT₀ : (Real.sqrt m) ^ 2 = n * T₀ := by
    dsimp [T₀]
    rw [Real.sq_sqrt hm_pos.le]
    field_simp [hn_pos.ne']
  have hpt : ∀ g, (P g).law.toOuterMeasure
        ({r | 2 * C_u * u * T₀ < ∑ i, (X_pos i r + X_neg i r)} ∩ G_dir) +
        (P g).law.toOuterMeasure
        ({r | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m <
          |∑ i, (X_pos i r - X_neg i r)|} ∩ G_dir) ≤
      2 * (P g).law.toOuterMeasure
        ({r | C_u * u * T₀ < ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r} ∩ G_dir) +
      ENNReal.ofReal (Real.exp (-(u * n / 102))) +
      ENNReal.ofReal (2 * Real.exp (-(u * n / 102))) +
      ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀) := by
    intro g
    let E_ub : Set ((j : Fin L) → Rec j) :=
      {r | C_u * u * T₀ < ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r} ∩ G_dir
    let E_R : Set ((j : Fin L) → Rec j) := {r | T₀ < ∑ i, R i g r}
    have hX1 : (P g).law.toOuterMeasure
          ({r | 2 * C_u * u * T₀ < ∑ i, (X_pos i r + X_neg i r)} ∩ G_dir) ≤
        (P g).law.toOuterMeasure E_ub + ENNReal.ofReal (Real.exp (-(u * n / 102))) := by
      have hsub : {r | 2 * C_u * u * T₀ < ∑ i, (X_pos i r + X_neg i r)} ∩ G_dir ⊆
          E_ub ∪ {r | C_u * u * T₀ + C_u * u * T₀ ≤ ∑ i, (X_pos i r + X_neg i r) ∧
            ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r ≤ C_u * u * T₀} := by
        rintro r ⟨hlt, hG⟩
        by_cases hub' : C_u * u * T₀ < ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r
        · exact Or.inl ⟨hub', hG⟩
        · exact Or.inr ⟨by dsimp only [Set.mem_setOf_eq] at hlt; linarith, not_lt.mp hub'⟩
      have hcnt := (P g).count_le_of_predictable_budget
        (X := fun i r => X_pos i r + X_neg i r) (C_u * u * T₀) (C_u * u * T₀)
        (fun i => (hXp_ad i).comp₂ (hXn_ad i) (· + ·))
        (fun i r => add_nonneg (hXp0 i r) (hXn0 i r))
        hXle (by positivity)
      have hexp : -((C_u * u * T₀) ^ 2) / (2 * (C_u * u * T₀ + C_u * u * T₀ / 3)) ≤
          -(u * n / 102) := by
        have h1 : (C_u * u * T₀) ^ 2 / (2 * (C_u * u * T₀ + C_u * u * T₀ / 3)) =
            (3 / 8) * (C_u * u * T₀) := by
          field_simp [hT₀_pos.ne', (show 0 < C_u * u by positivity).ne']
          ring
        rw [neg_div, h1]
        have h2 : u * n ≤ C_u * u * T₀ := by
          calc u * n ≤ u * T₀ := mul_le_mul_of_nonneg_left hT₀_ge_n (by positivity)
            _ = 1 * (u * T₀) := by ring
            _ ≤ C_u * (u * T₀) := mul_le_mul_of_nonneg_right hCu (by positivity)
            _ = C_u * u * T₀ := by ring
        have hun0 : 0 ≤ u * n := by positivity
        linarith
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans
          (add_le_add le_rfl (hcnt.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)))))
    have hX2 : (P g).law.toOuterMeasure
          ({r | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m <
            |∑ i, (X_pos i r - X_neg i r)|} ∩ G_dir) ≤
        (P g).law.toOuterMeasure E_ub + ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀) +
        ENNReal.ofReal (2 * Real.exp (-(u * n / 102))) := by
      let Y : Fin L → ((j : Fin L) → Rec j) → ℝ := fun i r => X_pos i r - X_neg i r
      let Δ : Fin L → ((j : Fin L) → Rec j) → ℝ := fun i r => Y i r - (P g).condExp i (Y i) r
      let V : Fin L → ((j : Fin L) → Rec j) → ℝ :=
        fun i r => (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r
      have hsub : {r | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m < |∑ i, Y i r|} ∩ G_dir ⊆
          E_ub ∪ E_R ∪
          {r | C_u * u * Real.sqrt m ≤ |∑ i, Δ i r| ∧ ∑ i, V i r ≤ C_u * u * T₀} := by
        rintro r ⟨hlt, hG⟩
        by_cases hub' : C_u * u * T₀ < ∑ i, V i r
        · exact Or.inl (Or.inl ⟨hub', hG⟩)
        · by_cases hR' : T₀ < ∑ i, R i g r
          · exact Or.inl (Or.inr hR')
          · refine Or.inr ⟨?_, not_lt.mp hub'⟩
            have hdrift_sum : |∑ i, (P g).condExp i (Y i) r| ≤
                C_dr * (C_u + 1) * u ^ 2 * Real.sqrt m := by
              calc |∑ i, (P g).condExp i (Y i) r|
                  ≤ ∑ i, |(P g).condExp i (Y i) r| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i, C_dr * n * (u * V i r + R i g r) / Real.sqrt m :=
                    Finset.sum_le_sum fun i _ => hdrift i g r
                _ = C_dr * n * (u * ∑ i, V i r + ∑ i, R i g r) / Real.sqrt m := by
                    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
                _ ≤ C_dr * n * (u * (C_u * u * T₀) + T₀) / Real.sqrt m := by
                    gcongr
                    · exact not_lt.mp hub'
                    · exact not_lt.mp hR'
                _ = C_dr * (C_u * u ^ 2 + 1) * Real.sqrt m := by
                    have hT_eq : n * T₀ / Real.sqrt m = Real.sqrt m := by
                      rw [← hsqT₀, sq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hm_pos).ne']
                    calc C_dr * n * (u * (C_u * u * T₀) + T₀) / Real.sqrt m
                        = C_dr * (C_u * u ^ 2 + 1) * (n * T₀ / Real.sqrt m) := by ring
                      _ = _ := by rw [hT_eq]
                _ ≤ C_dr * (C_u + 1) * u ^ 2 * Real.sqrt m := by
                    have h1 : C_u * u ^ 2 + 1 ≤ (C_u + 1) * u ^ 2 := by nlinarith
                    calc C_dr * (C_u * u ^ 2 + 1) * Real.sqrt m
                        = C_dr * Real.sqrt m * (C_u * u ^ 2 + 1) := by ring
                      _ ≤ C_dr * Real.sqrt m * ((C_u + 1) * u ^ 2) :=
                          mul_le_mul_of_nonneg_left h1 (by positivity)
                      _ = C_dr * (C_u + 1) * u ^ 2 * Real.sqrt m := by ring
            have htri : |∑ i, Y i r| ≤ |∑ i, Δ i r| + |∑ i, (P g).condExp i (Y i) r| := by
              have heq : ∑ i, Y i r = ∑ i, Δ i r + ∑ i, (P g).condExp i (Y i) r := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by dsimp [Δ]; ring
              rw [heq]
              exact abs_add_le _ _
            have hcu_le : C_u * u * Real.sqrt m ≤ C_u * u ^ 2 * Real.sqrt m := by
              have hu_sq : u ≤ u ^ 2 := by nlinarith
              calc C_u * u * Real.sqrt m = C_u * Real.sqrt m * u := by ring
                _ ≤ C_u * Real.sqrt m * u ^ 2 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
                _ = C_u * u ^ 2 * Real.sqrt m := by ring
            dsimp only [Set.mem_setOf_eq] at hlt
            linarith
      have hY_bd : ∀ i r, |Y i r| ≤ 1 := fun i r => by
        dsimp [Y]
        have h1 := hXp0 i r; have h2 := hXn0 i r; have h3 := hXle i r
        rw [abs_le]; constructor <;> linarith
      have hΔ_bd : ∀ i r, |Δ i r| ≤ 2 := fun i r => by
        dsimp [Δ]
        have h1 := hY_bd i r
        have h2 : |(P g).condExp i (Y i) r| ≤ 1 :=
          (P g).abs_condExp_le (i := i) (hY_bd i) r
        have := abs_sub (Y i r) ((P g).condExp i (Y i) r)
        linarith
      have hΔ_var : ∀ i r, (P g).condExp i (fun r' => Δ i r' ^ 2) r ≤ V i r := fun i r => by
        refine ((P g).condExp_sq_centered_le i (Y i) r).trans ((P g).condExp_mono (fun r' => ?_) r)
        dsimp [Y]
        have h1 := hXp0 i r'; have h2 := hXn0 i r'; have h3 := hXle i r'
        have hsq : (X_pos i r' - X_neg i r') ^ 2 ≤ (X_pos i r' + X_neg i r') ^ 2 := by nlinarith
        nlinarith
      have hΔ_ad : ∀ i, Records.DependsUpTo i (Δ i) := fun i r r' hr => by
        have hY_eq : Y i r = Y i r' := by
          dsimp [Y]; rw [hXp_ad i r r' hr, hXn_ad i r r' hr]
        have hc_eq : (P g).condExp i (Y i) r = (P g).condExp i (Y i) r' :=
          (P g).dependsBefore_condExp i (Y i) r r' fun j hj => hr j (le_of_lt hj)
        dsimp [Δ]; rw [hY_eq, hc_eq]
      have hfree := (P g).freedman_final_of_le (Δ := Δ) (V := V) (R := 2)
        (C_u * u * Real.sqrt m) (C_u * u * T₀)
        hΔ_ad
        (fun i r => (P g).condExp_centered i (Y i) r)
        hΔ_bd hΔ_var (by positivity)
      have hfree_exp : -((C_u * u * Real.sqrt m) ^ 2) /
            (2 * (C_u * u * T₀ + 2 * (C_u * u * Real.sqrt m) / 3)) ≤ -(u * n / 102) := by
        rw [neg_div]
        refine neg_le_neg ?_
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 102) (by positivity)]
        rw [mul_pow, hsqT₀]
        calc u * n * (2 * (C_u * u * T₀ + 2 * (C_u * u * Real.sqrt m) / 3))
            ≤ u * n * (2 * (C_u * u * T₀ + 2 * (C_u * u * T₀) / 3)) := by
              gcongr
          _ = (10 / 3 : ℝ) * C_u * u ^ 2 * n * T₀ := by ring
          _ ≤ 102 * C_u ^ 2 * u ^ 2 * n * T₀ := by
              have h1 : (10 / 3 : ℝ) * C_u ≤ 102 * C_u ^ 2 := by nlinarith
              calc (10 / 3 : ℝ) * C_u * u ^ 2 * n * T₀
                  = ((10 / 3 : ℝ) * C_u) * (u ^ 2 * n * T₀) := by ring
                _ ≤ (102 * C_u ^ 2) * (u ^ 2 * n * T₀) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = 102 * C_u ^ 2 * u ^ 2 * n * T₀ := by ring
          _ = (C_u * u) ^ 2 * (n * T₀) * 102 := by ring
      have hmark : (P g).law.toOuterMeasure E_R ≤
          ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀) := by
        refine (MeasureTheory.measure_mono (fun r (hr : T₀ < ∑ i, R i g r) => hr.le)).trans ?_
        exact (P g).toOuterMeasure_le_ofReal_expect_div
          (fun r => Finset.sum_nonneg fun i _ => hR0 i g r) hT₀_pos
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans
          (add_le_add
            ((MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl hmark))
            (hfree.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfree_exp) (by norm_num))))))
    calc _ ≤ ((P g).law.toOuterMeasure E_ub + ENNReal.ofReal (Real.exp (-(u * n / 102)))) +
            ((P g).law.toOuterMeasure E_ub + ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀) +
              ENNReal.ofReal (2 * Real.exp (-(u * n / 102)))) := add_le_add hX1 hX2
      _ = _ := by ring
  have hmeas_R : Measurable fun g => ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀) := by
    refine Measurable.ennreal_ofReal (Measurable.div_const ?_ T₀)
    unfold Records.expect
    exact Finset.measurable_sum _ fun r _ =>
      (hP_meas r).mul (Finset.measurable_sum _ fun i _ => hR_meas i r)
  let E_ub_fn : (c × c → ℂ) → Set ((j : Fin L) → Rec j) := fun g =>
    {r | C_u * u * T₀ < ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r} ∩ G_dir
  have hub_int : ∫⁻ g, 2 * (P g).law.toOuterMeasure (E_ub_fn g) ∂supplyMeasure (c := c) (2 * m) ≤
      ENNReal.ofReal (4 * Real.exp (-(u * n / 102))) := by
    calc ∫⁻ g, 2 * (P g).law.toOuterMeasure (E_ub_fn g) ∂supplyMeasure (c := c) (2 * m)
        ≤ ∫⁻ _g, 2 * ENNReal.ofReal (2 * Real.exp (-(u * ((m : ℝ) / n ^ 2) / 102)))
            ∂supplyMeasure (c := c) (2 * m) :=
          lintegral_mono fun g => mul_le_mul_left' (hub g) 2
      _ = 2 * ENNReal.ofReal (2 * Real.exp (-(u * ((m : ℝ) / n ^ 2) / 102))) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (4 * Real.exp (-(u * ((m : ℝ) / n ^ 2) / 102))) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (4 * Real.exp (-(u * n / 102))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
  have hR_int : ∫⁻ g, ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀)
        ∂supplyMeasure (c := c) (2 * m) ≤
      ENNReal.ofReal (C_r * Real.exp (-(u * n / 102))) := by
    have hdiv : ∀ g, ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀) =
        ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r)) * ENNReal.ofReal T₀⁻¹ := fun g => by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul ((P g).expect_nonneg fun r => Finset.sum_nonneg fun i _ => hR0 i g r)]
    simp_rw [hdiv]
    rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by
      unfold Records.expect
      exact Finset.measurable_sum _ fun r _ => (hP_meas r).mul (Finset.measurable_sum _ fun i _ => hR_meas i r)))]
    calc _ ≤ ENNReal.ofReal (C_r * T₀ * Real.exp (-(u * n / 12))) * ENNReal.ofReal T₀⁻¹ :=
          mul_le_mul_right' hR_exp _
      _ = ENNReal.ofReal (C_r * Real.exp (-(u * n / 12))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hT₀_pos.ne']
      _ ≤ ENNReal.ofReal (C_r * Real.exp (-(u * n / 102))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) hCr)
  calc ∫⁻ g, ((P g).law.toOuterMeasure
          ({r | 2 * C_u * u * T₀ < ∑ i, (X_pos i r + X_neg i r)} ∩ G_dir) +
          (P g).law.toOuterMeasure
          ({r | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m <
            |∑ i, (X_pos i r - X_neg i r)|} ∩ G_dir))
          ∂supplyMeasure (c := c) (2 * m)
      ≤ ∫⁻ g, (2 * (P g).law.toOuterMeasure (E_ub_fn g) +
          ENNReal.ofReal (Real.exp (-(u * n / 102))) +
          ENNReal.ofReal (2 * Real.exp (-(u * n / 102))) +
          ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀))
          ∂supplyMeasure (c := c) (2 * m) := lintegral_mono hpt
    _ = (∫⁻ g, 2 * (P g).law.toOuterMeasure (E_ub_fn g) ∂supplyMeasure (c := c) (2 * m)) +
          ENNReal.ofReal (Real.exp (-(u * n / 102))) +
          ENNReal.ofReal (2 * Real.exp (-(u * n / 102))) +
          ∫⁻ g, ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r) / T₀)
            ∂supplyMeasure (c := c) (2 * m) := by
        rw [lintegral_add_right _ hmeas_R, lintegral_add_right _ measurable_const,
          lintegral_add_right _ measurable_const, lintegral_const, lintegral_const,
          measure_univ, mul_one, mul_one]
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(u * n / 102))) +
          ENNReal.ofReal (Real.exp (-(u * n / 102))) +
          ENNReal.ofReal (2 * Real.exp (-(u * n / 102))) +
          ENNReal.ofReal (C_r * Real.exp (-(u * n / 102))) :=
        add_le_add (add_le_add (add_le_add hub_int le_rfl) le_rfl) hR_int
    _ = ENNReal.ofReal ((7 + C_r) * Real.exp (-(u * n / 102))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- A directional record coupling witnessing the `u`-growing unsigned budget, `eq:reserve`
signed drift, reserve-excess bound, and two-list gamma coupling for `D_pos - D_neg` in direction
`z` (`[H26](4)–(6)`). -/
structure ReserveDirCoupling [Nonempty c] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D_pos D_neg : Ω → Matrix c c ℂ) (G : Set Ω) (m : ℕ) (u C_u C_dr C_r : ℝ)
    (z : EuclideanSpace ℂ c) where
  L : ℕ
  Rec : Fin L → Type
  [fintypeRec : ∀ j, Fintype (Rec j)]
  P : (c × c → ℂ) → Records L Rec
  G_dir : Set ((j : Fin L) → Rec j)
  X_pos : Fin L → ((j : Fin L) → Rec j) → ℝ
  X_neg : Fin L → ((j : Fin L) → Rec j) → ℝ
  R : Fin L → (c × c → ℂ) → ((j : Fin L) → Rec j) → ℝ
  hP_meas : ∀ r, Measurable fun g => (P g).mass r
  hXp_ad : ∀ i, Records.DependsUpTo i (X_pos i)
  hXn_ad : ∀ i, Records.DependsUpTo i (X_neg i)
  hXp0 : ∀ i r, 0 ≤ X_pos i r
  hXn0 : ∀ i r, 0 ≤ X_neg i r
  hXle : ∀ i r, X_pos i r + X_neg i r ≤ 1
  hub : ∀ g, (P g).law.toOuterMeasure
    ({r | C_u * u * ((m : ℝ) / Fintype.card c) <
        ∑ i, (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r} ∩ G_dir) ≤
    ENNReal.ofReal (2 * Real.exp (-(u * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) / 102)))
  hR0 : ∀ i g r, 0 ≤ R i g r
  hR_meas : ∀ i r, Measurable fun g => R i g r
  hdrift : ∀ i g r, |(P g).condExp i (fun r' => X_pos i r' - X_neg i r') r| ≤
    C_dr * (Fintype.card c : ℝ) *
      (u * (P g).condExp i (fun r' => X_pos i r' + X_neg i r') r + R i g r) / Real.sqrt m
  hR_exp : ∫⁻ g, ENNReal.ofReal ((P g).expect (fun r => ∑ i, R i g r))
      ∂supplyMeasure (c := c) (2 * m) ≤
    ENNReal.ofReal (C_r * ((m : ℝ) / Fintype.card c) *
      Real.exp (-(u * Fintype.card c / 12)))
  hcouple : μ.real ({ω | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m +
        2 * (C_u * u * Real.sqrt m) < |reQuad ((D_pos ω)ᵀ - (D_neg ω)ᵀ) z|} ∩ G) ≤
    (∫⁻ g, ((P g).law.toOuterMeasure
        ({r | 2 * C_u * u * ((m : ℝ) / Fintype.card c) <
            ∑ i, (X_pos i r + X_neg i r)} ∩ G_dir) +
        (P g).law.toOuterMeasure
        ({r | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m <
            |∑ i, (X_pos i r - X_neg i r)|} ∩ G_dir))
        ∂supplyMeasure (c := c) (2 * m)).toReal +
      4 * Real.exp
        (-(min ((C_u * u * Real.sqrt m) ^ 2 /
          ((Fintype.card c : ℝ) + 2 * C_u * u * ((m : ℝ) / Fintype.card c)))
          (C_u * u * Real.sqrt m) / 4))

attribute [instance] ReserveDirCoupling.fintypeRec

/-- **Operator-norm tail of the reserve-biased signed matrix (plan: `signed_reserve_norm`,
`[H26](6)`)**: on any finite measure space `(Ω, μ)` carrying Hermitian matrices `D_pos, D_neg`
whose directional marginals at every point `z ∈ sphereNet c` have a `ReserveDirCoupling`, for
`n³ ≤ m` and `u ≥ reserveU0 = 1020`,
`μ({‖(D_+ᵀ - D_-ᵀ)/n‖ > 2 (C_dr + 3)(C_u + 1) u² √m / n} ∩ G) ≤ (11 + C_r) exp(-u n / 204)`. -/
theorem signed_reserve_norm [Nonempty c] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {D_pos D_neg : Ω → Matrix c c ℂ}
    (hDp : ∀ ω, (D_pos ω).IsHermitian) (hDn : ∀ ω, (D_neg ω).IsHermitian) (G : Set Ω)
    {m : ℕ} (hm : Fintype.card c ^ 3 ≤ m)
    {u C_u C_dr C_r : ℝ} (hu : reserveU0 ≤ u) (hCu : 1 ≤ C_u) (hCdr : 0 ≤ C_dr) (hCr : 0 ≤ C_r)
    (hdir : ∀ z ∈ sphereNet c,
      Nonempty (ReserveDirCoupling (c := c) μ D_pos D_neg G m u C_u C_dr C_r z)) :
    μ.real ({ω | 2 * (C_dr + 3) * (C_u + 1) * u ^ 2 * (Real.sqrt m / Fintype.card c) <
        ‖(Fintype.card c : ℂ)⁻¹ • ((D_pos ω)ᵀ - (D_neg ω)ᵀ)‖} ∩ G) ≤
      (11 + C_r) * Real.exp (-(u * Fintype.card c / 204)) := by
  have hn_pos : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card c := by exact_mod_cast Fintype.card_pos
  have hm_ge_n3 : (Fintype.card c : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge_n3
  set n : ℝ := (Fintype.card c : ℝ)
  have hu1 : 1 ≤ u := le_trans (by norm_num [reserveU0]) hu
  have hsqrt_ge_n : n ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq hn_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hT₀_ge_sqrt : Real.sqrt m ≤ (m : ℝ) / n := by
    rw [le_div_iff₀ hn_pos]
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    nlinarith
  have hT₀_ge_n : n ≤ (m : ℝ) / n := hsqrt_ge_n.trans hT₀_ge_sqrt
  have hsqT₀ : (Real.sqrt m) ^ 2 = n * ((m : ℝ) / n) := by
    rw [Real.sq_sqrt hm_pos.le]
    field_simp [hn_pos.ne']
  let Y : Ω → Matrix c c ℂ := fun ω => (Fintype.card c : ℂ)⁻¹ • ((D_pos ω)ᵀ - (D_neg ω)ᵀ)
  have hYh : ∀ ω, (Y ω).IsHermitian := fun ω => by
    show (Y ω)ᴴ = Y ω
    ext i j
    have hp : (D_pos ω) j i = star ((D_pos ω) i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hDp ω).eq j) i).symm
    have hn' : (D_neg ω) j i = star ((D_neg ω) i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hDn ω).eq j) i).symm
    simp [Y, Matrix.conjTranspose_apply, Matrix.transpose_apply, hp, hn']
  set t : ℝ := 2 * (C_dr + 3) * (C_u + 1) * u ^ 2 * (Real.sqrt m / n)
  have ht0 : 0 ≤ t := by positivity
  rw [measureReal_def]
  calc (μ ({ω | t < ‖Y ω‖} ∩ G)).toReal
      ≤ (((sphereNet c).card : ℝ≥0∞) *
          ENNReal.ofReal ((11 + C_r) * Real.exp (-(u * n / 102)))).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) ?_
        calc μ ({ω | t < ‖Y ω‖} ∩ G)
            ≤ ∑ z ∈ sphereNet c, μ ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G) :=
              measure_lt_norm_le_sum μ Y hYh ht0 G
          _ ≤ ∑ _z ∈ sphereNet c, ENNReal.ofReal ((11 + C_r) * Real.exp (-(u * n / 102))) :=
              Finset.sum_le_sum fun z hz => by
                obtain ⟨coup⟩ := hdir z hz
                have hreY : ∀ ω, |reQuad (Y ω) z| =
                    |reQuad ((D_pos ω)ᵀ - (D_neg ω)ᵀ) z| / n := fun ω => by
                  dsimp [Y]
                  rw [show (Fintype.card c : ℂ)⁻¹ • ((D_pos ω)ᵀ - (D_neg ω)ᵀ) =
                    n⁻¹ • ((D_pos ω)ᵀ - (D_neg ω)ᵀ) by
                    rw [LAppReserveAux.real_smul_eq_complex_smul]; simp [n],
                    reQuad_smul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
                have hsub : {ω | t / 2 < |reQuad (Y ω) z|} ∩ G ⊆
                    {ω | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m +
                      2 * (C_u * u * Real.sqrt m) < |reQuad ((D_pos ω)ᵀ - (D_neg ω)ᵀ) z|} ∩ G := by
                  rintro ω ⟨hlt, hG⟩
                  refine ⟨?_, hG⟩
                  dsimp only [Set.mem_setOf_eq] at hlt
                  rw [hreY ω, lt_div_iff₀ hn_pos] at hlt
                  have ht_ge : (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m +
                      2 * (C_u * u * Real.sqrt m) ≤ (t / 2) * n := by
                    have htn : (t / 2) * n = (C_dr + 3) * (C_u + 1) * u ^ 2 * Real.sqrt m := by
                      dsimp [t]; field_simp [hn_pos.ne']
                    rw [htn]
                    have hu_sq : u ≤ u ^ 2 := by nlinarith
                    have h1 : C_u + C_dr * (C_u + 1) + 2 * C_u ≤ (C_dr + 3) * (C_u + 1) := by nlinarith
                    calc (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m +
                            2 * (C_u * u * Real.sqrt m)
                        ≤ (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m +
                            2 * (C_u * u ^ 2 * Real.sqrt m) := by gcongr
                      _ = (C_u + C_dr * (C_u + 1) + 2 * C_u) * (u ^ 2 * Real.sqrt m) := by ring
                      _ ≤ ((C_dr + 3) * (C_u + 1)) * (u ^ 2 * Real.sqrt m) := by gcongr
                      _ = (C_dr + 3) * (C_u + 1) * u ^ 2 * Real.sqrt m := by ring
                  exact lt_of_le_of_lt ht_ge hlt
                have hdc := directional_signed_count_tail hm hu1 hCu hCdr hCr coup.P coup.hP_meas
                  coup.G_dir coup.hXp_ad coup.hXn_ad coup.hXp0 coup.hXn0 coup.hXle coup.hub
                  coup.hR0 coup.hR_meas coup.hdrift coup.hR_exp
                have hgam : u * n / 12 ≤ min ((C_u * u * Real.sqrt m) ^ 2 /
                    (n + 2 * C_u * u * ((m : ℝ) / n))) (C_u * u * Real.sqrt m) / 4 := by
                  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
                  refine le_min ?_ ?_
                  · rw [le_div_iff₀ (by positivity), mul_pow, hsqT₀]
                    have hnt : n ≤ C_u * u * ((m : ℝ) / n) := by
                      calc n ≤ (m : ℝ) / n := hT₀_ge_n
                        _ = 1 * ((m : ℝ) / n) := by ring
                        _ ≤ (C_u * u) * ((m : ℝ) / n) :=
                            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
                        _ = C_u * u * ((m : ℝ) / n) := by ring
                    calc u * n / 12 * 4 * (n + 2 * C_u * u * ((m : ℝ) / n))
                        ≤ u * n / 12 * 4 * (3 * C_u * u * ((m : ℝ) / n)) := by
                          gcongr; linarith
                      _ = 1 * C_u * (u ^ 2 * n * ((m : ℝ) / n)) := by ring
                      _ ≤ C_u * C_u * (u ^ 2 * n * ((m : ℝ) / n)) :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCu (by positivity))
                            (by positivity)
                      _ = (C_u * u) ^ 2 * (n * ((m : ℝ) / n)) := by ring
                  · calc u * n / 12 * 4 = (1 / 3 : ℝ) * (1 * u * n) := by ring
                      _ ≤ 1 * (C_u * u * Real.sqrt m) := by gcongr; norm_num
                      _ = C_u * u * Real.sqrt m := by ring
                have hgam' : u * n / 102 ≤ min ((C_u * u * Real.sqrt m) ^ 2 /
                    (n + 2 * C_u * u * ((m : ℝ) / n))) (C_u * u * Real.sqrt m) / 4 := by
                  linarith [mul_nonneg (show 0 ≤ u by positivity) hn_pos.le]
                have hreal : μ.real ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G) ≤
                    (11 + C_r) * Real.exp (-(u * n / 102)) := by
                  calc μ.real ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G)
                      ≤ μ.real ({ω | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt m +
                          2 * (C_u * u * Real.sqrt m) < |reQuad ((D_pos ω)ᵀ - (D_neg ω)ᵀ) z|} ∩ G) :=
                        measureReal_mono hsub
                    _ ≤ (∫⁻ g, _ ∂supplyMeasure (c := c) (2 * m)).toReal +
                          4 * Real.exp (-(min _ _ / 4)) := coup.hcouple
                    _ ≤ (ENNReal.ofReal ((7 + C_r) * Real.exp (-(u * n / 102)))).toReal +
                          4 * Real.exp (-(u * n / 102)) :=
                        add_le_add (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdc)
                          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [n] at hgam' ⊢; linarith)) (by norm_num))
                    _ = (7 + C_r) * Real.exp (-(u * n / 102)) + 4 * Real.exp (-(u * n / 102)) := by
                        rw [ENNReal.toReal_ofReal (by positivity)]
                    _ = (11 + C_r) * Real.exp (-(u * n / 102)) := by ring
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
                exact ENNReal.ofReal_le_ofReal hreal
          _ = ((sphereNet c).card : ℝ≥0∞) *
                ENNReal.ofReal ((11 + C_r) * Real.exp (-(u * n / 102))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((sphereNet c).card : ℝ) * ((11 + C_r) * Real.exp (-(u * n / 102))) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    _ ≤ Real.exp (5 * n) * ((11 + C_r) * Real.exp (-(u * n / 102))) := by
        gcongr
        exact card_sphereNet_le_exp c
    _ = (11 + C_r) * Real.exp (5 * n - u * n / 102) := by
        rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ (11 + C_r) * Real.exp (-(u * n / 204)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hu0 : 1020 ≤ u := by simpa only [reserveU0] using hu
        nlinarith

/-- Specialization of `signed_reserve_norm` in terms of `b` where `m = b n²` and `n ≤ b`
(replacing `√m / n` by `√b`). -/
theorem signed_reserve_norm_b [Nonempty c] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {D_pos D_neg : Ω → Matrix c c ℂ}
    (hDp : ∀ ω, (D_pos ω).IsHermitian) (hDn : ∀ ω, (D_neg ω).IsHermitian) (G : Set Ω)
    {m : ℕ} {b : ℝ} (hnb : (Fintype.card c : ℝ) ≤ b)
    (hm : (m : ℝ) = b * (Fintype.card c : ℝ) ^ 2)
    {u C_u C_dr C_r : ℝ} (hu : reserveU0 ≤ u) (hCu : 1 ≤ C_u) (hCdr : 0 ≤ C_dr) (hCr : 0 ≤ C_r)
    (hdir : ∀ z ∈ sphereNet c,
      Nonempty (ReserveDirCoupling (c := c) μ D_pos D_neg G m u C_u C_dr C_r z)) :
    μ.real ({ω | 2 * (C_dr + 3) * (C_u + 1) * u ^ 2 * Real.sqrt b <
        ‖(Fintype.card c : ℂ)⁻¹ • ((D_pos ω)ᵀ - (D_neg ω)ᵀ)‖} ∩ G) ≤
      (11 + C_r) * Real.exp (-(u * Fintype.card c / 204)) := by
  have hn : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hb0 : 0 ≤ b := le_trans hn.le hnb
  have hm3 : Fintype.card c ^ 3 ≤ m := by
    have h1 : ((Fintype.card c ^ 3 : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_pow, hm, pow_succ']
      exact mul_le_mul_of_nonneg_right hnb (sq_nonneg _)
    exact_mod_cast h1
  have hsq : Real.sqrt m / Fintype.card c = Real.sqrt b := by
    rw [hm, Real.sqrt_mul hb0, Real.sqrt_sq hn.le, mul_div_cancel_right₀ _ hn.ne']
  simpa only [hsq] using signed_reserve_norm hDp hDn G hm3 hu hCu hCdr hCr hdir

/-! ### Product tail with `max(1, ‖M(g)‖)` and squared-tail integral (for `LAppDerivUV`, `[H27](a)`) -/

/-- **Product tail for `LAppDerivUV` (`sampling.tex`, `app:reserve`, `[H27](a)`)**: a union bound
(no independence needed) between `LAppGenerator.M_tail_div` (via `μ.map g = supplyMeasure (2m)`)
and `signed_reserve_norm` shows that `max(1, ‖M(g)‖) · Y_signed` exceeds `2 C_mat u³ (m / n²)` on
`G` with probability at most `(C_tail + 2) exp(-u n / 204)`. -/
theorem product_reserve_norm_tail [Nonempty c] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → (c × c → ℂ)} (hg : Measurable g)
    {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m)
    (hmap : μ.map g = supplyMeasure (c := c) (2 * m))
    {Y_signed : Ω → ℝ} {G : Set Ω} {u C_mat C_tail : ℝ}
    (hu : reserveU0 ≤ u) (hCm : 0 ≤ C_mat)
    (hY : μ.real ({ω | C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c) < Y_signed ω} ∩ G) ≤
      C_tail * Real.exp (-(u * Fintype.card c / 204))) :
    μ.real ({ω | 2 * C_mat * u ^ 3 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) <
        max 1 ‖supplyM (g ω)‖ * Y_signed ω} ∩ G) ≤
      (C_tail + 2) * Real.exp (-(u * Fintype.card c / 204)) := by
  have hn_pos : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr Fintype.card_pos
  have hu_gen : genU0 ≤ u := genU0_le_reserveU0.trans hu
  have hu0 : 0 ≤ u := le_trans (by norm_num [reserveU0]) hu
  have hsub : {ω | 2 * C_mat * u ^ 3 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) <
        max 1 ‖supplyM (g ω)‖ * Y_signed ω} ∩ G ⊆
      ({ω | C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c) < Y_signed ω} ∩ G) ∪
      {ω | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM (g ω)‖} := by
    rintro ω ⟨hlt, hG⟩
    by_cases hYω : C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c) < Y_signed ω
    · exact Or.inl ⟨hYω, hG⟩
    · refine Or.inr ?_
      by_contra hMω
      have hMle : ‖supplyM (g ω)‖ ≤ 2 * u * (Real.sqrt m / Fintype.card c) := not_lt.mp hMω
      have h1_le : 1 ≤ 2 * u * (Real.sqrt m / Fintype.card c) := by
        have hm_r : (Fintype.card c : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
        have hsq : 1 ≤ Real.sqrt m / Fintype.card c := by
          rw [le_div_iff₀ hn_pos, one_mul, ← Real.sqrt_sq hn_pos.le]
          exact Real.sqrt_le_sqrt hm_r
        have hu1 : 1 ≤ u := le_trans (by norm_num [reserveU0]) hu
        nlinarith
      have hmax : max 1 ‖supplyM (g ω)‖ ≤ 2 * u * (Real.sqrt m / Fintype.card c) := max_le h1_le hMle
      have hYle : Y_signed ω ≤ C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c) := not_lt.mp hYω
      have hprod : max 1 ‖supplyM (g ω)‖ * Y_signed ω ≤
          (2 * u * (Real.sqrt m / Fintype.card c)) *
            (C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c)) := by
        by_cases hYnn : 0 ≤ Y_signed ω
        · exact mul_le_mul hmax hYle hYnn (by positivity)
        · have h1 := mul_nonpos_of_nonneg_of_nonpos
            (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) ‖supplyM (g ω)‖))
            (not_le.mp hYnn).le
          exact h1.trans (by positivity)
      have heq : (2 * u * (Real.sqrt m / Fintype.card c)) *
            (C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c)) =
          2 * C_mat * u ^ 3 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) := by
        have hsq : (Real.sqrt m / Fintype.card c) ^ 2 = (m : ℝ) / (Fintype.card c : ℝ) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc _ = 2 * C_mat * u ^ 3 * (Real.sqrt m / Fintype.card c) ^ 2 := by ring
          _ = _ := by rw [hsq]
      dsimp only [Set.mem_setOf_eq] at hlt
      linarith
  have hM_tail : μ.real {ω | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM (g ω)‖} ≤
      2 * Real.exp (-(u * Fintype.card c / 204)) := by
    have hms : MeasurableSet {g₀ : c × c → ℂ | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM g₀‖} :=
      measurableSet_lt measurable_const continuous_norm_supplyM.measurable
    have heq : μ.real {ω | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM (g ω)‖} =
        (supplyMeasure (c := c) (2 * m)).real
          {g₀ | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM g₀‖} := by
      rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hg hms]
      rfl
    rw [heq]
    exact (M_tail_div hm hu_gen).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
  calc μ.real ({ω | 2 * C_mat * u ^ 3 * ((m : ℝ) / (Fintype.card c : ℝ) ^ 2) <
          max 1 ‖supplyM (g ω)‖ * Y_signed ω} ∩ G)
      ≤ μ.real (({ω | C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c) < Y_signed ω} ∩ G) ∪
          {ω | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM (g ω)‖}) :=
        measureReal_mono hsub
    _ ≤ μ.real ({ω | C_mat * u ^ 2 * (Real.sqrt m / Fintype.card c) < Y_signed ω} ∩ G) +
          μ.real {ω | 2 * u * (Real.sqrt m / Fintype.card c) < ‖supplyM (g ω)‖} :=
        measureReal_union_le _ _
    _ ≤ C_tail * Real.exp (-(u * Fintype.card c / 204)) +
          2 * Real.exp (-(u * Fintype.card c / 204)) := add_le_add hY hM_tail
    _ = (C_tail + 2) * Real.exp (-(u * Fintype.card c / 204)) := by ring

namespace LAppReserveAux

private theorem integral_pow5_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    IntegrableOn (fun u : ℝ => u ^ 5 * Real.exp (-(α * u))) (Set.Ioi u₀) volume ∧
      ∫ u in Set.Ioi u₀, u ^ 5 * Real.exp (-(α * u)) =
        (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
          60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6) * Real.exp (-(α * u₀)) := by
  let P : ℝ → ℝ := fun u =>
    u ^ 5 / α + 5 * u ^ 4 / α ^ 2 + 20 * u ^ 3 / α ^ 3 +
      60 * u ^ 2 / α ^ 4 + 120 * u / α ^ 5 + 120 / α ^ 6
  let G : ℝ → ℝ := fun u => -(P u * Real.exp (-(α * u)))
  have hderiv : ∀ u ∈ Set.Ici u₀, HasDerivAt G (u ^ 5 * Real.exp (-(α * u))) u := by
    intro u _
    have hP : HasDerivAt P
        (5 * u ^ 4 / α + 20 * u ^ 3 / α ^ 2 + 60 * u ^ 2 / α ^ 3 +
          120 * u / α ^ 4 + 120 / α ^ 5) u := by
      have h5 := (hasDerivAt_pow 5 u).div_const α
      have h4 := ((hasDerivAt_pow 4 u).const_mul 5).div_const (α ^ 2)
      have h3 := ((hasDerivAt_pow 3 u).const_mul 20).div_const (α ^ 3)
      have h2 := ((hasDerivAt_pow 2 u).const_mul 60).div_const (α ^ 4)
      have h1 := ((hasDerivAt_id u).const_mul 120).div_const (α ^ 5)
      have h0 := hasDerivAt_const u (120 / α ^ 6)
      refine (((((h5.add h4).add h3).add h2).add h1).add h0).congr_deriv ?_
      ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(α * x))) (-α * Real.exp (-(α * u))) u := by
      have hl : HasDerivAt (fun x : ℝ => -(α * x)) (-α) u := by
        simpa only [mul_one] using ((hasDerivAt_id u).const_mul α).neg
      exact hl.exp.congr_deriv (by ring)
    refine ((hP.mul he).neg).congr_deriv ?_
    dsimp [P]
    field_simp [hα.ne']
    ring
  have hnn : ∀ u ∈ Set.Ioi u₀, 0 ≤ u ^ 5 * Real.exp (-(α * u)) := fun u hu =>
    mul_nonneg (pow_nonneg (hu₀.trans hu.out.le) 5) (Real.exp_pos _).le
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun u : ℝ => α * u) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hα
    have hterm : ∀ (j : ℕ) (c : ℝ),
        Filter.Tendsto (fun u : ℝ => c * u ^ j * Real.exp (-(α * u))) Filter.atTop (nhds 0) := by
      intro j c
      have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hmul
      have hsc := hpow.const_mul (c / α ^ j)
      rw [mul_zero] at hsc
      refine hsc.congr fun u => ?_
      dsimp only [Function.comp_apply]
      rw [mul_pow]
      field_simp [hα.ne']
    have hsum := (((((hterm 5 (1 / α)).add (hterm 4 (5 / α ^ 2))).add
      (hterm 3 (20 / α ^ 3))).add (hterm 2 (60 / α ^ 4))).add
      (hterm 1 (120 / α ^ 5))).add (hterm 0 (120 / α ^ 6))
    have hneg := hsum.neg
    simp only [add_zero, neg_zero] at hneg
    refine hneg.congr fun u => ?_
    dsimp [G, P]
    simp only [pow_zero, pow_one]
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  dsimp [G, P] at h
  simpa only [sub_neg_eq_add, zero_add] using h

private theorem lintegral_pow6_sub_pos_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z) (hZnn : ∀ ω, 0 ≤ Z ω)
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    ∫⁻ ω, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) ∂μ =
      ∫⁻ u in Set.Ioi u₀, ENNReal.ofReal (6 * u ^ 5) * μ {ω | u ^ 3 < Z ω} := by
  have hS_meas : MeasurableSet {p : Ω × ℝ | p.2 ^ 3 < Z p.1} :=
    measurableSet_lt (measurable_snd.pow_const 3) (hZm.comp measurable_fst)
  have hF_meas : Measurable fun p : Ω × ℝ =>
      Set.indicator {q : Ω × ℝ | q.2 ^ 3 < Z q.1} (fun q => ENNReal.ofReal (6 * q.2 ^ 5)) p :=
    (measurable_const.mul (measurable_snd.pow_const 5)).ennreal_ofReal.indicator hS_meas
  have hpt : ∀ ω : Ω, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) =
      ∫⁻ u in Set.Ioi u₀,
        Set.indicator {q : Ω × ℝ | q.2 ^ 3 < Z q.1} (fun q => ENNReal.ofReal (6 * q.2 ^ 5)) (ω, u) := by
    intro ω
    by_cases hgt : u₀ ^ 3 < Z ω
    · let r : ℝ := (Z ω) ^ ((1 : ℝ) / 3)
      have hZpos : 0 < Z ω := lt_of_le_of_lt (pow_nonneg hu₀ 3) hgt
      have hr3 : r ^ 3 = Z ω := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
        norm_num
      have hr6 : r ^ 6 = Z ω ^ 2 := by
        calc r ^ 6 = (r ^ 3) ^ 2 := by ring
          _ = Z ω ^ 2 := by rw [hr3]
      have hu0_lt_r : u₀ < r := by
        by_contra hc
        have hle : r ≤ u₀ := not_lt.mp hc
        have hr0 : 0 ≤ r := Real.rpow_nonneg hZpos.le _
        have : r ^ 3 ≤ u₀ ^ 3 := pow_le_pow_left₀ hr0 hle 3
        linarith
      have hlt_iff : ∀ u : ℝ, 0 ≤ u → (u ^ 3 < Z ω ↔ u < r) := fun u hu => by
        rw [← hr3]
        exact ⟨fun h => lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hZpos.le _) h,
          fun h => pow_lt_pow_left₀ h hu (by norm_num)⟩
      have hind_eq : ∀ u ∈ Set.Ioi u₀,
          Set.indicator {q : Ω × ℝ | q.2 ^ 3 < Z q.1} (fun q => ENNReal.ofReal (6 * q.2 ^ 5)) (ω, u) =
            Set.indicator (Set.Ioo u₀ r) (fun x => ENNReal.ofReal (6 * x ^ 5)) u := by
        intro u hu
        have hu0 : 0 ≤ u := hu₀.trans hu.out.le
        by_cases hur : u < r
        · rw [Set.indicator_of_mem (show (ω, u) ∈ {q : Ω × ℝ | q.2 ^ 3 < Z q.1} from (hlt_iff u hu0).mpr hur),
            Set.indicator_of_mem (show u ∈ Set.Ioo u₀ r from ⟨hu, hur⟩)]
        · rw [Set.indicator_of_notMem (show (ω, u) ∉ {q : Ω × ℝ | q.2 ^ 3 < Z q.1} from mt (hlt_iff u hu0).mp hur),
            Set.indicator_of_notMem (show u ∉ Set.Ioo u₀ r from fun h => hur h.2)]
      have hint_u : IntegrableOn (fun x : ℝ => 6 * x ^ 5) (Set.Ioc u₀ r) volume :=
        (continuous_const.mul (continuous_pow 5)).integrableOn_Ioc
      have hval : ∫ x in u₀..r, 6 * x ^ 5 = r ^ 6 - u₀ ^ 6 := by
        have hd : ∀ x ∈ Set.uIcc u₀ r, HasDerivAt (fun x : ℝ => x ^ 6) (6 * x ^ 5) x := fun x _ => by
          simpa using hasDerivAt_pow 6 x
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (continuous_pow 5)).intervalIntegrable u₀ r)
      have hdiff_nn : 0 ≤ Z ω ^ 2 - u₀ ^ 6 := by
        rw [← hr6]
        linarith [pow_le_pow_left₀ hu₀ hu0_lt_r.le 6]
      rw [max_eq_left hdiff_nn, setLIntegral_congr_fun measurableSet_Ioi hind_eq,
        setLIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left (fun x hx => hx.1),
        setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_u
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
            mul_nonneg (by norm_num) (pow_nonneg (hu₀.trans hx.1.le) 5)),
        ← intervalIntegral.integral_of_le hu0_lt_r.le, hval, hr6]
    · have hle : Z ω ≤ u₀ ^ 3 := not_lt.mp hgt
      have hdiff_np : Z ω ^ 2 - u₀ ^ 6 ≤ 0 := by
        have h1 : Z ω ^ 2 ≤ (u₀ ^ 3) ^ 2 := pow_le_pow_left₀ (hZnn ω) hle 2
        linarith [show (u₀ ^ 3) ^ 2 = u₀ ^ 6 by ring]
      have hmeas_u : Measurable fun u : ℝ =>
          Set.indicator {q : Ω × ℝ | q.2 ^ 3 < Z q.1} (fun q => ENNReal.ofReal (6 * q.2 ^ 5)) (ω, u) :=
        hF_meas.comp (measurable_const.prodMk measurable_id)
      rw [max_eq_right hdiff_np, ENNReal.ofReal_zero]
      symm
      rw [setLIntegral_eq_zero_iff measurableSet_Ioi hmeas_u]
      refine ae_of_all _ fun u hu => ?_
      have hnot : ¬ u ^ 3 < Z ω := by
        have : u₀ ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu.out hu₀ (by norm_num)
        linarith
      exact Set.indicator_of_notMem (show (ω, u) ∉ {q : Ω × ℝ | q.2 ^ 3 < Z q.1} from hnot) _
  simp_rw [hpt]
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hSu : MeasurableSet {ω : Ω | u ^ 3 < Z ω} := measurableSet_lt measurable_const hZm
  have heq : (fun ω => Set.indicator {q : Ω × ℝ | q.2 ^ 3 < Z q.1}
        (fun q => ENNReal.ofReal (6 * q.2 ^ 5)) (ω, u)) =
      Set.indicator {ω : Ω | u ^ 3 < Z ω} (fun _ => ENNReal.ofReal (6 * u ^ 5)) := by
    funext ω
    by_cases hm : u ^ 3 < Z ω
    · rw [Set.indicator_of_mem (show (ω, u) ∈ {q : Ω × ℝ | q.2 ^ 3 < Z q.1} from hm),
        Set.indicator_of_mem (show ω ∈ {ω : Ω | u ^ 3 < Z ω} from hm)]
    · rw [Set.indicator_of_notMem (show (ω, u) ∉ {q : Ω × ℝ | q.2 ^ 3 < Z q.1} from hm),
        Set.indicator_of_notMem (show ω ∉ {ω : Ω | u ^ 3 < Z ω} from hm)]
  rw [heq, lintegral_indicator_const hSu]

private theorem lintegral_sq_product_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {G : Set Ω} (hG : MeasurableSet G)
    {n : ℕ} (hn : 1 ≤ n) {A b C_tail : ℝ} (hA : 0 < A) (hb : 0 < b) (hC : 0 ≤ C_tail)
    (htail : ∀ u : ℝ, reserveU0 ≤ u →
      μ.real ({ω | A * u ^ 3 * b < Y ω} ∩ G) ≤ C_tail * Real.exp (-(u * n / 204))) :
    ∫⁻ ω in {ω | A * reserveU0 ^ 3 * b < Y ω} ∩ G, ENNReal.ofReal (Y ω ^ 2) ∂μ ≤
      ENNReal.ofReal (7 * C_tail * reserveU0 ^ 6 * A ^ 2 * b ^ 2 * Real.exp (-(5 * n))) := by
  set u₀ : ℝ := reserveU0
  have hu₀_eq : u₀ = 1020 := rfl
  have hu₀_pos : 0 < u₀ := by norm_num [hu₀_eq]
  have hAb_pos : 0 < A * b := mul_pos hA hb
  let Z : Ω → ℝ := fun ω => max (Y ω / (A * b)) 0
  have hZm : Measurable Z := (hY.div_const (A * b)).max measurable_const
  have hZnn : ∀ ω, 0 ≤ Z ω := fun _ => le_max_right _ _
  let S : Set Ω := {ω | A * u₀ ^ 3 * b < Y ω} ∩ G
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const hY).inter hG
  have hZ_gt_iff : ∀ u : ℝ, 0 ≤ u → ∀ ω : Ω, u ^ 3 < Z ω ↔ A * u ^ 3 * b < Y ω := by
    intro u hu ω
    dsimp [Z]
    constructor
    · intro h
      have hpos : 0 < Y ω / (A * b) := by
        rcases lt_max_iff.mp h with h1 | h2
        · exact lt_of_le_of_lt (pow_nonneg hu 3) h1
        · linarith [pow_nonneg hu 3]
      rw [max_eq_left hpos.le, lt_div_iff₀ hAb_pos] at h
      linarith
    · intro h
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rw [lt_div_iff₀ hAb_pos]
      linarith
  have hpt : ∀ ω ∈ S, ENNReal.ofReal (Y ω ^ 2) =
      ENNReal.ofReal ((A * b) ^ 2) *
        (ENNReal.ofReal (u₀ ^ 6) + ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0)) := by
    intro ω hω
    have hgt : u₀ ^ 3 < Z ω := (hZ_gt_iff u₀ hu₀_pos.le ω).mpr hω.1
    have hYpos : 0 < Y ω := lt_trans (by positivity) hω.1
    have hZeq : Z ω = Y ω / (A * b) := max_eq_left (div_nonneg hYpos.le hAb_pos.le)
    have hdiff_nn : 0 ≤ Z ω ^ 2 - u₀ ^ 6 := by
      have : (u₀ ^ 3) ^ 2 ≤ Z ω ^ 2 := pow_le_pow_left₀ (pow_nonneg hu₀_pos.le 3) hgt.le 2
      linarith [show (u₀ ^ 3) ^ 2 = u₀ ^ 6 by ring]
    rw [max_eq_left hdiff_nn, ← ENNReal.ofReal_add (pow_nonneg hu₀_pos.le 6) hdiff_nn,
      add_sub_cancel, ← ENNReal.ofReal_mul (sq_nonneg _), hZeq, div_pow]
    congr 1
    field_simp [hAb_pos.ne']
  have hsplit : ∫⁻ ω in S, ENNReal.ofReal (Y ω ^ 2) ∂μ =
      ENNReal.ofReal ((A * b) ^ 2) *
        (ENNReal.ofReal (u₀ ^ 6) * μ S +
          ∫⁻ ω in G, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) ∂μ) := by
    rw [setLIntegral_congr_fun hS_meas hpt, lintegral_const_mul _
      (measurable_const.add (((hZm.pow_const 2).sub measurable_const).max measurable_const).ennreal_ofReal),
      lintegral_add_left measurable_const, setLIntegral_const]
    congr 2
    have hzero : ∫⁻ ω in G, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) ∂μ =
        ∫⁻ ω in S, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) ∂μ := by
      rw [← lintegral_indicator hG, ← lintegral_indicator hS_meas]
      refine lintegral_congr fun ω => ?_
      by_cases hGω : ω ∈ G
      · by_cases hYω : A * u₀ ^ 3 * b < Y ω
        · rw [Set.indicator_of_mem hGω, Set.indicator_of_mem (show ω ∈ S from ⟨hYω, hGω⟩)]
        · have hle : Z ω ≤ u₀ ^ 3 := not_lt.mp (mt (hZ_gt_iff u₀ hu₀_pos.le ω).mp hYω)
          have hnp : Z ω ^ 2 - u₀ ^ 6 ≤ 0 := by
            have := pow_le_pow_left₀ (hZnn ω) hle 2
            linarith [show (u₀ ^ 3) ^ 2 = u₀ ^ 6 by ring]
          rw [Set.indicator_of_mem hGω, Set.indicator_of_notMem (show ω ∉ S from fun h => hYω h.1),
            max_eq_right hnp, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hGω, Set.indicator_of_notMem (show ω ∉ S from fun h => hGω h.2)]
    exact hzero.symm
  set α : ℝ := (n : ℝ) / 204
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := by positivity
  have hαu₀ : α * u₀ = 5 * n := by dsimp [α]; rw [hu₀_eq]; ring
  have htail_u0 : μ S ≤ ENNReal.ofReal (C_tail * Real.exp (-(5 * n))) := by
    have h := htail u₀ le_rfl
    rw [measureReal_def, show u₀ * (n : ℝ) / 204 = 5 * n by rw [hu₀_eq]; ring] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
    exact ENNReal.ofReal_le_ofReal h
  have hlc : ∫⁻ ω in G, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) ∂μ ≤
      ENNReal.ofReal (6 * C_tail *
        (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
          60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6) *
        Real.exp (-(5 * n))) := by
    haveI : IsFiniteMeasure (μ.restrict G) := inferInstance
    rw [lintegral_pow6_sub_pos_eq (μ.restrict G) Z hZm hZnn hu₀_pos.le]
    obtain ⟨hint5, hval5⟩ := integral_pow5_exp_neg_mul_Ioi hα_pos hu₀_pos.le
    have hscale : ∫⁻ u in Set.Ioi u₀, ENNReal.ofReal (6 * C_tail * (u ^ 5 * Real.exp (-(α * u)))) =
        ENNReal.ofReal (6 * C_tail *
          (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
            60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6) *
          Real.exp (-(5 * n))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint5.const_mul (6 * C_tail))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
          mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (hu₀_pos.le.trans hu.out.le) 5) (Real.exp_pos _).le)),
        integral_const_mul, hval5, hαu₀]
      congr 1; ring
    rw [← hscale]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu => ?_)
    have hu_ge : u₀ ≤ u := hu.out.le
    have hu_pos : 0 ≤ u := hu₀_pos.le.trans hu_ge
    have hmeas_eq : (μ.restrict G) {ω | u ^ 3 < Z ω} = μ ({ω | A * u ^ 3 * b < Y ω} ∩ G) := by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hZm)]
      congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hZ_gt_iff u hu_pos ω]
    rw [hmeas_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pow_nonneg hu_pos 5))]
    refine ENNReal.ofReal_le_ofReal ?_
    have htu := htail u hu_ge
    rw [measureReal_def, show u * (n : ℝ) / 204 = α * u by dsimp [α]; ring] at htu
    calc 6 * u ^ 5 * (μ ({ω | A * u ^ 3 * b < Y ω} ∩ G)).toReal
        ≤ 6 * u ^ 5 * (C_tail * Real.exp (-(α * u))) :=
          mul_le_mul_of_nonneg_left htu (by positivity)
      _ = 6 * C_tail * (u ^ 5 * Real.exp (-(α * u))) := by ring
  have hpoly_le : 6 * (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
        60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6) ≤ 6 * u₀ ^ 6 := by
    set x : ℝ := α * u₀
    have hx : 5 ≤ x := by rw [hαu₀]; linarith
    have hx_pos : 0 < x := by linarith
    have hrel : u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
          60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6 =
        u₀ ^ 6 * (1 / x + 5 / x ^ 2 + 20 / x ^ 3 + 60 / x ^ 4 + 120 / x ^ 5 + 120 / x ^ 6) := by
      dsimp [x]
      field_simp [hα_pos.ne', hu₀_pos.ne']
    rw [hrel]
    have hfrac : 1 / x + 5 / x ^ 2 + 20 / x ^ 3 + 60 / x ^ 4 + 120 / x ^ 5 + 120 / x ^ 6 ≤ 1 := by
      have h1 : 1 / x ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
      have h2 : 5 / x ^ 2 ≤ 5 / 5 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 2)
      have h3 : 20 / x ^ 3 ≤ 20 / 5 ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 3)
      have h4 : 60 / x ^ 4 ≤ 60 / 5 ^ 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 4)
      have h5 : 120 / x ^ 5 ≤ 120 / 5 ^ 5 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 5)
      have h6 : 120 / x ^ 6 ≤ 120 / 5 ^ 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
      norm_num [one_div] at h1 h2 h3 h4 h5 h6 ⊢
      linarith
    nlinarith [pow_pos hu₀_pos 6]
  rw [hsplit]
  calc ENNReal.ofReal ((A * b) ^ 2) *
          (ENNReal.ofReal (u₀ ^ 6) * μ S +
            ∫⁻ ω in G, ENNReal.ofReal (max (Z ω ^ 2 - u₀ ^ 6) 0) ∂μ)
      ≤ ENNReal.ofReal ((A * b) ^ 2) *
          (ENNReal.ofReal (u₀ ^ 6) * ENNReal.ofReal (C_tail * Real.exp (-(5 * n))) +
            ENNReal.ofReal (6 * C_tail *
              (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
                60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6) *
              Real.exp (-(5 * n)))) := by
        gcongr
    _ = ENNReal.ofReal ((A * b) ^ 2 *
          (C_tail * u₀ ^ 6 + C_tail * (6 * (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 + 20 * u₀ ^ 3 / α ^ 3 +
            60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6))) *
          Real.exp (-(5 * n))) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hu₀_pos.le 6),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (7 * C_tail * u₀ ^ 6 * A ^ 2 * b ^ 2 * Real.exp (-(5 * n))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : C_tail * u₀ ^ 6 + C_tail * (6 * (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 +
            20 * u₀ ^ 3 / α ^ 3 + 60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6)) ≤
            7 * C_tail * u₀ ^ 6 := by nlinarith
        calc (A * b) ^ 2 * (C_tail * u₀ ^ 6 + C_tail * (6 * (u₀ ^ 5 / α + 5 * u₀ ^ 4 / α ^ 2 +
                20 * u₀ ^ 3 / α ^ 3 + 60 * u₀ ^ 2 / α ^ 4 + 120 * u₀ / α ^ 5 + 120 / α ^ 6))) *
              Real.exp (-(5 * n))
            ≤ (A * b) ^ 2 * (7 * C_tail * u₀ ^ 6) * Real.exp (-(5 * n)) := by gcongr
          _ = 7 * C_tail * u₀ ^ 6 * A ^ 2 * b ^ 2 * Real.exp (-(5 * n)) := by ring

end LAppReserveAux

/-- Integrability of `Y²` on the tail `{A u₀³ b < Y} ∩ G` under the `exp(-u n / 204)` tail bound. -/
theorem integrableOn_sq_product_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {G : Set Ω} (hG : MeasurableSet G)
    {n : ℕ} (hn : 1 ≤ n) {A b C_tail : ℝ} (hA : 0 < A) (hb : 0 < b) (hC : 0 ≤ C_tail)
    (htail : ∀ u : ℝ, reserveU0 ≤ u →
      μ.real ({ω | A * u ^ 3 * b < Y ω} ∩ G) ≤ C_tail * Real.exp (-(u * n / 204))) :
    IntegrableOn (fun ω => Y ω ^ 2) ({ω | A * reserveU0 ^ 3 * b < Y ω} ∩ G) μ := by
  refine ⟨(hY.pow_const 2).aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ ω, ‖Y ω ^ 2‖ₑ = ENNReal.ofReal (Y ω ^ 2) := fun ω => Real.enorm_eq_ofReal (sq_nonneg _)
  simp_rw [heq]
  exact lt_of_le_of_lt (LAppReserveAux.lintegral_sq_product_tail_le hY hG hn hA hb hC htail)
    ENNReal.ofReal_lt_top

/-- **Squared tail integral (`sampling.tex`, `app:reserve`, `[H27](a)`)**: integrating `Y²` over
`{A reserveU0³ b < Y} ∩ G` by layer cake gives `O(A² b² exp(-5 n))` per `t`. -/
theorem integral_sq_product_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {G : Set Ω} (hG : MeasurableSet G)
    {n : ℕ} (hn : 1 ≤ n) {A b C_tail : ℝ} (hA : 0 < A) (hb : 0 < b) (hC : 0 ≤ C_tail)
    (htail : ∀ u : ℝ, reserveU0 ≤ u →
      μ.real ({ω | A * u ^ 3 * b < Y ω} ∩ G) ≤ C_tail * Real.exp (-(u * n / 204))) :
    ∫ ω in {ω | A * reserveU0 ^ 3 * b < Y ω} ∩ G, Y ω ^ 2 ∂μ ≤
      7 * C_tail * reserveU0 ^ 6 * A ^ 2 * b ^ 2 * Real.exp (-(5 * n)) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    (hY.pow_const 2).aestronglyMeasurable.restrict]
  calc (∫⁻ ω in {ω | A * reserveU0 ^ 3 * b < Y ω} ∩ G, ENNReal.ofReal (Y ω ^ 2) ∂μ).toReal
      ≤ (ENNReal.ofReal (7 * C_tail * reserveU0 ^ 6 * A ^ 2 * b ^ 2 * Real.exp (-(5 * n)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (LAppReserveAux.lintegral_sq_product_tail_le hY hG hn hA hb hC htail)
    _ = 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * b ^ 2 * Real.exp (-(5 * n)) :=
        ENNReal.toReal_ofReal (by positivity)

end SignedReserve

end

end Indefinite.LApp
