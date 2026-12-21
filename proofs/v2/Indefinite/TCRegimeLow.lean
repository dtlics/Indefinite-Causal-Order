import Indefinite.TCInterfaces
import Indefinite.LCScore
import Indefinite.LAppChernoff

/-!
# Regime 1 (low range): no flips, `Σ` insertion, activation coins, and lower bounds (`TCRegimeLow`)

Tier C shared module, wave 4 (master plan Tier C outline, Part 5.1, row `TCRegimeLow`).
Imports the Tier C modules `TCInterfaces`, `LCScore` and `LAppChernoff` only.  Merges LC's
`LCRegime1` (equal budgets, Lemma 4) and LApp's `LAppRegimeLow` (two lists, Theorem 6) in the
unified two-list form (master plan R5).

**Paper.**
* Appendix B (`sections/force.tex`, `sec:both`, last paragraph after Lemma `lem:locations`):
  "There are no flips, so `‖(Σ - I) w_second‖₂ ≤ 2 √ε`.  Inserting `Σ` therefore changes the mean
  by `O(√(bε))`, a small fraction of `p` when `b³ ε` is sufficiently small.  Dividing the test by
  `p` gives constant mean and cost `O(√b / p) = O(b^{3/2})`."  This verifies Lemma 4
  (`lem:backward`) and `eq:goallb` in the low range `1 ≤ b ≤ α n`.
* Appendix F (`sections/unequal.tex`, `app:separate`, "When the longer list can be shortened"):
  for `β ≤ α n / 2` and `β b ≤ N`, put `c = min(b, α n / 2)` and activate box `B` independently
  with probability `r = c / b` at each call; strings with more than `3 c N / 2` active calls have
  exponentially small mass `≤ e^{-c N / 12}` by Chernoff; Lemma 9′ gives `π_x ≲ √(y ε)`, hence
  `ε ≳ r² / (x² y) ≥ r² / (β c²) = 1 / (β b²)`.

**Plan.**  Tier C outline Part 3.3, Part 3.5 (`Lemma9TwoList`, `Lemma9Statement`),
Part 4 resolution R5, Part 5.1 row `TCRegimeLow`, Part 6 row X4, and Part 7 issues P24 (FL-25,
FL-31) and P31 (FL-22, FL-39).  Source plans: lower-bound outline C32 and §5.4 `LCRegime1`
(`no_flips`, `sigma_insert`, `regime1`, `regime1_instance`); lower-bound appendix outline `[L27]`,
`[S4]` and §5.3 `LAppRegimeLow` (`regime_low`, activation coins).

## Consumers

* `LAppSeparateLarge` (`SeparateLargeStatement`, `[S3]`–`[S6]`): calls `regime_low h9` to obtain
  `(cs, c_low, n_low)` and the two-list bound `c_low / (LP.β * LP.b ^ 2) ≤ ε` for
  `LP = Sep.lowParams cs k hMAB h1` (`LAppParamsSep`).
* `LCLemma4` (`lemma4` and `goallb`, LC C15–C16): calls `regime1_instance h9` (for Lemma 4's
  `CenteredTestInstance` with constant mean `≥ κ₁` and norms `≤ C₁ b^{3/2}`) and `regime1 h9`
  (for `c₁ ≤ b³ ε` in `1 ≤ b ≤ α n`), or the `_of_twoList` wrappers.

## Contents

* **No flips (C32.2, FL-25):** `no_flips_sq`, `no_flips` (`‖(Σ - 1) w_π(θ)‖ ≤ 2 √ε` pointwise,
  Euclidean norm) and `no_flips_L2`, for arbitrary two-list parameters `pA, ηA, pB, ηB, r ∈ [0, 1]`
  and hidden-row index `κ`.
* **Inserting `Σ` (C32.3, FL-31):** `sigma_insert` (`|T.signedMean - T.mean| ≤ 2 √ε T.normM`),
  `mean_le_four_sqrt` (`|T.mean| ≤ 4 √ε (T.normM + T.normD)` via eq. `(backward)`), and
  `scaled_instance_of_lowTest2` (dividing a `LowTest2` by `μ` to get a `CenteredTestInstance`).
* **Activation coins (`[S4]`, FL-22, FL-39):** `isActiveBLabel`, `actString`, `activeCountB`,
  `card_slotsB_eq_countB`, `activation_tail` (Chernoff tail `≤ exp(-c N / 12)` for `≥ 3 c N / 2`
  active `B` calls via `LApp.bernoulli_mul_tail`), `activation_string_mass` (the recorded
  activation string in `LC.final` has exact product `Bernoulli(r)` distribution), and
  `activation_excess_mass_le` (mass of `LC.final` on strings with `≥ 3 c N / 2` active `B` calls
  is at most `exp(-c N / 12) ‖ψ‖²`).
* **Two-list low-range bound (`[L27]`, `[S4]`):** `pi_le_of_lowTest2` and **`regime_low`**
  (`Lemma9TwoList → ∃ cs c_low n_low, … c_low / (LP.β * LP.b ^ 2) ≤ ε`).
* **Equal-budget low-range bound and Lemma 4 instance (C32):** **`regime1_instance`**,
  **`regime1`**, and the one-line two-list wrappers `regime1_instance_of_twoList`,
  `regime1_of_twoList`.

## Proof routes

The following 8 results give the main steps.

1. `no_flips_sq`: apply `LC.minus_part_le_gen` with `ι = LC.refEmb S`, `hA = LC.boxA1_iso`,
   `hB = LC.boxB1_iso`, `hψ = LC.basisInput_norm S π`, `C = lowCorr S π θ` (definitionally
   `LC.corr1 S π θ`), `XX = LC.parityZ S` (`LC.parityZ_isHermitian`, `LC.parityZ_mul_self`),
   `hC = lowCorr_mem_unitaryGroup S π θ`, and `hid = LC.ideal1_parityZ_trace_corr S hpA hηA hpB
   hηB hr π θ (lowCorr_mem_unitaryGroup S π θ) (lowCorr_mul_parityZ S π θ)`.  This gives
   `∑ ω, ‖(((2⁻¹ : ℂ) • (1 - Σ_op)) *ᵥ w) ω‖² ≤ ε`.  Since `Σ_op - 1 = (-2 : ℂ) • ((2⁻¹ : ℂ) •
   (1 - Σ_op))` (`Matrix.smul_mulVec`, `Pi.smul_apply`, `norm_mul`, `‖(-2 : ℂ)‖ ^ 2 = 4`),
   multiplying by `4` yields `≤ 4 * ε`.
2. `sigma_insert`: both integrands of `T.signedMean` and `T.mean` are continuous on the compact
   space `LC.Theta1 k (Dat k)` (`T.continuous_w`, `T.continuous_Mtest`), hence integrable
   (`LC.integrable_compact_of_continuous`).  Combine with `MeasureTheory.integral_sub`.
   Pointwise, `Σ_op := LC.outRefOp P _ _ (LC.parityZ S)` is Hermitian (`LC.outRefOp_conjTranspose`,
   `LC.parityZ_isHermitian S`), so `star (T.w θ) ⬝ᵥ ((Σ_op * T.Mtest θ) *ᵥ T.w θ) -
   star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) = star ((Σ_op - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)`.
   Apply `MeasureTheory.abs_integral_le_integral_abs`, `Complex.abs_re_le_norm`,
   `LC.LCResponseAux.norm_star_dotProduct_le`, `no_flips` (noting `T.w θ = LC.corr1W …` by `rfl`),
   `MeasureTheory.integral_const_mul`, and `LC.LCResponseAux.integral_le_sqrt_integral_sq` on
   `θ ↦ Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖²)`.
3. `activation_tail`: `(Fintype.card ι : ℝ) * LP.r ≤ (LP.mB : ℝ) * LP.r = LP.c * 4 ^ k` by
   `LP.expected_active`.  Apply `LApp.bernoulli_mul_tail LP.r_pos.le LP.r_le hμ (by norm_num :
   (0 : ℝ) ≤ 1 / 2)`, simplify `(1 + 1 / 2) * (LP.c * 4 ^ k) = 3 * LP.c * 4 ^ k / 2`, and note
   `(1 / 2) ^ 2 / (2 + 1 / 2) = 1 / 10 ≥ 1 / 12` (`Real.exp_le_exp`).
4. `activation_string_mass`: induct on `t ≤ P.L` for `LC.history P VA VB ψ t` with the partial
   predicate `∀ s : {s : Fin P.L // P.pattern s = true}, (s.1 : ℕ) < t → isActiveBLabel (e s.1) =
   a s` and weight `∏ s, if (s.1 : ℕ) < t then (if a s then r else 1 - r) else 1`.  At `t = 0`,
   `P.pre` is isometric (`P.pre_iso`).  At `t → t + 1`, `LC.midOp` is unitary on `Fin D × P.Mem`
   and acts trivially on `R × Env`; on the blank-`t` support of `history … t` (`LC.history_blank`),
   `LC.slotOp` fills slot `t` orthogonally across labels.  If `P.pattern ⟨t, ht⟩ = false`, `VA`
   is an isometry (`LC.boxA1_iso`).  If `P.pattern ⟨t, ht⟩ = true`, `LC.kraus_box1_idle` gives
   `K_idleᴴ K_idle = (1 - r) • 1` (for `a s = false`) and `LC.kraus_box1_of_ne_idle` with
   `LC.boxB1_iso` at `r = 1` gives `∑_{l ≠ idle} K_lᴴ K_l = r • 1` (for `a s = true`).  Finally,
   `P.post` is isometric on `Fin D × P.Mem` (`P.post_iso`) and trivial on `R × Env`.
5. `activation_excess_mass_le`: fiber the filter `{ω | 3 * LP.c * 4 ^ k / 2 ≤ activeCountB P ω.2.2}`
   over `a = actString P.pattern ω.2.2` (`Finset.sum_fiberwise_of_maps_to` or
   `Finset.sum_biUnion`), apply `activation_string_mass` on each fiber, factor out `∑ x, ‖ψ x‖²`,
   and conclude with `activation_tail` and `card_slotsB_eq_countB`.
6. `regime_low`: unpack `h9` to `(cs, c₀, κ, C, n₉)`, set `A = 4 * C / κ`,
   `c_low = min (c₀ * cs.δ * cs.γ ^ 2) (cs.δ ^ 2 / A ^ 2)`, `n_low = n₉`, and apply
   `LP.regime_low_arith` with `LP.retBudget_outBudget_eq` and `pi_le_of_lowTest2`.
7. `regime1_instance`: unpack `h9` to `(δ, γ, α, c₀, κ, C, n₉)`, set
   `c₁ = min (c₀ * δ * γ ^ 2) ((κ * δ / (4 * C)) ^ 2)`, `κ₁ = κ / 2`, `C₁ = C / δ`, `n₁ = n₉`.
   Under `b ^ 3 * ε ≤ c₁`, `ε ≤ c₀ * δ * γ ^ 2 / b ^ 3`, so `h9` produces `(π, T)`; apply
   `scaled_instance_of_lowTest2` with `μ = δ / b` and `B = C * Real.sqrt b`, and rewrite
   `(C * Real.sqrt b) / (δ / b) = (C / δ) * b ^ ((3 : ℝ) / 2)` via
   `TCParamsAux.mul_sqrt_self_eq_rpow`.
8. `regime1`: unpack `regime1_instance h9` to `(c₁, κ₁, C₁, α, n₁)` and set
   `c₁' = min c₁ ((κ₁ / (2 * C₁)) ^ 2)`.  If `b ^ 3 * ε ≤ c₁`, apply `bound_of_instance` to the
   instance `I` from `regime1_instance`, noting `(b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3`; otherwise
   `c₁' ≤ c₁ < b ^ 3 * ε`.

Private helpers go in the namespace `Indefinite.TC.TCRegimeLowAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.TC

noncomputable section

/-! ### No flips in the regime-1 family (C32.2, FL-25) -/

section NoFlips

variable {k D : ℕ} [NeZero D] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **No flips, squared norm** (LC C32.2, FL-25): in the regime-1 family `h` passes unchanged on
every ideal branch (`LCScore.ideal1_parityZ_trace_corr`), so for any protocol with `P.ErrLE ε` the
`-1` component of `Σ = Z_h Z_{h'}` on the corrected purified output satisfies
`‖(Σ - 1) w_π(θ)‖² ≤ 4 ε` pointwise in `θ`. -/
theorem no_flips_sq (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ} (hP : P.ErrLE ε)
    (π : Bool) (θ : LC.Theta1 k κ) :
    ∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤ 4 * ε := by
  have h := LC.minus_part_le_gen hP (LC.refEmb S)
    (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
    (LC.basisInput_norm S π) (lowCorr S π θ) (LC.parityZ S)
    (lowCorr_mem_unitaryGroup S π θ) (LC.parityZ_isHermitian S) (LC.parityZ_mul_self S)
    (LC.ideal1_parityZ_trace_corr S hpA hηA hpB hηB hr π θ
      (lowCorr_mem_unitaryGroup S π θ) (lowCorr_mul_parityZ S π θ))
  change ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S))) *ᵥ
      LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤ ε at h
  have hmat :
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1 =
        (-2 : ℂ) • ((2⁻¹ : ℂ) •
          (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S))) := by
    rw [smul_smul, show (-2 : ℂ) * (2⁻¹ : ℂ) = -1 by norm_num, neg_one_smul, neg_sub]
  have hterm : ∀ ω,
      ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 =
        4 * ‖(((2⁻¹ : ℂ) •
          (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S))) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 := by
    intro ω
    rw [hmat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum]
  linarith

/-- **No flips** (LC §5.4 `no_flips`, C32.2, FL-25): `‖(Σ - 1) w_π(θ)‖ ≤ 2 √ε` pointwise in `θ`
(Euclidean norm). -/
theorem no_flips (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ} (hP : P.ErrLE ε)
    (π : Bool) (θ : LC.Theta1 k κ) :
    Real.sqrt (∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  calc Real.sqrt (∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2)
      ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt (no_flips_sq S hpA hηA hpB hηB hr hP π θ)
    _ = 2 * Real.sqrt ε := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]

/-- **No flips, `L²` form** (`force.tex` `sec:both`: `‖(Σ - I) w_π‖₂ ≤ 2 √ε`). -/
theorem no_flips_L2 (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ} (hP : P.ErrLE ε)
    (π : Bool) :
    LC.L2 (LC.mu1 k κ) (fun θ =>
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ≤ 2 * Real.sqrt ε :=
  LC.L2_le_of_forall_le (LC.mu1 k κ) (by positivity) fun θ => by
    rw [mul_pow, Real.sq_sqrt hP.nonneg]
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using no_flips_sq S hpA hηA hpB hηB hr hP π θ

/-- **No flips, squared norm (family-local)**: same as `no_flips_sq`, requiring `ErrLEOnFam1`
instead of global `P.ErrLE ε`. -/
theorem no_flips_sq_of_error (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : ErrLEOnFam1 κ P S pA ηA pB ηB r ε)
    (π : Bool) (θ : LC.Theta1 k κ) :
    ∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤ 4 * ε := by
  have h := LC.minus_part_le_gen_of_error (LC.refEmb S)
    (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
    (hP hpA hηA hpB hηB hr θ)
    (LC.basisInput_norm S π) (lowCorr S π θ) (LC.parityZ S)
    (lowCorr_mem_unitaryGroup S π θ) (LC.parityZ_isHermitian S) (LC.parityZ_mul_self S)
    (LC.ideal1_parityZ_trace_corr S hpA hηA hpB hηB hr π θ
      (lowCorr_mem_unitaryGroup S π θ) (lowCorr_mul_parityZ S π θ))
  change ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S))) *ᵥ
      LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤ ε at h
  have hmat :
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1 =
        (-2 : ℂ) • ((2⁻¹ : ℂ) •
          (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S))) := by
    rw [smul_smul, show (-2 : ℂ) * (2⁻¹ : ℂ) = -1 by norm_num, neg_one_smul, neg_sub]
  have hterm : ∀ ω,
      ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 =
        4 * ‖(((2⁻¹ : ℂ) •
          (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S))) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 := by
    intro ω
    rw [hmat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum]
  linarith

/-- **No flips (family-local)**: same as `no_flips`, requiring `ErrLEOnFam1` instead of global
`P.ErrLE ε`. -/
theorem no_flips_of_error (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : ErrLEOnFam1 κ P S pA ηA pB ηB r ε)
    (π : Bool) (θ : LC.Theta1 k κ) :
    Real.sqrt (∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  calc Real.sqrt (∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2)
      ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt (no_flips_sq_of_error S hpA hηA hpB hηB hr hP π θ)
    _ = 2 * Real.sqrt ε := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]

/-- **No flips, `L²` form (family-local)**: same as `no_flips_L2`, requiring `ErrLEOnFam1` instead
of global `P.ErrLE ε`. -/
theorem no_flips_L2_of_error (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : ErrLEOnFam1 κ P S pA ηA pB ηB r ε)
    (π : Bool) :
    LC.L2 (LC.mu1 k κ) (fun θ =>
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ≤ 2 * Real.sqrt ε :=
  LC.L2_le_of_forall_le (LC.mu1 k κ) (by positivity) fun θ => by
    rw [mul_pow, Real.sq_sqrt (hP.nonneg hpA hηA hpB hηB hr)]
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using no_flips_sq_of_error S hpA hηA hpB hηB hr hP π θ

end NoFlips

/-! ### Inserting `Σ`, backward bound for `LowTest2`, and scaling (C32.3–C32.5, FL-31) -/

section SigmaInsert

variable {k D : ℕ} [NeZero D] {S : Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}

namespace TCRegimeLowAux

private theorem continuous_sum_normSq {Θ Ω : Type*} [TopologicalSpace Θ] [Fintype Ω]
    {f : Θ → Ω → ℂ} (hf : Continuous f) :
    Continuous fun θ => ∑ i, ‖f θ i‖ ^ 2 :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).norm.pow 2

private theorem norm_star_dotProduct_le {Ω : Type*} [Fintype Ω] (u y : Ω → ℂ) :
    ‖star u ⬝ᵥ y‖ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  calc ‖star u ⬝ᵥ y‖ = ‖∑ i, star (u i) * y i‖ := rfl
    _ ≤ ∑ i, ‖star (u i) * y i‖ := norm_sum_le _ _
    _ = ∑ i, ‖u i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem integral_sqrt_le_L2 {Θ Ω : Type*} [MeasurableSpace Θ] [Fintype Ω]
    [TopologicalSpace Θ] [CompactSpace Θ] [OpensMeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → Ω → ℂ} (hf : Continuous f) :
    ∫ θ, Real.sqrt (∑ i, ‖f θ i‖ ^ 2) ∂μ ≤ LC.L2 μ f := by
  let a : Θ → ℝ := fun θ => Real.sqrt (∑ i, ‖f θ i‖ ^ 2)
  have ha : Continuous a := (continuous_sum_normSq hf).sqrt
  have hsq : ∀ θ, a θ ^ 2 = ∑ i, ‖f θ i‖ ^ 2 := fun θ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq : ∀ t : ℝ, 0 ≤ 1 * (t * t) + (2 * ∫ θ, a θ ∂μ) * t + ∫ θ, a θ ^ 2 ∂μ := by
    intro t
    have hexp : ∫ θ, (a θ + t) ^ 2 ∂μ =
        1 * (t * t) + (2 * ∫ θ, a θ ∂μ) * t + ∫ θ, a θ ^ 2 ∂μ := by
      have hpt : ∀ θ, (a θ + t) ^ 2 = (a θ ^ 2 + (2 * t) * a θ) + t ^ 2 := fun θ => by ring
      have hcA : Integrable (fun θ => a θ ^ 2) μ :=
        LC.integrable_compact_of_continuous μ (ha.pow 2)
      have hcB : Integrable (fun θ => 2 * t * a θ) μ :=
        LC.integrable_compact_of_continuous μ (continuous_const.mul ha)
      have hcAB : Integrable (fun θ => a θ ^ 2 + 2 * t * a θ) μ := hcA.add hcB
      have hcC : Integrable (fun _ : Θ => t ^ 2) μ :=
        LC.integrable_compact_of_continuous μ continuous_const
      simp_rw [hpt]
      rw [MeasureTheory.integral_add hcAB hcC,
        MeasureTheory.integral_add hcA hcB,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
      ring
    rw [← hexp]
    exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  have hle : (∫ θ, a θ ∂μ) ^ 2 ≤ ∫ θ, a θ ^ 2 ∂μ := by nlinarith [hd]
  calc ∫ θ, a θ ∂μ ≤ |∫ θ, a θ ∂μ| := le_abs_self _
    _ ≤ Real.sqrt (∫ θ, a θ ^ 2 ∂μ) := Real.abs_le_sqrt hle
    _ = LC.L2 μ f := by simp only [LC.L2, hsq]

end TCRegimeLowAux

/-- **Inserting `Σ`** (LC §5.4 `sigma_insert`, C32.3, FL-31): for any `LowTest2`, inserting
`Σ = Z_h Z_{h'}` changes the expectation by at most `2 √ε ‖M w_π‖₂`:
`|E Re ⟨w_π | Σ M | w_π⟩ - E Re ⟨w_π | M | w_π⟩| ≤ 2 √ε T.normM`. -/
theorem sigma_insert (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε : ℝ} (hP : P.ErrLE ε) :
    |T.signedMean - T.mean| ≤ 2 * Real.sqrt ε * T.normM := by
  let Sop : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k))) :=
    LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S)
  have hSh : Sopᴴ = Sop := by
    change (LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S))ᴴ = _
    rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
  have hMw : Continuous fun θ => T.Mtest θ *ᵥ T.w θ :=
    T.continuous_Mtest.matrix_mulVec T.continuous_w
  have hc1 : Continuous fun θ => (star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ)).re :=
    Complex.continuous_re.comp
      (T.continuous_w.star.dotProduct
        ((continuous_const.matrix_mul T.continuous_Mtest).matrix_mulVec T.continuous_w))
  have hc2 : Continuous fun θ => (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re :=
    Complex.continuous_re.comp (T.continuous_w.star.dotProduct hMw)
  have hsub : T.signedMean - T.mean =
      ∫ θ, (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k)) := by
    change (∫ θ, (star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))) -
        (∫ θ, (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))) = _
    rw [← MeasureTheory.integral_sub (LC.integrable_compact_of_continuous _ hc1)
      (LC.integrable_compact_of_continuous _ hc2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    have hH : (Sop - 1)ᴴ = Sop - 1 := by
      rw [Matrix.conjTranspose_sub, hSh, Matrix.conjTranspose_one]
    rw [← Complex.sub_re]
    congr 1
    calc star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ) -
            star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)
        = star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ - T.Mtest θ *ᵥ T.w θ) :=
            (dotProduct_sub _ _ _).symm
      _ = star (T.w θ) ⬝ᵥ ((Sop - 1) *ᵥ (T.Mtest θ *ᵥ T.w θ)) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH]
  have hpt : ∀ θ : LC.Theta1 k (Dat k),
      |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| ≤
        (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) := by
    intro θ
    have hnf : Real.sqrt (∑ ω, ‖((Sop - 1) *ᵥ T.w θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε :=
      no_flips S hpA hηA hpB hηB hr hP π θ
    calc |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re|
        ≤ ‖star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)‖ := Complex.abs_re_le_norm _
      _ ≤ Real.sqrt (∑ ω, ‖((Sop - 1) *ᵥ T.w θ) ω‖ ^ 2) *
            Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
          TCRegimeLowAux.norm_star_dotProduct_le _ _
      _ ≤ (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hnf (Real.sqrt_nonneg _)
  have hc_abs : Continuous fun θ => |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| :=
    (Complex.continuous_re.comp
      ((continuous_const.matrix_mulVec T.continuous_w).star.dotProduct hMw)).abs
  have hc_rhs : Continuous fun θ =>
      (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
    continuous_const.mul (TCRegimeLowAux.continuous_sum_normSq hMw).sqrt
  rw [hsub]
  calc |∫ θ, (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))|
      ≤ ∫ θ, |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| ∂(LC.mu1 k (Dat k)) := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (f := fun θ => (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re)
              (μ := LC.mu1 k (Dat k))
    _ ≤ ∫ θ, (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2)
          ∂(LC.mu1 k (Dat k)) :=
        MeasureTheory.integral_mono
          (LC.integrable_compact_of_continuous _ hc_abs)
          (LC.integrable_compact_of_continuous _ hc_rhs) hpt
    _ = 2 * Real.sqrt ε *
          ∫ θ, Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) ∂(LC.mu1 k (Dat k)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ 2 * Real.sqrt ε * T.normM :=
        mul_le_mul_of_nonneg_left
          (TCRegimeLowAux.integral_sqrt_le_L2 (LC.mu1 k (Dat k)) hMw) (by positivity)

/-- Combining `sigma_insert` with eq. `(backward)` (`CenteredTestInstance.abs_mean_le`): for any
`LowTest2`, `|T.mean| ≤ 4 √ε (T.normM + T.normD)`. -/
theorem mean_le_four_sqrt (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε : ℝ} (hP : P.ErrLE ε) :
    |T.mean| ≤ 4 * Real.sqrt ε * (T.normM + T.normD) := by
  have h1 := sigma_insert hpA hηA hpB hηB hr T hP
  have h2 := (T.toCenteredTestInstance hpA hηA hpB hηB hr).abs_mean_le hP
  simp only [LowTest2.toCenteredTestInstance_mean, LowTest2.toCenteredTestInstance_normM,
    LowTest2.toCenteredTestInstance_normD] at h2
  have htri : |T.mean| ≤ |T.signedMean| + |T.signedMean - T.mean| := by
    have h := abs_sub_abs_le_abs_sub T.mean T.signedMean
    rw [abs_sub_comm] at h
    linarith
  have hD : 0 ≤ T.normD := T.normD_nonneg
  have hε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  nlinarith

/-- Dividing a `LowTest2` by `μ > 0` produces a `CenteredTestInstance` with signed mean at least
`κ / 2` and norms at most `B / μ` once `2 √ε B ≤ (κ / 2) μ` (used by `regime1_instance`, LC C32
for C15). -/
theorem scaled_instance_of_lowTest2 (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε μ κ B : ℝ} (hP : P.ErrLE ε)
    (hμ : 0 < μ) (hmean : κ * μ ≤ T.mean) (hnorm : T.normM + T.normD ≤ B)
    (hsmall : 2 * Real.sqrt ε * B ≤ (κ / 2) * μ) :
    κ / 2 ≤ ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).mean ∧
      ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).normD +
        ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).normM ≤ B / μ := by
  have h1 := sigma_insert hpA hηA hpB hηB hr T hP
  have hD : 0 ≤ T.normD := T.normD_nonneg
  have hε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsig : (κ / 2) * μ ≤ T.signedMean := by
    have hdiff := (abs_sub_le_iff.mp h1).2
    nlinarith
  have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
  rw [CenteredTestInstance.smul_mean, CenteredTestInstance.smul_normD,
    CenteredTestInstance.smul_normM, LowTest2.toCenteredTestInstance_mean,
    LowTest2.toCenteredTestInstance_normD, LowTest2.toCenteredTestInstance_normM,
    abs_of_pos hμinv]
  constructor
  · calc κ / 2 = μ⁻¹ * ((κ / 2) * μ) := by field_simp [hμ.ne']
      _ ≤ μ⁻¹ * T.signedMean := mul_le_mul_of_nonneg_left hsig hμinv.le
  · calc μ⁻¹ * T.normD + μ⁻¹ * T.normM = μ⁻¹ * (T.normM + T.normD) := by ring
      _ ≤ μ⁻¹ * B := mul_le_mul_of_nonneg_left hnorm hμinv.le
      _ = B / μ := (div_eq_inv_mul B μ).symm

/-- **Inserting `Σ` (family-local)**: same as `sigma_insert`, requiring `ErrLEOnFam1` instead of
global `P.ErrLE ε`. -/
theorem sigma_insert_of_error (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε : ℝ}
    (hP : ErrLEOnFam1 (Dat k) P S pA ηA pB ηB r ε) :
    |T.signedMean - T.mean| ≤ 2 * Real.sqrt ε * T.normM := by
  let Sop : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k))) :=
    LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S)
  have hSh : Sopᴴ = Sop := by
    change (LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S))ᴴ = _
    rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
  have hMw : Continuous fun θ => T.Mtest θ *ᵥ T.w θ :=
    T.continuous_Mtest.matrix_mulVec T.continuous_w
  have hc1 : Continuous fun θ => (star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ)).re :=
    Complex.continuous_re.comp
      (T.continuous_w.star.dotProduct
        ((continuous_const.matrix_mul T.continuous_Mtest).matrix_mulVec T.continuous_w))
  have hc2 : Continuous fun θ => (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re :=
    Complex.continuous_re.comp (T.continuous_w.star.dotProduct hMw)
  have hsub : T.signedMean - T.mean =
      ∫ θ, (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k)) := by
    change (∫ θ, (star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))) -
        (∫ θ, (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))) = _
    rw [← MeasureTheory.integral_sub (LC.integrable_compact_of_continuous _ hc1)
      (LC.integrable_compact_of_continuous _ hc2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    have hH : (Sop - 1)ᴴ = Sop - 1 := by
      rw [Matrix.conjTranspose_sub, hSh, Matrix.conjTranspose_one]
    rw [← Complex.sub_re]
    congr 1
    calc star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ) -
            star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)
        = star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ - T.Mtest θ *ᵥ T.w θ) :=
            (dotProduct_sub _ _ _).symm
      _ = star (T.w θ) ⬝ᵥ ((Sop - 1) *ᵥ (T.Mtest θ *ᵥ T.w θ)) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH]
  have hpt : ∀ θ : LC.Theta1 k (Dat k),
      |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| ≤
        (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) := by
    intro θ
    have hnf : Real.sqrt (∑ ω, ‖((Sop - 1) *ᵥ T.w θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε :=
      no_flips_of_error S hpA hηA hpB hηB hr hP π θ
    calc |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re|
        ≤ ‖star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)‖ := Complex.abs_re_le_norm _
      _ ≤ Real.sqrt (∑ ω, ‖((Sop - 1) *ᵥ T.w θ) ω‖ ^ 2) *
            Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
          TCRegimeLowAux.norm_star_dotProduct_le _ _
      _ ≤ (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hnf (Real.sqrt_nonneg _)
  have hc_abs : Continuous fun θ => |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| :=
    (Complex.continuous_re.comp
      ((continuous_const.matrix_mulVec T.continuous_w).star.dotProduct hMw)).abs
  have hc_rhs : Continuous fun θ =>
      (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
    continuous_const.mul (TCRegimeLowAux.continuous_sum_normSq hMw).sqrt
  rw [hsub]
  calc |∫ θ, (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))|
      ≤ ∫ θ, |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| ∂(LC.mu1 k (Dat k)) := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (f := fun θ => (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re)
              (μ := LC.mu1 k (Dat k))
    _ ≤ ∫ θ, (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2)
          ∂(LC.mu1 k (Dat k)) :=
        MeasureTheory.integral_mono
          (LC.integrable_compact_of_continuous _ hc_abs)
          (LC.integrable_compact_of_continuous _ hc_rhs) hpt
    _ = 2 * Real.sqrt ε *
          ∫ θ, Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) ∂(LC.mu1 k (Dat k)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ 2 * Real.sqrt ε * T.normM :=
        mul_le_mul_of_nonneg_left
          (TCRegimeLowAux.integral_sqrt_le_L2 (LC.mu1 k (Dat k)) hMw) (by positivity)

/-- Combining `sigma_insert_of_error` with `CenteredTestInstance.abs_mean_le_of_error`: for any
`LowTest2`, `|T.mean| ≤ 4 √ε (T.normM + T.normD)` from `ErrLEOnFam1`. -/
theorem mean_le_four_sqrt_of_error (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε : ℝ}
    (hP : ErrLEOnFam1 (Dat k) P S pA ηA pB ηB r ε) :
    |T.mean| ≤ 4 * Real.sqrt ε * (T.normM + T.normD) := by
  have h1 := sigma_insert_of_error hpA hηA hpB hηB hr T hP
  have h2 := (T.toCenteredTestInstance hpA hηA hpB hηB hr).abs_mean_le_of_error
    (hP.fam1_errOn hpA hηA hpB hηB hr)
  simp only [LowTest2.toCenteredTestInstance_mean, LowTest2.toCenteredTestInstance_normM,
    LowTest2.toCenteredTestInstance_normD] at h2
  have htri : |T.mean| ≤ |T.signedMean| + |T.signedMean - T.mean| := by
    have h := abs_sub_abs_le_abs_sub T.mean T.signedMean
    rw [abs_sub_comm] at h
    linarith
  have hD : 0 ≤ T.normD := T.normD_nonneg
  have hε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  nlinarith

/-- Family-local version of `scaled_instance_of_lowTest2`, requiring `ErrLEOnFam1` instead of
global `P.ErrLE ε`. -/
theorem scaled_instance_of_lowTest2_of_error (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε μ κ B : ℝ}
    (hP : ErrLEOnFam1 (Dat k) P S pA ηA pB ηB r ε)
    (hμ : 0 < μ) (hmean : κ * μ ≤ T.mean) (hnorm : T.normM + T.normD ≤ B)
    (hsmall : 2 * Real.sqrt ε * B ≤ (κ / 2) * μ) :
    κ / 2 ≤ ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).mean ∧
      ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).normD +
        ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).normM ≤ B / μ := by
  have h1 := sigma_insert_of_error hpA hηA hpB hηB hr T hP
  have hD : 0 ≤ T.normD := T.normD_nonneg
  have hε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsig : (κ / 2) * μ ≤ T.signedMean := by
    have hdiff := (abs_sub_le_iff.mp h1).2
    nlinarith
  have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
  rw [CenteredTestInstance.smul_mean, CenteredTestInstance.smul_normD,
    CenteredTestInstance.smul_normM, LowTest2.toCenteredTestInstance_mean,
    LowTest2.toCenteredTestInstance_normD, LowTest2.toCenteredTestInstance_normM,
    abs_of_pos hμinv]
  constructor
  · calc κ / 2 = μ⁻¹ * ((κ / 2) * μ) := by field_simp [hμ.ne']
      _ ≤ μ⁻¹ * T.signedMean := mul_le_mul_of_nonneg_left hsig hμinv.le
  · calc μ⁻¹ * T.normD + μ⁻¹ * T.normM = μ⁻¹ * (T.normM + T.normD) := by ring
      _ ≤ μ⁻¹ * B := mul_le_mul_of_nonneg_left hnorm hμinv.le
      _ = B / μ := (div_eq_inv_mul B μ).symm

end SigmaInsert

/-! ### Recorded activation coins and Chernoff discard (`[S4]`, FL-22, FL-39) -/

section ActivationCoins

/-- Whether an environment register of a `B`-slot records an active call (any label other than
`Lab1.idle`). -/
def isActiveBLabel {k : ℕ} {κ : Type} : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Bool
  | some (.inr .idle) => false
  | some (.inr _) => true
  | _ => false

theorem isActiveBLabel_inr {k : ℕ} {κ : Type} (l : LC.Lab1 k κ) :
    isActiveBLabel (some (.inr l)) = true ↔ l ≠ .idle := by
  cases l <;> simp [isActiveBLabel]

/-- The recorded activation string on the `B`-slots of a protocol (`unequal.tex` `[S4]`, FL-39). -/
def actString {L k : ℕ} {κ : Type} (pattern : Fin L → Bool)
    (e : Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    {s : Fin L // pattern s = true} → Bool :=
  fun s => isActiveBLabel (e s.1)

/-- The number of active `B`-calls recorded in an environment configuration `e`. -/
def activeCountB {D k : ℕ} {κ In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : Protocol D In Out)
    (e : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : ℕ :=
  LApp.coinCount (actString P.pattern e)

/-- The number of `B`-slots of `P` equals `P.countB`. -/
theorem card_slotsB_eq_countB {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : Protocol D In Out) :
    Fintype.card {s : Fin P.L // P.pattern s = true} = P.countB := by
  rw [Fintype.card_subtype]
  rfl

/-- **Chernoff tail for activation coins** (`unequal.tex` `[S4]`, FL-39; from
`LApp.bernoulli_mul_tail` at `η = 1/2`): for i.i.d. `Bernoulli(r)` coins on at most `m_B = b N`
`B`-slots (mean `≤ r m_B = c N`), the strings with at least `3 c N / 2` active calls have total
mass at most `exp(-c N / 12)`. -/
theorem activation_tail {cs : LowConsts} {k : ℕ} (LP : LowParams cs k)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι ≤ LP.mB) :
    ∑ a ∈ Finset.univ.filter
        (fun a : ι → Bool => 3 * LP.c * (4 : ℝ) ^ k / 2 ≤ (LApp.coinCount a : ℝ)),
        LApp.bernoulliMass LP.r a ≤ Real.exp (-(LP.c * (4 : ℝ) ^ k / 12)) := by
  have hμ : (Fintype.card ι : ℝ) * LP.r ≤ LP.c * (4 : ℝ) ^ k :=
    calc (Fintype.card ι : ℝ) * LP.r
        ≤ (LP.mB : ℝ) * LP.r := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) LP.r_pos.le
      _ = LP.r * (LP.mB : ℝ) := mul_comm _ _
      _ = LP.c * (4 : ℝ) ^ k := LP.expected_active
  have htail := LApp.bernoulli_mul_tail LP.r_pos.le LP.r_le hμ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hfilt : (1 + (1 / 2 : ℝ)) * (LP.c * (4 : ℝ) ^ k) = 3 * LP.c * (4 : ℝ) ^ k / 2 := by ring
  rw [hfilt] at htail
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hcN : 0 ≤ LP.c * (4 : ℝ) ^ k := mul_nonneg LP.c_pos.le (by positivity)
  have h10 : (1 / 2 : ℝ) ^ 2 * (LP.c * (4 : ℝ) ^ k) / (2 + 1 / 2) = LP.c * (4 : ℝ) ^ k / 10 := by
    ring
  rw [h10]
  linarith

namespace TCRegimeLowAux

open scoped Classical in
theorem sum_normSq_mulVec_eq_re_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix α β ℂ) (u : β → ℂ) :
    ∑ x, ‖(K *ᵥ u) x‖ ^ 2 = (star u ⬝ᵥ ((Kᴴ * K) *ᵥ u)).re := by
  have h : star (K *ᵥ u) ⬝ᵥ (K *ᵥ u) = star u ⬝ᵥ ((Kᴴ * K) *ᵥ u) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
  rw [← h, LC.LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]

theorem sum_normSq_mulVec_of_isometry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (V : Matrix α β ℂ) (hV : Vᴴ * V = 1) (u : β → ℂ) :
    ∑ x, ‖(V *ᵥ u) x‖ ^ 2 = ∑ y, ‖u y‖ ^ 2 := by
  rw [sum_normSq_mulVec_eq_re_dotProduct, hV, Matrix.one_mulVec,
    LC.LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]

theorem sum_normSq_mulVec_of_complete {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (K : γ → Matrix α β ℂ) (hK : ∑ l, (K l)ᴴ * K l = 1) (u : β → ℂ) :
    ∑ l, ∑ x, ‖(K l *ᵥ u) x‖ ^ 2 = ∑ y, ‖u y‖ ^ 2 := by
  simp_rw [sum_normSq_mulVec_eq_re_dotProduct, ← Complex.re_sum, ← dotProduct_sum,
    ← Matrix.sum_mulVec, hK, Matrix.one_mulVec, LC.LCPurifiedAux.star_dotProduct_self,
    Complex.ofReal_re]

theorem sum_normSq_kron_one_pred {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [DecidableEq β] (V : Matrix α β ℂ) (hV : Vᴴ * V = 1)
    (Q : δ → Prop) [DecidablePred Q] (v : β × γ × δ → ℂ) :
    ∑ ω : α × γ × δ,
        (if Q ω.2.2 then ‖∑ y : β, V ω.1 y * v (y, ω.2.1, ω.2.2)‖ ^ 2 else 0) =
      ∑ ω : β × γ × δ, (if Q ω.2.2 then ‖v ω‖ ^ 2 else 0) := by
  have h1 :
      ∑ ω : α × γ × δ,
          (if Q ω.2.2 then ‖∑ y : β, V ω.1 y * v (y, ω.2.1, ω.2.2)‖ ^ 2 else 0) =
        ∑ c : γ, ∑ d : δ, ∑ x : α,
          (if Q d then ‖∑ y : β, V x y * v (y, c, d)‖ ^ 2 else 0) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 :
      ∑ ω : β × γ × δ, (if Q ω.2.2 then ‖v ω‖ ^ 2 else 0) =
        ∑ c : γ, ∑ d : δ, ∑ y : β, (if Q d then ‖v (y, c, d)‖ ^ 2 else 0) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hQ : Q d
  · simp only [hQ, if_true]
    exact sum_normSq_mulVec_of_isometry V hV (fun y => v (y, c, d))
  · simp only [hQ, if_false, Finset.sum_const_zero]

theorem sum_env_of_none_zero {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (j : Fin L) (F : Env L Lab → ℝ) (h0 : ∀ e, e j = none → F e = 0) :
    ∑ e : Env L Lab, F e =
      ∑ e' : Env L Lab,
        if e' j = none then ∑ l : Lab, F (Function.update e' j (some l)) else 0 := by
  let g : (Σ (_ : {e' : Env L Lab // e' j = none}), Lab) → Env L Lab :=
    fun p => Function.update p.1.1 j (some p.2)
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨e1, h1⟩, l1⟩ ⟨⟨e2, h2⟩, l2⟩ heq
    have hl : some l1 = some l2 := by
      have := congrFun heq j
      simpa [g] using this
    cases hl
    have he : e1 = e2 := by
      funext i
      by_cases hi : i = j
      · subst hi; rw [h1, h2]
      · have := congrFun heq i
        simpa [g, Function.update_of_ne hi] using this
    subst he
    rfl
  have hsupp : ∀ e : Env L Lab, e ∉ Finset.univ.image g → F e = 0 := by
    intro e he
    cases h : e j with
    | none => exact h0 e h
    | some l =>
      exfalso
      apply he
      rw [Finset.mem_image]
      refine ⟨⟨⟨Function.update e j none, Function.update_self j none e⟩, l⟩, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i = j
      · subst hi; simp [g, h]
      · simp [g, Function.update_of_ne hi]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun e _ he => hsupp e he),
    Finset.sum_image (fun x _ y _ h => hg_inj h), Fintype.sum_sigma, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun e' : Env L Lab => e' j = none)
    (fun _ => by simp) (fun e' => ∑ l : Lab, F (Function.update e' j (some l)))).symm

theorem sum_activeB_kraus_adj_mul {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) {pB ηB r : ℝ}
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) (b : Bool) :
    ∑ l : LC.Lab1 k κ,
        (if isActiveBLabel (some (.inr l)) = b then
          ((LC.boxB1 S pB ηB r θ).kraus l)ᴴ * (LC.boxB1 S pB ηB r θ).kraus l
        else 0) =
      ((if b then r else 1 - r : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
  let K : LC.Lab1 k κ → CMatrix (Fin D) := (LC.boxB1 S pB ηB r θ).kraus
  have hidle : (K .idle)ᴴ * K .idle = ((1 - r : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
    have hk : K .idle = (Real.sqrt (1 - r) : ℂ) • 1 :=
      LC.kraus_box1_idle S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
    rw [hk, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
  have hfalse : (∑ l : LC.Lab1 k κ,
      if isActiveBLabel (some (.inr l)) = false then (K l)ᴴ * K l else 0) =
      (K .idle)ᴴ * K .idle := by
    rw [Finset.sum_eq_single .idle]
    · simp [isActiveBLabel]
    · intro l _ hl
      have hne : isActiveBLabel (some (.inr l)) ≠ false := by
        cases l <;> simp_all [isActiveBLabel]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  cases b
  · change (∑ l : LC.Lab1 k κ,
        if isActiveBLabel (some (.inr l)) = false then (K l)ᴴ * K l else 0) = _
    rw [hfalse, hidle]
    rfl
  · have htot : ∑ l : LC.Lab1 k κ, (K l)ᴴ * K l = 1 := by
      have h := krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)
      rwa [EnvBox.krausOf_iso] at h
    have hsplit : (∑ l : LC.Lab1 k κ, (K l)ᴴ * K l) =
        (∑ l : LC.Lab1 k κ, if isActiveBLabel (some (.inr l)) = true then (K l)ᴴ * K l else 0) +
          (K .idle)ᴴ * K .idle := by
      rw [← hfalse, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases isActiveBLabel (some (.inr l)) <;> simp
    have hrsum : (∑ l : LC.Lab1 k κ,
        if isActiveBLabel (some (.inr l)) = true then (K l)ᴴ * K l else 0) =
        1 - ((1 - r : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
      have := hsplit.symm.trans htot
      rw [hidle] at this
      exact eq_sub_of_add_eq this
    change (∑ l : LC.Lab1 k κ,
        if isActiveBLabel (some (.inr l)) = true then (K l)ᴴ * K l else 0) = _
    rw [hrsum]
    simp only [↓reduceIte]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring

def matchUpTo {L k : ℕ} {κ : Type} (pattern : Fin L → Bool) (t : ℕ)
    (a : {s : Fin L // pattern s = true} → Bool)
    (e : Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : Prop :=
  ∀ s : {s : Fin L // pattern s = true}, (s.1 : ℕ) < t → isActiveBLabel (e s.1) = a s

def bernoulliUpTo {L : ℕ} (pattern : Fin L → Bool) (r : ℝ) (t : ℕ)
    (a : {s : Fin L // pattern s = true} → Bool) : ℝ :=
  ∏ s : {s : Fin L // pattern s = true},
    if (s.1 : ℕ) < t then (if a s then r else 1 - r) else 1

theorem bernoulliUpTo_zero {L : ℕ} (pattern : Fin L → Bool) (r : ℝ)
    (a : {s : Fin L // pattern s = true} → Bool) :
    bernoulliUpTo pattern r 0 a = 1 := by
  simp [bernoulliUpTo]

theorem bernoulliUpTo_of_ge {L : ℕ} (pattern : Fin L → Bool) (r : ℝ) {t : ℕ} (ht : L ≤ t)
    (a : {s : Fin L // pattern s = true} → Bool) :
    bernoulliUpTo pattern r t a = LApp.bernoulliMass r a := by
  unfold bernoulliUpTo LApp.bernoulliMass
  exact Finset.prod_congr rfl fun s _ => if_pos (lt_of_lt_of_le s.1.isLt ht)

theorem bernoulliUpTo_succ_false {L : ℕ} (pattern : Fin L → Bool) (r : ℝ) {t : ℕ} (ht : t < L)
    (hpat : pattern ⟨t, ht⟩ = false) (a : {s : Fin L // pattern s = true} → Bool) :
    bernoulliUpTo pattern r (t + 1) a = bernoulliUpTo pattern r t a := by
  unfold bernoulliUpTo
  refine Finset.prod_congr rfl fun s _ => ?_
  have hne : (s.1 : ℕ) ≠ t := fun h => by
    have hs1 : s.1 = ⟨t, ht⟩ := Fin.ext h
    have h2 : pattern s.1 = true := s.2
    rw [hs1, hpat] at h2
    cases h2
  have hiff : (s.1 : ℕ) < t + 1 ↔ (s.1 : ℕ) < t := by omega
  simp only [hiff]

theorem bernoulliUpTo_succ_true {L : ℕ} (pattern : Fin L → Bool) (r : ℝ) {t : ℕ} (ht : t < L)
    (hpat : pattern ⟨t, ht⟩ = true) (a : {s : Fin L // pattern s = true} → Bool) :
    bernoulliUpTo pattern r (t + 1) a =
      (if a ⟨⟨t, ht⟩, hpat⟩ then r else 1 - r) * bernoulliUpTo pattern r t a := by
  let s₀ : {s : Fin L // pattern s = true} := ⟨⟨t, ht⟩, hpat⟩
  unfold bernoulliUpTo
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  have hs₀_new : (if (s₀.1 : ℕ) < t + 1 then (if a s₀ then r else 1 - r) else 1) =
      if a s₀ then r else 1 - r := by simp [s₀]
  have hs₀_old : (if (s₀.1 : ℕ) < t then (if a s₀ then r else 1 - r) else 1) = 1 := by simp [s₀]
  rw [hs₀_new, hs₀_old, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun s hs => ?_
  have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
  have hval : (s.1 : ℕ) ≠ t := fun h => hne (Subtype.ext (Fin.ext h))
  have hiff : (s.1 : ℕ) < t + 1 ↔ (s.1 : ℕ) < t := by omega
  simp only [hiff]

theorem matchUpTo_update_false {L k : ℕ} {κ : Type} (pattern : Fin L → Bool)
    {t : ℕ} (ht : t < L) (hpat : pattern ⟨t, ht⟩ = false)
    (a : {s : Fin L // pattern s = true} → Bool)
    (e' : Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (l : LC.Lab1 k κ ⊕ LC.Lab1 k κ) :
    matchUpTo pattern (t + 1) a (Function.update e' ⟨t, ht⟩ (some l)) ↔
      matchUpTo pattern t a e' := by
  have hne : ∀ s : {s : Fin L // pattern s = true}, (s.1 : ℕ) ≠ t := fun s h => by
    have hs1 : s.1 = ⟨t, ht⟩ := Fin.ext h
    have h2 : pattern s.1 = true := s.2
    rw [hs1, hpat] at h2
    cases h2
  constructor
  · intro h s hs
    have hneq : s.1 ≠ ⟨t, ht⟩ := fun he => hne s (congrArg Fin.val he)
    have h1 := h s (Nat.lt_succ_of_lt hs)
    rwa [Function.update_of_ne hneq] at h1
  · intro h s hs
    have hlt : (s.1 : ℕ) < t := by have := hne s; omega
    have hneq : s.1 ≠ ⟨t, ht⟩ := fun he => hne s (congrArg Fin.val he)
    rw [Function.update_of_ne hneq]
    exact h s hlt

theorem matchUpTo_update_true {L k : ℕ} {κ : Type} (pattern : Fin L → Bool)
    {t : ℕ} (ht : t < L) (hpat : pattern ⟨t, ht⟩ = true)
    (a : {s : Fin L // pattern s = true} → Bool)
    (e' : Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (l : LC.Lab1 k κ ⊕ LC.Lab1 k κ) :
    matchUpTo pattern (t + 1) a (Function.update e' ⟨t, ht⟩ (some l)) ↔
      matchUpTo pattern t a e' ∧ isActiveBLabel (some l) = a ⟨⟨t, ht⟩, hpat⟩ := by
  let s₀ : {s : Fin L // pattern s = true} := ⟨⟨t, ht⟩, hpat⟩
  constructor
  · intro h
    constructor
    · intro s hs
      have hneq : s.1 ≠ ⟨t, ht⟩ := fun he => by
        have : (s.1 : ℕ) = t := congrArg Fin.val he
        omega
      have h1 := h s (Nat.lt_succ_of_lt hs)
      rwa [Function.update_of_ne hneq] at h1
    · have h1 := h s₀ (Nat.lt_succ_self t)
      simpa [s₀] using h1
  · rintro ⟨h1, h2⟩ s hs
    by_cases hval : (s.1 : ℕ) = t
    · have hs_eq : s = s₀ := Subtype.ext (Fin.ext hval)
      subst hs_eq
      simpa [s₀] using h2
    · have hlt : (s.1 : ℕ) < t := by omega
      have hneq : s.1 ≠ ⟨t, ht⟩ := fun he => hval (congrArg Fin.val he)
      rw [Function.update_of_ne hneq]
      exact h1 s hlt

open scoped Classical in
theorem history_matchUpTo_mass {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ)
    (ψ : In × R → ℂ) (a : {s : Fin P.L // P.pattern s = true} → Bool) (t : ℕ) :
    ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
        (if matchUpTo P.pattern t a ω.2.2 then
          ‖LC.history P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ t ω‖ ^ 2
        else 0) =
      bernoulliUpTo P.pattern r t a * ∑ x, ‖ψ x‖ ^ 2 := by
  let VA := (LC.boxA1 S pA ηA θ).iso
  let VB := (LC.boxB1 S pB ηB r θ).iso
  have hVA : VAᴴ * VA = 1 := LC.boxA1_iso S hpA hηA θ
  have hVB : VBᴴ * VB = 1 := LC.boxB1_iso S hpB hηB hr θ
  induction t with
  | zero =>
    have h0 := LC.history_inner P VA VB hVA hVB ψ ψ 0
    rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self] at h0
    have h0r : ∑ ω, ‖LC.history P VA VB ψ 0 ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := Complex.ofReal_inj.mp h0
    have htrue : ∀ e : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ), matchUpTo P.pattern 0 a e :=
      fun _ _ hs => (Nat.not_lt_zero _ hs).elim
    simp only [htrue, if_true, bernoulliUpTo_zero, one_mul]
    exact h0r
  | succ t ih =>
    by_cases ht : t < P.L
    · let j : Fin P.L := ⟨t, ht⟩
      let v := LC.history P VA VB ψ t
      let w := LC.slotOp P R VA VB j *ᵥ v
      have hmid :
          ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
              (if matchUpTo P.pattern (t + 1) a ω.2.2 then ‖LC.history P VA VB ψ (t + 1) ω‖ ^ 2
               else 0) =
            ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
              (if matchUpTo P.pattern (t + 1) a ω.2.2 then ‖w ω‖ ^ 2 else 0) := by
        have hstep := sum_normSq_kron_one_pred (P.mid j) (P.mid_isometry j)
          (matchUpTo P.pattern (t + 1) a) w
        convert hstep using 2 with ω
        rw [LC.history_succ P VA VB ψ ht, LC.midOp_mulVec_apply P j w ω.1 ω.2.1 ω.2.2]
      rw [hmid]
      let K : LC.Lab1 k κ ⊕ LC.Lab1 k κ → CMatrix (Fin D) :=
        P.slotKraus (krausOf VA) (krausOf VB) j
      have hregroup :
          ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
              (if matchUpTo P.pattern (t + 1) a ω.2.2 then ‖w ω‖ ^ 2 else 0) =
            ∑ m : P.Mem, ∑ ref : R, ∑ e' : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
              if e' j = none then
                ∑ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
                  if matchUpTo P.pattern (t + 1) a (Function.update e' j (some l)) then
                    ∑ x : Fin D, ‖(K l *ᵥ (fun y => v ((y, m), ref, e'))) x‖ ^ 2
                  else 0
              else 0 := by
        have hLHS :
            ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
                (if matchUpTo P.pattern (t + 1) a ω.2.2 then ‖w ω‖ ^ 2 else 0) =
              ∑ m : P.Mem, ∑ ref : R, ∑ e : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
                if matchUpTo P.pattern (t + 1) a e then
                  ∑ x : Fin D, ‖w ((x, m), ref, e)‖ ^ 2
                else 0 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ref _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hm : matchUpTo P.pattern (t + 1) a e <;> simp [hm]
        rw [hLHS]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ref _ => ?_
        rw [sum_env_of_none_zero j _ (fun e he => by
          by_cases hm : matchUpTo P.pattern (t + 1) a e
          · rw [if_pos hm]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hw0 : w ((x, m), ref, e) = 0 := by
              change (LC.slotOp P R VA VB j *ᵥ v) ((x, m), ref, e) = 0
              rw [LC.slotOp_mulVec_apply, he]
              rfl
            simp [hw0]
          · exact if_neg hm)]
        refine Finset.sum_congr rfl fun e' _ => ?_
        by_cases he' : e' j = none
        · rw [if_pos he', if_pos he']
          refine Finset.sum_congr rfl fun l _ => ?_
          refine if_congr Iff.rfl ?_ rfl
          refine Finset.sum_congr rfl fun x _ => ?_
          have hupd : Function.update (Function.update e' j (some l)) j none = e' := by
            funext i
            by_cases hi : i = j
            · subst hi; simp [he']
            · simp [Function.update_of_ne hi]
          change ‖(LC.slotOp P R VA VB j *ᵥ v) ((x, m), ref, Function.update e' j (some l))‖ ^ 2 = _
          rw [LC.slotOp_mulVec_apply, Function.update_self, hupd]
          rfl
        · rw [if_neg he', if_neg he']
      have hRHS_regroup :
          ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
              (if matchUpTo P.pattern t a ω.2.2 then ‖v ω‖ ^ 2 else 0) =
            ∑ m : P.Mem, ∑ ref : R, ∑ e' : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
              if e' j = none then
                if matchUpTo P.pattern t a e' then
                  ∑ y : Fin D, ‖v ((y, m), ref, e')‖ ^ 2
                else 0
              else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ref _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ => ?_
        by_cases he' : e' j = none
        · rw [if_pos he']
          by_cases hm : matchUpTo P.pattern t a e' <;> simp [hm]
        · rw [if_neg he']
          refine Finset.sum_eq_zero fun y _ => ?_
          have hv0 : v ((y, m), ref, e') = 0 :=
            LC.history_blank P VA VB ψ (le_refl (j : ℕ)) he'
          simp [hv0]
      rw [hregroup]
      cases hpat : P.pattern j with
      | false =>
        have hsum_eq :
            (∑ m : P.Mem, ∑ ref : R, ∑ e' : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
                if e' j = none then
                  ∑ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
                    if matchUpTo P.pattern (t + 1) a (Function.update e' j (some l)) then
                      ∑ x : Fin D, ‖(K l *ᵥ (fun y => v ((y, m), ref, e'))) x‖ ^ 2
                    else 0
                else 0) =
              ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
                (if matchUpTo P.pattern t a ω.2.2 then ‖v ω‖ ^ 2 else 0) := by
          rw [hRHS_regroup]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ref _ =>
            Finset.sum_congr rfl fun e' _ => ?_
          by_cases he' : e' j = none
          · rw [if_pos he', if_pos he']
            have hmt : ∀ l,
                matchUpTo P.pattern (t + 1) a (Function.update e' j (some l)) ↔
                  matchUpTo P.pattern t a e' :=
              matchUpTo_update_false P.pattern ht hpat a e'
            simp_rw [hmt]
            by_cases hm : matchUpTo P.pattern t a e'
            · simp only [hm, if_true]
              exact sum_normSq_mulVec_of_complete K
                (Protocol.boxKraus_complete _ _ (krausOf_complete hVA) (krausOf_complete hVB)
                  (P.pattern j))
                (fun y => v ((y, m), ref, e'))
            · simp [hm]
          · rw [if_neg he', if_neg he']
        rw [hsum_eq, bernoulliUpTo_succ_false P.pattern r ht hpat a, ih]
      | true =>
        let s₀ : {s : Fin P.L // P.pattern s = true} := ⟨j, hpat⟩
        let c₀ : ℝ := if a s₀ then r else 1 - r
        have hsum_eq :
            (∑ m : P.Mem, ∑ ref : R, ∑ e' : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
                if e' j = none then
                  ∑ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
                    if matchUpTo P.pattern (t + 1) a (Function.update e' j (some l)) then
                      ∑ x : Fin D, ‖(K l *ᵥ (fun y => v ((y, m), ref, e'))) x‖ ^ 2
                    else 0
                else 0) =
              c₀ * ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
                (if matchUpTo P.pattern t a ω.2.2 then ‖v ω‖ ^ 2 else 0) := by
          rw [hRHS_regroup]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ref _ =>
            Finset.sum_congr rfl fun e' _ => ?_
          by_cases he' : e' j = none
          · rw [if_pos he', if_pos he']
            have hmt : ∀ l,
                matchUpTo P.pattern (t + 1) a (Function.update e' j (some l)) ↔
                  matchUpTo P.pattern t a e' ∧ isActiveBLabel (some l) = a s₀ :=
              matchUpTo_update_true P.pattern ht hpat a e'
            simp_rw [hmt]
            by_cases hm : matchUpTo P.pattern t a e'
            · simp only [hm, true_and, if_true]
              let u : Fin D → ℂ := fun y => v ((y, m), ref, e')
              rw [Fintype.sum_sum_type]
              have hleft : (∑ l : LC.Lab1 k κ,
                  if isActiveBLabel (some (.inl l)) = a s₀ then
                    ∑ x : Fin D, ‖(K (.inl l) *ᵥ u) x‖ ^ 2
                  else 0) = 0 := by
                refine Finset.sum_eq_zero fun l _ => ?_
                have hK0 : K (.inl l) = 0 := by
                  simp [K, Protocol.slotKraus, hpat]
                simp [hK0]
              rw [hleft, zero_add]
              have hright : (∑ l : LC.Lab1 k κ,
                  if isActiveBLabel (some (.inr l)) = a s₀ then
                    ∑ x : Fin D, ‖(K (.inr l) *ᵥ u) x‖ ^ 2
                  else 0) =
                  (star u ⬝ᵥ ((∑ l : LC.Lab1 k κ,
                    if isActiveBLabel (some (.inr l)) = a s₀ then
                      ((LC.boxB1 S pB ηB r θ).kraus l)ᴴ * (LC.boxB1 S pB ηB r θ).kraus l
                    else 0) *ᵥ u)).re := by
                rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
                refine Finset.sum_congr rfl fun l _ => ?_
                have hKl : K (.inr l) = (LC.boxB1 S pB ηB r θ).kraus l := by
                  simp [K, Protocol.slotKraus, hpat, VB]
                rw [hKl]
                by_cases hb : isActiveBLabel (some (.inr l)) = a s₀
                · simp only [hb, if_true]
                  exact sum_normSq_mulVec_eq_re_dotProduct _ u
                · simp [hb]
              rw [hright, sum_activeB_kraus_adj_mul S hpB hηB hr θ (a s₀),
                Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
                LC.LCPurifiedAux.star_dotProduct_self, ← Complex.ofReal_mul, Complex.ofReal_re]
            · simp [hm]
          · simp [he']
        rw [hsum_eq, bernoulliUpTo_succ_true P.pattern r ht hpat a, ih]
        ring
    · have hle : P.L ≤ t := not_lt.mp ht
      have heq_m : ∀ e : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
          matchUpTo P.pattern (t + 1) a e ↔ matchUpTo P.pattern t a e := by
        intro e
        constructor
        · intro h s hs; exact h s (Nat.lt_succ_of_lt hs)
        · intro h s _; exact h s (lt_of_lt_of_le s.1.isLt hle)
      have heq_b : bernoulliUpTo P.pattern r (t + 1) a = bernoulliUpTo P.pattern r t a := by
        rw [bernoulliUpTo_of_ge P.pattern r (le_trans hle (Nat.le_succ t)),
          bernoulliUpTo_of_ge P.pattern r hle]
      rw [heq_b, ← ih]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [LC.history_succ_of_le P VA VB ψ hle]
      exact if_congr (heq_m ω.2.2) rfl rfl

end TCRegimeLowAux

/-- **Exact product Bernoulli distribution of recorded activation strings** (`unequal.tex` `[S4]`,
FL-39): in `LC.final` for the regime-1 boxes, the activation coin of each `B`-slot is recorded in
`Lab1.idle` independently of the input with probability `r`, so the squared norm on the fiber of
activation string `a` is `bernoulliMass r a * ‖ψ‖²`. -/
theorem activation_string_mass {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ)
    (ψ : In × R → ℂ) (a : {s : Fin P.L // P.pattern s = true} → Bool) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ) => actString P.pattern ω.2.2 = a),
        ‖LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ ω‖ ^ 2 =
      LApp.bernoulliMass r a * ∑ x, ‖ψ x‖ ^ 2 := by
  classical
  let VA := (LC.boxA1 S pA ηA θ).iso
  let VB := (LC.boxB1 S pB ηB r θ).iso
  let v := LC.history P VA VB ψ P.L
  have hiff : ∀ e : Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
      actString P.pattern e = a ↔ TCRegimeLowAux.matchUpTo P.pattern P.L a e := by
    intro e
    constructor
    · rintro rfl s _; rfl
    · intro h; funext s; exact h s s.1.isLt
  rw [Finset.sum_filter]
  calc ∑ ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ),
          (if actString P.pattern ω.2.2 = a then ‖LC.final P VA VB ψ ω‖ ^ 2 else 0)
      = ∑ ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ),
          (if TCRegimeLowAux.matchUpTo P.pattern P.L a ω.2.2 then ‖LC.final P VA VB ψ ω‖ ^ 2
           else 0) :=
        Finset.sum_congr rfl fun ω _ => if_congr (hiff ω.2.2) rfl rfl
    _ = ∑ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
          (if TCRegimeLowAux.matchUpTo P.pattern P.L a ω.2.2 then ‖v ω‖ ^ 2 else 0) := by
        have hstep := TCRegimeLowAux.sum_normSq_kron_one_pred P.post P.post_iso
          (TCRegimeLowAux.matchUpTo P.pattern P.L a) v
        convert hstep using 2 with ω
        rw [LC.final_def P VA VB ψ, LC.postOp_mulVec_apply P (LC.history P VA VB ψ P.L) ω.1 ω.2.1 ω.2.2]
    _ = TCRegimeLowAux.bernoulliUpTo P.pattern r P.L a * ∑ x, ‖ψ x‖ ^ 2 :=
        TCRegimeLowAux.history_matchUpTo_mass P S hpA hηA hpB hηB hr θ ψ a P.L
    _ = LApp.bernoulliMass r a * ∑ x, ‖ψ x‖ ^ 2 := by
        rw [TCRegimeLowAux.bernoulliUpTo_of_ge P.pattern r le_rfl a]

/-- **Chernoff discard of excess activation strings** (`unequal.tex` `[S4]`, FL-39): for a protocol
with at most `LP.mB` slots of box `B`, the purified output mass on environments with at least
`3 c N / 2` active `B`-calls is at most `exp(-c N / 12) ‖ψ‖²`. -/
theorem activation_excess_mass_le {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    {cs : LowConsts} (LP : LowParams cs k) (P : Protocol D In Out)
    (hB : P.countB ≤ LP.mB) {R : Type} [Fintype R] [DecidableEq R]
    (S : Sectors k D) (θ : LC.Theta1 k κ) (ψ : In × R → ℂ) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ) =>
          3 * LP.c * (4 : ℝ) ^ k / 2 ≤ (activeCountB P ω.2.2 : ℝ)),
        ‖LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
          (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso ψ ω‖ ^ 2 ≤
      Real.exp (-(LP.c * (4 : ℝ) ^ k / 12)) * ∑ x, ‖ψ x‖ ^ 2 := by
  let badOmegas := Finset.univ.filter
    (fun ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ) =>
      3 * LP.c * (4 : ℝ) ^ k / 2 ≤ (activeCountB P ω.2.2 : ℝ))
  let badStrings := Finset.univ.filter
    (fun a : {s : Fin P.L // P.pattern s = true} → Bool =>
      3 * LP.c * (4 : ℝ) ^ k / 2 ≤ (LApp.coinCount a : ℝ))
  have hmaps : ∀ ω ∈ badOmegas, actString P.pattern ω.2.2 ∈ badStrings := fun ω hω => by
    simp only [badOmegas, badStrings, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω
  have hfib :
      ∑ ω ∈ badOmegas,
          ‖LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
            (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso ψ ω‖ ^ 2 =
        ∑ a ∈ badStrings,
          ∑ ω ∈ Finset.univ.filter
              (fun ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ) => actString P.pattern ω.2.2 = a),
            ‖LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
              (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso ψ ω‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun a ha => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [badOmegas, badStrings, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      show 3 * LP.c * (4 : ℝ) ^ k / 2 ≤ (LApp.coinCount (actString P.pattern ω.2.2) : ℝ)
      rwa [h]
  change ∑ ω ∈ badOmegas, _ ≤ _
  rw [hfib]
  have hmass : ∀ a ∈ badStrings,
      ∑ ω ∈ Finset.univ.filter
          (fun ω : LC.OmegaOut P R (LC.Lab1 k κ) (LC.Lab1 k κ) => actString P.pattern ω.2.2 = a),
          ‖LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
            (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso ψ ω‖ ^ 2 =
        LApp.bernoulliMass LP.r a * ∑ x, ‖ψ x‖ ^ 2 := fun a _ =>
    activation_string_mass P S
      ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
      ⟨LP.r_pos.le, LP.r_le⟩ θ ψ a
  rw [Finset.sum_congr rfl hmass, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (activation_tail LP (by rw [card_slotsB_eq_countB]; exact hB))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end ActivationCoins

/-! ### Two-list low-range bound (`[L27]`, `[S4]`, consumer `LAppSeparateLarge`) -/

section TwoList

/-- Single-test step of `[L27]` / `[S4]`: a `LowTest2` for `LP` with mean `≥ κ π_x` and norms
`≤ C √y` yields `π_x ≤ (4 C / κ) √(y ε)`. -/
theorem pi_le_of_lowTest2 {k D : ℕ} [NeZero D] {S : Sectors k D}
    {cs : LowConsts} (LP : LowParams cs k)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
    (T : LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π)
    {ε κ C : ℝ} (hP : P.ErrLE ε) (hκ : 0 < κ)
    (hmean : κ * LP.pi (LP.retBudget π) ≤ T.mean)
    (hnorm : T.normM + T.normD ≤ C * Real.sqrt (LP.outBudget π)) :
    LP.pi (LP.retBudget π) ≤ (4 * C / κ) * Real.sqrt (LP.outBudget π * ε) := by
  have hy : 0 ≤ LP.outBudget π := by
    cases π
    · exact LP.β_pos.le
    · exact LP.c_pos.le
  have h1 := mean_le_four_sqrt
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩ T hP
  have hmul : κ * LP.pi (LP.retBudget π) ≤ 4 * C * Real.sqrt (LP.outBudget π * ε) :=
    calc κ * LP.pi (LP.retBudget π) ≤ T.mean := hmean
      _ ≤ |T.mean| := le_abs_self _
      _ ≤ 4 * Real.sqrt ε * (T.normM + T.normD) := h1
      _ ≤ 4 * Real.sqrt ε * (C * Real.sqrt (LP.outBudget π)) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 4 * C * (Real.sqrt (LP.outBudget π) * Real.sqrt ε) := by ring
      _ = 4 * C * Real.sqrt (LP.outBudget π * ε) := by rw [← Real.sqrt_mul hy]
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm _ κ]
  exact hmul

/-- **Two-list low-range lower bound** (`regime_low`, master plan 5.1; LApp `[L27]`, `[S4]`):
from `Lemma9TwoList`, there are low-range constants `cs`, `c_low > 0` and `n_low` such that for
every `k`, `D ≥ 6 · 2^k` with `2^k ≥ n_low`, every `LP : LowParams cs k`, and every protocol
with `CountLE LP.mA LP.mB` and `ErrLE ε`, we have `c_low / (LP.β * LP.b ^ 2) ≤ ε`.

Used by `LAppSeparateLarge` with `LP = LApp.Sep.lowParams cs k hMAB h1`. -/
theorem regime_low (h9 : Lemma9TwoList) :
    ∃ (cs : LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n_low ≤ 2 ^ k →
        ∀ (LP : LowParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE LP.mA LP.mB → ∀ ε : ℝ, P.ErrLE ε →
          c_low / (LP.β * LP.b ^ 2) ≤ ε := by
  obtain ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, hmain⟩ := h9
  let A : ℝ := 4 * C / κ
  have hA : 0 < A := by positivity
  have hδ : 0 < cs.δ := cs.δ_pos
  have hγ : 0 < cs.γ := cs.γ_pos
  refine ⟨cs, min (c₀ * cs.δ * cs.γ ^ 2) (cs.δ ^ 2 / A ^ 2), n₉,
    lt_min (by positivity) (by positivity), ?_⟩
  intro k D _ hD hn LP P hcount ε hP
  refine LP.regime_low_arith hA hc₀.le hP.nonneg fun hε => ?_
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn LP P hcount ε hP.nonneg hP hε
  exact ⟨LP.retBudget π, LP.outBudget π, LP.retBudget_outBudget_eq π,
    pi_le_of_lowTest2 LP T hP hκ hmean hnorm⟩

/-- Single-test step of `[L27]` / `[S4]` (family-local): same as `pi_le_of_lowTest2`, requiring
`ErrLEOnFamLow` instead of global `P.ErrLE ε`. -/
theorem pi_le_of_lowTest2_of_error {k D : ℕ} [NeZero D] {S : Sectors k D}
    {cs : LowConsts} (LP : LowParams cs k)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
    (T : LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π)
    {ε κ C : ℝ} (hP : ErrLEOnFamLow P S LP ε) (hκ : 0 < κ)
    (hmean : κ * LP.pi (LP.retBudget π) ≤ T.mean)
    (hnorm : T.normM + T.normD ≤ C * Real.sqrt (LP.outBudget π)) :
    LP.pi (LP.retBudget π) ≤ (4 * C / κ) * Real.sqrt (LP.outBudget π * ε) := by
  have hy : 0 ≤ LP.outBudget π := by
    cases π
    · exact LP.β_pos.le
    · exact LP.c_pos.le
  have h1 := mean_le_four_sqrt_of_error
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩ T hP
  have hmul : κ * LP.pi (LP.retBudget π) ≤ 4 * C * Real.sqrt (LP.outBudget π * ε) :=
    calc κ * LP.pi (LP.retBudget π) ≤ T.mean := hmean
      _ ≤ |T.mean| := le_abs_self _
      _ ≤ 4 * Real.sqrt ε * (T.normM + T.normD) := h1
      _ ≤ 4 * Real.sqrt ε * (C * Real.sqrt (LP.outBudget π)) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 4 * C * (Real.sqrt (LP.outBudget π) * Real.sqrt ε) := by ring
      _ = 4 * C * Real.sqrt (LP.outBudget π * ε) := by rw [← Real.sqrt_mul hy]
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm _ κ]
  exact hmul

/-- **Two-list low-range lower bound (family-local)**: same as `regime_low`, from
`Lemma9TwoListOn` and requiring `ErrLEOnFamLow` instead of global `P.ErrLE ε`. -/
theorem regime_low_of_error (h9 : Lemma9TwoListOn) :
    ∃ (cs : LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_low ≤ 2 ^ k →
        ∀ (LP : LowParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE LP.mA LP.mB → ∀ ε : ℝ, ErrLEOnFamLow P (Sectors.std hD) LP ε →
          c_low / (LP.β * LP.b ^ 2) ≤ ε := by
  obtain ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, hmain⟩ := h9
  let A : ℝ := 4 * C / κ
  have hA : 0 < A := by positivity
  have hδ : 0 < cs.δ := cs.δ_pos
  have hγ : 0 < cs.γ := cs.γ_pos
  refine ⟨cs, min (c₀ * cs.δ * cs.γ ^ 2) (cs.δ ^ 2 / A ^ 2), n₉,
    lt_min (by positivity) (by positivity), ?_⟩
  intro k D _ hD hn LP P hcount ε hP
  have hε0 : 0 ≤ ε := (hP.famLow_errOn LP).nonneg
  refine LP.regime_low_arith hA hc₀.le hε0 fun hε => ?_
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn LP P hcount ε hε0 hP hε
  exact ⟨LP.retBudget π, LP.outBudget π, LP.retBudget_outBudget_eq π,
    pi_le_of_lowTest2_of_error LP T hP hκ hmean hnorm⟩

end TwoList

/-! ### Equal-budget low-range bound and Lemma 4 instance (LC C32, consumer `LCLemma4`) -/

section EqualBudget

/-- **Regime-1 Lemma 4 instance** (`regime1_instance`, LC C32 for C15, master plan 5.1): from
`Lemma9Statement`, for `1 ≤ b ≤ α n`, an alternating protocol `(AB)^m` with `m = b N` and
`P.ErrLE ε` satisfying `b³ ε ≤ c₁` admits a `CenteredTestInstance` with mean at least `κ₁` and
`normD + normM ≤ C₁ b^{3/2}` (obtained by scaling the `LowTest` of Lemma 9 by `p⁻¹ = b / δ`).

Used by `LCLemma4` (`lemma4`). -/
theorem regime1_instance (h9 : Lemma9Statement) :
    ∃ (c₁ κ₁ C₁ α : ℝ) (n₁ : ℕ), 0 < c₁ ∧ 0 < κ₁ ∧ 0 < C₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → b ^ 3 * ε ≤ c₁ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              κ₁ ≤ I.mean ∧ I.normD + I.normM ≤ C₁ * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, γ, α, c₀, κ, C, n₉, hδ, hδ1, hγ, hγ1, hα, hα1, hc₀, hκ, hC, hmain⟩ := h9
  refine ⟨min (c₀ * δ * γ ^ 2) ((κ * δ / (4 * C)) ^ 2), κ / 2, C / δ, α, n₉,
    lt_min (by positivity) (by positivity), half_pos hκ, div_pos hC hδ, hα, hα1, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hP hsmall
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb
  have hε : 0 ≤ ε := hP.nonneg
  have hε_le : ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 := by
    rw [le_div_iff₀ (pow_pos hbpos 3), mul_comm]
    exact hsmall.trans (min_le_left _ _)
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn b m hb hbα hm P hAlt ε hε hP hε_le
  have hp : δ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ.le hbpos.le, div_le_one_of_le₀ (hδ1.trans hb) hbpos.le⟩
  have hη : γ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hγ.le hbpos.le, div_le_one_of_le₀ (hγ1.trans hb) hbpos.le⟩
  have hr : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hsmall_inst : 2 * Real.sqrt ε * (C * Real.sqrt b) ≤ (κ / 2) * (δ / b) := by
    have hsq_b : b ^ 3 * ε ≤ (κ * δ / (4 * C)) ^ 2 := hsmall.trans (min_le_right _ _)
    have hsq : (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 ≤ ((κ / 2) * (δ / b)) ^ 2 := by
      have hl : (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 =
          4 * C ^ 2 / b ^ 2 * (b ^ 3 * ε) := by
        rw [show (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 =
            4 * C ^ 2 * (Real.sqrt ε ^ 2 * Real.sqrt b ^ 2) by ring,
          Real.sq_sqrt hε, Real.sq_sqrt hbpos.le]
        field_simp [hbpos.ne']
      have hr' : 4 * C ^ 2 / b ^ 2 * (κ * δ / (4 * C)) ^ 2 = ((κ / 2) * (δ / b)) ^ 2 := by
        field_simp [hC.ne', hbpos.ne']
        ring
      rw [hl, ← hr']
      exact mul_le_mul_of_nonneg_left hsq_b (by positivity)
    exact le_of_sq_le_sq hsq (by positivity)
  have hsc := scaled_instance_of_lowTest2 hp hη hp hη hr T hP (div_pos hδ hbpos) hmean hnorm
    hsmall_inst
  refine ⟨(T.toCenteredTestInstance hp hη hp hη hr).smul (δ / b)⁻¹, hsc.1, ?_⟩
  refine hsc.2.trans (le_of_eq ?_)
  rw [← TCParamsAux.mul_sqrt_self_eq_rpow hbpos.le]
  field_simp [hδ.ne', hbpos.ne']

/-- **Equal-budget low-range lower bound** (`regime1`, LC §5.4 `LCRegime1`, C32): from
`Lemma9Statement`, for `1 ≤ b ≤ α n`, an alternating protocol `(AB)^m` with `m = b N` and
`P.ErrLE ε` satisfies `c₁ ≤ b³ ε`.

Used by `LCLemma4` (`goallb`). -/
theorem regime1 (h9 : Lemma9Statement) :
    ∃ (c₁ α : ℝ) (n₁ : ℕ), 0 < c₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → c₁ ≤ b ^ 3 * ε := by
  obtain ⟨c₁, κ₁, C₁, α, n₁, hc₁, hκ₁, hC₁, hα, hα1, hmain⟩ := regime1_instance h9
  refine ⟨min c₁ ((κ₁ / (2 * C₁)) ^ 2), α, n₁, lt_min hc₁ (by positivity), hα, hα1, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hP
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb
  by_cases hle : b ^ 3 * ε ≤ c₁
  · obtain ⟨I, hmean, hnorm⟩ := hmain k D hD hn b m hb hbα hm P hAlt ε hP hle
    have hbnd := bound_of_instance I hP hκ₁.le hmean hnorm
    have hrpow : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      calc (b ^ ((3 : ℝ) / 2)) ^ 2
          = (b ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = b ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hbpos.le _ _).symm
        _ = b ^ (3 : ℝ) := by norm_num
        _ = b ^ 3 := Real.rpow_natCast b 3
    have hmul := mul_le_mul_of_nonneg_left hbnd (pow_pos hbpos 3).le
    have heq : b ^ 3 * (κ₁ / (2 * (C₁ * b ^ ((3 : ℝ) / 2)))) ^ 2 = (κ₁ / (2 * C₁)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, hrpow]
      field_simp [hC₁.ne', hbpos.ne']
    rw [heq] at hmul
    exact (min_le_right _ _).trans hmul
  · exact (min_le_left _ _).trans (lt_of_not_ge hle).le

/-- Two-list wrapper for `regime1_instance`. -/
theorem regime1_instance_of_twoList (h9 : Lemma9TwoList) :
    ∃ (c₁ κ₁ C₁ α : ℝ) (n₁ : ℕ), 0 < c₁ ∧ 0 < κ₁ ∧ 0 < C₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → b ^ 3 * ε ≤ c₁ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              κ₁ ≤ I.mean ∧ I.normD + I.normM ≤ C₁ * b ^ ((3 : ℝ) / 2) :=
  regime1_instance (lemma9Statement_of_twoList h9)

/-- Two-list wrapper for `regime1`. -/
theorem regime1_of_twoList (h9 : Lemma9TwoList) :
    ∃ (c₁ α : ℝ) (n₁ : ℕ), 0 < c₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → c₁ ≤ b ^ 3 * ε :=
  regime1 (lemma9Statement_of_twoList h9)

/-- **Regime-1 Lemma 4 instance (family-local)**: same as `regime1_instance`, from
`Lemma9StatementOn` and requiring `ErrLEOnFam1` instead of global `P.ErrLE ε`; also certifies
`I.fam.ErrOn P ε` and `I.fam = LC.fam1Eq (Sectors.std hD) (δ / b) (γ / b) hp hη`. -/
theorem regime1_instance_of_error (h9 : Lemma9StatementOn) :
    ∃ (δ γ c₁ κ₁ C₁ α : ℝ) (n₁ : ℕ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < c₁ ∧ 0 < κ₁ ∧ 0 < C₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ,
              ErrLEOnFam1 (Dat k) P (Sectors.std hD) (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
              b ^ 3 * ε ≤ c₁ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              I.fam.ErrOn P ε ∧
              (∀ (hp : δ / b ∈ Set.Icc (0 : ℝ) 1) (hη : γ / b ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam1Eq (Sectors.std hD) (δ / b) (γ / b) hp hη) ∧
              κ₁ ≤ I.mean ∧ I.normD + I.normM ≤ C₁ * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, γ, α, c₀, κ, C, n₉, hδ, hδ1, hγ, hγ1, hα, hα1, hc₀, hκ, hC, hmain⟩ := h9
  refine ⟨δ, γ, min (c₀ * δ * γ ^ 2) ((κ * δ / (4 * C)) ^ 2), κ / 2, C / δ, α, n₉,
    hδ, hδ1, hγ, hγ1, lt_min (by positivity) (by positivity), half_pos hκ, div_pos hC hδ,
    hα, hα1, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hP hsmall
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb
  have hp : δ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ.le hbpos.le, div_le_one_of_le₀ (hδ1.trans hb) hbpos.le⟩
  have hη : γ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hγ.le hbpos.le, div_le_one_of_le₀ (hγ1.trans hb) hbpos.le⟩
  have hr : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hε : 0 ≤ ε := hP.nonneg hp hη hp hη hr
  have hε_le : ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 := by
    rw [le_div_iff₀ (pow_pos hbpos 3), mul_comm]
    exact hsmall.trans (min_le_left _ _)
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn b m hb hbα hm P hAlt ε hε hP hε_le
  have hsmall_inst : 2 * Real.sqrt ε * (C * Real.sqrt b) ≤ (κ / 2) * (δ / b) := by
    have hsq_b : b ^ 3 * ε ≤ (κ * δ / (4 * C)) ^ 2 := hsmall.trans (min_le_right _ _)
    have hsq : (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 ≤ ((κ / 2) * (δ / b)) ^ 2 := by
      have hl : (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 =
          4 * C ^ 2 / b ^ 2 * (b ^ 3 * ε) := by
        rw [show (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 =
            4 * C ^ 2 * (Real.sqrt ε ^ 2 * Real.sqrt b ^ 2) by ring,
          Real.sq_sqrt hε, Real.sq_sqrt hbpos.le]
        field_simp [hbpos.ne']
      have hr' : 4 * C ^ 2 / b ^ 2 * (κ * δ / (4 * C)) ^ 2 = ((κ / 2) * (δ / b)) ^ 2 := by
        field_simp [hC.ne', hbpos.ne']
        ring
      rw [hl, ← hr']
      exact mul_le_mul_of_nonneg_left hsq_b (by positivity)
    exact le_of_sq_le_sq hsq (by positivity)
  have hsc := scaled_instance_of_lowTest2_of_error hp hη hp hη hr T hP (div_pos hδ hbpos) hmean
    hnorm hsmall_inst
  refine ⟨(T.toCenteredTestInstance hp hη hp hη hr).smul (δ / b)⁻¹,
    hP.fam1_errOn hp hη hp hη hr, fun _ _ => rfl, hsc.1, ?_⟩
  refine hsc.2.trans (le_of_eq ?_)
  rw [← TCParamsAux.mul_sqrt_self_eq_rpow hbpos.le]
  field_simp [hδ.ne', hbpos.ne']

/-- **Equal-budget low-range lower bound (family-local)**: same as `regime1`, from
`Lemma9StatementOn` and requiring `ErrLEOnFam1` instead of global `P.ErrLE ε`. -/
theorem regime1_of_error (h9 : Lemma9StatementOn) :
    ∃ (δ γ c₁ α : ℝ) (n₁ : ℕ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < c₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ,
              ErrLEOnFam1 (Dat k) P (Sectors.std hD) (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
              c₁ ≤ b ^ 3 * ε := by
  obtain ⟨δ, γ, c₁, κ₁, C₁, α, n₁, hδ, hδ1, hγ, hγ1, hc₁, hκ₁, hC₁, hα, hα1, hmain⟩ :=
    regime1_instance_of_error h9
  refine ⟨δ, γ, min c₁ ((κ₁ / (2 * C₁)) ^ 2), α, n₁,
    hδ, hδ1, hγ, hγ1, lt_min hc₁ (by positivity), hα, hα1, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hP
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb
  by_cases hle : b ^ 3 * ε ≤ c₁
  · obtain ⟨I, hIerr, -, hmean, hnorm⟩ := hmain k D hD hn b m hb hbα hm P hAlt ε hP hle
    have hbnd := bound_of_instance_of_error I hIerr hκ₁.le hmean hnorm
    have hrpow : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      calc (b ^ ((3 : ℝ) / 2)) ^ 2
          = (b ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = b ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hbpos.le _ _).symm
        _ = b ^ (3 : ℝ) := by norm_num
        _ = b ^ 3 := Real.rpow_natCast b 3
    have hmul := mul_le_mul_of_nonneg_left hbnd (pow_pos hbpos 3).le
    have heq : b ^ 3 * (κ₁ / (2 * (C₁ * b ^ ((3 : ℝ) / 2)))) ^ 2 = (κ₁ / (2 * C₁)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, hrpow]
      field_simp [hC₁.ne', hbpos.ne']
    rw [heq] at hmul
    exact (min_le_right _ _).trans hmul
  · exact (min_le_left _ _).trans (lt_of_not_ge hle).le

/-- Two-list family-local wrapper for `regime1_instance_of_error`. -/
theorem regime1_instance_of_twoListOn (h9 : Lemma9TwoListOn) :
    ∃ (δ γ c₁ κ₁ C₁ α : ℝ) (n₁ : ℕ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < c₁ ∧ 0 < κ₁ ∧ 0 < C₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ,
              ErrLEOnFam1 (Dat k) P (Sectors.std hD) (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
              b ^ 3 * ε ≤ c₁ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              I.fam.ErrOn P ε ∧
              (∀ (hp : δ / b ∈ Set.Icc (0 : ℝ) 1) (hη : γ / b ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam1Eq (Sectors.std hD) (δ / b) (γ / b) hp hη) ∧
              κ₁ ≤ I.mean ∧ I.normD + I.normM ≤ C₁ * b ^ ((3 : ℝ) / 2) :=
  regime1_instance_of_error (lemma9StatementOn_of_twoListOn h9)

/-- Two-list family-local wrapper for `regime1_of_error`. -/
theorem regime1_of_twoListOn (h9 : Lemma9TwoListOn) :
    ∃ (δ γ c₁ α : ℝ) (n₁ : ℕ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < c₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ,
              ErrLEOnFam1 (Dat k) P (Sectors.std hD) (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
              c₁ ≤ b ^ 3 * ε :=
  regime1_of_error (lemma9StatementOn_of_twoListOn h9)

end EqualBudget

/-! ### Path-0 trace-distance wrappers (for exact-`6n` low-range reduction) -/

section PathZero

/-- Path-0 trace-distance error bound for a protocol `P` on a single pair of boxes `(A, B)`:
every input state `ω` on `(Fin 2 × Fin D) × R` whose target register is supported strictly on
path `.zero` of `S` has output normalized trace distance at most `ε` between `P.channel` and
`fullSwitchChannel`. Matches `V2.PathZeroAccurate` when `P.Implements T`. -/
abbrev PathZeroErrLE {k D : ℕ} (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : Sectors k D) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ω : State ((Fin 2 × Fin D) × R)),
    (∀ i j : (Fin 2 × Fin D) × R,
      (¬ (∃ h u, i.1.2 = S.lvl Path.zero h u) ∨
       ¬ (∃ h u, j.1.2 = S.lvl Path.zero h u)) →
      ω.matrix i j = 0) →
    (((P.channel A B hA hB).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
      (((fullSwitchChannel A B hA hB).prod (Channel.idChannel R)).applyState ω) ≤ ε

/-- Path-0 family-local error bound on the regime-1 family `(boxA1, boxB1)` (reducible `abbrev`
matching `LApp.PathZeroErrOnFam1` definitionally). -/
abbrev PathZeroErrOnFam1 {k D : ℕ} (κ : Type) [Fintype κ] [DecidableEq κ]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D)
    (pA ηA pB ηB r ε : ℝ) : Prop :=
  ∀ (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ),
    PathZeroErrLE P S
      (krausOf (LC.boxA1 S pA ηA θ).iso) (krausOf (LC.boxB1 S pB ηB r θ).iso)
      (krausOf_complete (LC.boxA1_iso S hpA hηA θ))
      (krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)) ε

/-- Path-0 family-local error bound on `LC.famLow S LP`. -/
abbrev PathZeroErrOnFamLow {k D : ℕ} {cs : LowConsts}
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D)
    (LP : LowParams cs k) (ε : ℝ) : Prop :=
  PathZeroErrOnFam1 (Dat k) P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ε

/-- Path-0 equal-budget Lemma 9 interface (definitionally matched by
`LApp.lemma9StatementOn_of_pathZero`). -/
abbrev Lemma9StatementPathZero : Prop :=
  ∃ (δ γ α c₀ κ C : ℝ) (n₉ : ℕ),
    0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
        ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε →
            PathZeroErrOnFam1 (Dat k) P (Sectors.std hD)
              (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
            ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 →
          ∃ (π : Bool) (T : LowTest (Sectors.std hD) (δ / b) (γ / b) P π),
            κ * (δ / b) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt b

/-- Path-0 two-list Lemma 9 interface (definitionally matched by
`LApp.lemma9TwoListOn_of_pathZero`). -/
abbrev Lemma9TwoListPathZero : Prop :=
  ∃ (cs : LowConsts) (c₀ κ C : ℝ) (n₉ : ℕ), 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
      ∀ (LP : LowParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
        P.CountLE LP.mA LP.mB →
        ∀ ε : ℝ, 0 ≤ ε → PathZeroErrOnFamLow P (Sectors.std hD) LP ε →
          ε ≤ c₀ * LP.score →
        ∃ (π : Bool)
          (T : LowTest2 (Sectors.std hD) (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            P π),
          κ * LP.pi (LP.retBudget π) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt (LP.outBudget π)

namespace TCRegimeLowAux

private def pureVecOfNorm {α : Type*} [Fintype α] [DecidableEq α] {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : PureVector α where
  amp := ψ
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    have h : ψ ⬝ᵥ (fun i => star (ψ i)) = star ψ ⬝ᵥ ψ := by
      simp only [dotProduct, Pi.star_apply, mul_comm]
    rw [h, LC.LCPurifiedAux.star_dotProduct_self, hψ, Complex.ofReal_one]

private theorem basisInput_pathZero {k D : ℕ} (S : Sectors k D) (π : Bool)
    (i j : (Fin 2 × Fin D) × LC.Ref k)
    (h : ¬ (∃ h u, i.1.2 = S.lvl Path.zero h u) ∨
         ¬ (∃ h u, j.1.2 = S.lvl Path.zero h u)) :
    (pureVecOfNorm (LC.basisInput_norm S π)).state.matrix i j = 0 := by
  change LC.basisInput S π i * star (LC.basisInput S π j) = 0
  have hzero : ∀ x : (Fin 2 × Fin D) × LC.Ref k,
      ¬ (∃ h u, x.1.2 = S.lvl Path.zero h u) → LC.basisInput S π x = 0 := by
    rintro ⟨⟨C, x⟩, ⟨c, r⟩⟩ hx
    rw [LC.basisInput_apply]
    split_ifs
    · rw [LC.targetVec_apply, if_neg]
      intro heq
      exact hx ⟨r.2, r.1, heq⟩
    · rfl
  rcases h with hi | hj
  · rw [hzero i hi, zero_mul]
  · rw [hzero j hj, star_zero, mul_zero]

private theorem outRefOp_one {D : ℕ} {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    LC.outRefOp P (R := R) LA LB 1 = 1 := by
  ext ⟨⟨o₁, j₁⟩, r₁, e₁⟩ ⟨⟨o₂, j₂⟩, r₂, e₂⟩
  simp only [LC.outRefOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂ ∧ e₁ = e₂
  · rcases hj with ⟨rfl, rfl⟩
    by_cases ho : o₁ = o₂ ∧ r₁ = r₂
    · rcases ho with ⟨rfl, rfl⟩; simp
    · simp [ho]
  · rw [if_neg hj, if_neg]
    intro h
    exact hj ⟨h.1.2, h.2.2⟩

private theorem outRefOp_smul {D : ℕ} {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (c : ℂ) (O : CMatrix ((Fin 2 × Fin D) × R)) :
    LC.outRefOp P LA LB (c • O) = c • LC.outRefOp P LA LB O := by
  ext ⟨⟨o₁, j₁⟩, r₁, e₁⟩ ⟨⟨o₂, j₂⟩, r₂, e₂⟩
  simp only [LC.outRefOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem outRefOp_sub {D : ℕ} {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (A B : CMatrix ((Fin 2 × Fin D) × R)) :
    LC.outRefOp P LA LB (A - B) = LC.outRefOp P LA LB A - LC.outRefOp P LA LB B := by
  ext ⟨⟨o₁, j₁⟩, r₁, e₁⟩ ⟨⟨o₂, j₂⟩, r₂, e₂⟩
  simp only [LC.outRefOp, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

end TCRegimeLowAux

/-- `PathZeroErrOnFam1` implies `0 ≤ ε` whenever the parameters lie in `[0, 1]`. -/
theorem pathZeroErrOnFam1_nonneg {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {S : Sectors k D} {pA ηA pB ηB r ε : ℝ}
    (hP : PathZeroErrOnFam1 κ P S pA ηA pB ηB r ε)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ε := by
  haveI : Nonempty (LC.Theta1 k κ) :=
    ⟨⟨⟨1, 1, 1⟩, ⟨(1, 1), (1, 1)⟩⟩⟩
  have θ : LC.Theta1 k κ := Classical.arbitrary _
  have htd := hP hpA hηA hpB hηB hr θ (LC.Ref k)
    (TCRegimeLowAux.pureVecOfNorm (LC.basisInput_norm S false)).state
    (TCRegimeLowAux.basisInput_pathZero S false)
  exact (State.normalizedTraceDistance_nonneg _ _).trans htd

/-- **No flips, squared norm (path-0)**: same as `no_flips_sq_of_error`, requiring only
`PathZeroErrOnFam1` instead of full-diamond `ErrLEOnFam1`. -/
theorem no_flips_sq_of_pathZero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : PathZeroErrOnFam1 κ P S pA ηA pB ηB r ε)
    (π : Bool) (θ : LC.Theta1 k κ) :
    ∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤ 4 * ε := by
  set C := lowCorr S π θ
  set XX := LC.parityZ S
  set Pm : CMatrix ((Fin 2 × Fin D) × LC.Ref k) := (2⁻¹ : ℂ) • (1 - XX)
  set Q : CMatrix ((Fin 2 × Fin D) × LC.Ref k) := C * Pm * Cᴴ
  have hC : C ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × LC.Ref k) ℂ := lowCorr_mem_unitaryGroup S π θ
  have hXX : XX.IsHermitian := LC.parityZ_isHermitian S
  have hXX2 : XX * XX = 1 := LC.parityZ_mul_self S
  have hPm_herm : Pm.IsHermitian := by
    change Pmᴴ = Pm
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hXX.eq]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
  have hPm_idem : Pm * Pm = Pm := by
    simp only [Pm, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hXX2]
    have h1 : (1 : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) - XX - (XX - 1) = (2 : ℂ) • (1 - XX) := by
      rw [two_smul]; abel
    rw [h1, smul_smul]; norm_num
  have hC_mul : Cᴴ * C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
  have hQ_herm : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPm_herm.eq,
      Matrix.mul_assoc]
  have hQ_idem : Q * Q = Q := by
    calc Q * Q = C * Pm * (Cᴴ * C) * Pm * Cᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = C * (Pm * Pm) * Cᴴ := by rw [hC_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hPm_idem]
  have htd := hP hpA hηA hpB hηB hr θ (LC.Ref k)
    (TCRegimeLowAux.pureVecOfNorm (LC.basisInput_norm S π)).state
    (TCRegimeLowAux.basisInput_pathZero S π)
  have hbound := LC.projector_norm_le_of_td (ψ := LC.basisInput S π)
    (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
    (TCRegimeLowAux.pureVecOfNorm (LC.basisInput_norm S π)).state rfl htd Q hQ_herm hQ_idem
  have hid := LC.ideal1_parityZ_trace_corr S hpA hηA hpB hηB hr π θ hC (lowCorr_mul_parityZ S π θ)
  rw [show Q = C * ((2⁻¹ : ℂ) • (1 - XX)) * Cᴴ from rfl, hid, Complex.zero_re, add_zero] at hbound
  set v := LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
  have hC'_mul : (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C)ᴴ *
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C = 1 := by
    rw [LC.outRefOp_conjTranspose, LC.outRefOp_mul, hC_mul, TCRegimeLowAux.outRefOp_one]
  have hP'_eq : LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) Pm =
      (2⁻¹ : ℂ) • (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) XX) := by
    simp only [Pm, TCRegimeLowAux.outRefOp_smul, TCRegimeLowAux.outRefOp_sub,
      TCRegimeLowAux.outRefOp_one]
  set u := ((2⁻¹ : ℂ) • (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) XX)) *ᵥ
      LC.corr1W P S pA ηA pB ηB r π θ
  have hQ'_mul : LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) Q *ᵥ v =
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u := by
    change LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (C * Pm * Cᴴ) *ᵥ v = _
    rw [← LC.outRefOp_mul, ← LC.outRefOp_mul, ← LC.outRefOp_conjTranspose, hP'_eq,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hnorm : ∑ ω, ‖(LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u) ω‖ ^ 2 =
      ∑ ω, ‖u ω‖ ^ 2 := by
    have h1 : star (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u) ⬝ᵥ
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u) = star u ⬝ᵥ u :=
      calc star (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u) ⬝ᵥ
              (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u)
          = (star u ᵥ* (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C)ᴴ) ⬝ᵥ
              (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u) := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ ((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C)ᴴ *ᵥ
              (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C *ᵥ u)) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star u ⬝ᵥ (((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C)ᴴ *
              LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) C) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ u := by rw [hC'_mul, Matrix.one_mulVec]
    rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self] at h1
    exact_mod_cast h1
  rw [hQ'_mul, hnorm] at hbound
  have hmat :
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) XX - 1 =
        (-2 : ℂ) • ((2⁻¹ : ℂ) •
          (1 - LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) XX)) := by
    rw [smul_smul, show (-2 : ℂ) * (2⁻¹ : ℂ) = -1 by norm_num, neg_one_smul, neg_sub]
  have hterm : ∀ ω,
      ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) XX - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 = 4 * ‖u ω‖ ^ 2 := by
    intro ω
    rw [hmat, Matrix.smul_mulVec]
    change ‖((-2 : ℂ) • u) ω‖ ^ 2 = 4 * ‖u ω‖ ^ 2
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum]
  linarith

/-- **No flips (path-0)**: `‖(Σ - 1) w_π(θ)‖ ≤ 2 √ε` pointwise from `PathZeroErrOnFam1`. -/
theorem no_flips_of_pathZero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : PathZeroErrOnFam1 κ P S pA ηA pB ηB r ε)
    (π : Bool) (θ : LC.Theta1 k κ) :
    Real.sqrt (∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  calc Real.sqrt (∑ ω, ‖((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.parityZ S) - 1) *ᵥ
          LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2)
      ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt (no_flips_sq_of_pathZero S hpA hηA hpB hηB hr hP π θ)
    _ = 2 * Real.sqrt ε := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]

/-- **Inserting `Σ` (path-0)**: same as `sigma_insert_of_error`, requiring only
`PathZeroErrOnFam1`. -/
theorem sigma_insert_of_pathZero {k D : ℕ} {S : Sectors k D} {pA ηA pB ηB r : ℝ}
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε : ℝ}
    (hP : PathZeroErrOnFam1 (Dat k) P S pA ηA pB ηB r ε) :
    |T.signedMean - T.mean| ≤ 2 * Real.sqrt ε * T.normM := by
  let Sop : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k))) :=
    LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S)
  have hSh : Sopᴴ = Sop := by
    change (LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S))ᴴ = _
    rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
  have hMw : Continuous fun θ => T.Mtest θ *ᵥ T.w θ :=
    T.continuous_Mtest.matrix_mulVec T.continuous_w
  have hc1 : Continuous fun θ => (star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ)).re :=
    Complex.continuous_re.comp
      (T.continuous_w.star.dotProduct
        ((continuous_const.matrix_mul T.continuous_Mtest).matrix_mulVec T.continuous_w))
  have hc2 : Continuous fun θ => (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re :=
    Complex.continuous_re.comp (T.continuous_w.star.dotProduct hMw)
  have hsub : T.signedMean - T.mean =
      ∫ θ, (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k)) := by
    change (∫ θ, (star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))) -
        (∫ θ, (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))) = _
    rw [← MeasureTheory.integral_sub (LC.integrable_compact_of_continuous _ hc1)
      (LC.integrable_compact_of_continuous _ hc2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    have hH : (Sop - 1)ᴴ = Sop - 1 := by
      rw [Matrix.conjTranspose_sub, hSh, Matrix.conjTranspose_one]
    rw [← Complex.sub_re]
    congr 1
    calc star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ) -
            star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)
        = star (T.w θ) ⬝ᵥ ((Sop * T.Mtest θ) *ᵥ T.w θ - T.Mtest θ *ᵥ T.w θ) :=
            (dotProduct_sub _ _ _).symm
      _ = star (T.w θ) ⬝ᵥ ((Sop - 1) *ᵥ (T.Mtest θ *ᵥ T.w θ)) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH]
  have hpt : ∀ θ : LC.Theta1 k (Dat k),
      |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| ≤
        (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) := by
    intro θ
    have hnf : Real.sqrt (∑ ω, ‖((Sop - 1) *ᵥ T.w θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε :=
      no_flips_of_pathZero S hpA hηA hpB hηB hr hP π θ
    calc |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re|
        ≤ ‖star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)‖ := Complex.abs_re_le_norm _
      _ ≤ Real.sqrt (∑ ω, ‖((Sop - 1) *ᵥ T.w θ) ω‖ ^ 2) *
            Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
          TCRegimeLowAux.norm_star_dotProduct_le _ _
      _ ≤ (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hnf (Real.sqrt_nonneg _)
  have hc_abs : Continuous fun θ => |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| :=
    (Complex.continuous_re.comp
      ((continuous_const.matrix_mulVec T.continuous_w).star.dotProduct hMw)).abs
  have hc_rhs : Continuous fun θ =>
      (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) :=
    continuous_const.mul (TCRegimeLowAux.continuous_sum_normSq hMw).sqrt
  rw [hsub]
  calc |∫ θ, (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))|
      ≤ ∫ θ, |(star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re| ∂(LC.mu1 k (Dat k)) := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (f := fun θ => (star ((Sop - 1) *ᵥ T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re)
              (μ := LC.mu1 k (Dat k))
    _ ≤ ∫ θ, (2 * Real.sqrt ε) * Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2)
          ∂(LC.mu1 k (Dat k)) :=
        MeasureTheory.integral_mono
          (LC.integrable_compact_of_continuous _ hc_abs)
          (LC.integrable_compact_of_continuous _ hc_rhs) hpt
    _ = 2 * Real.sqrt ε *
          ∫ θ, Real.sqrt (∑ ω, ‖(T.Mtest θ *ᵥ T.w θ) ω‖ ^ 2) ∂(LC.mu1 k (Dat k)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ 2 * Real.sqrt ε * T.normM :=
        mul_le_mul_of_nonneg_left
          (TCRegimeLowAux.integral_sqrt_le_L2 (LC.mu1 k (Dat k)) hMw) (by positivity)

/-- Path-0 version of `scaled_instance_of_lowTest2_of_error`. -/
theorem scaled_instance_of_lowTest2_of_pathZero {k D : ℕ} {S : Sectors k D} {pA ηA pB ηB r : ℝ}
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : LowTest2 S pA ηA pB ηB r P π) {ε μ κ B : ℝ}
    (hP : PathZeroErrOnFam1 (Dat k) P S pA ηA pB ηB r ε)
    (hμ : 0 < μ) (hmean : κ * μ ≤ T.mean) (hnorm : T.normM + T.normD ≤ B)
    (hsmall : 2 * Real.sqrt ε * B ≤ (κ / 2) * μ) :
    κ / 2 ≤ ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).mean ∧
      ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).normD +
        ((T.toCenteredTestInstance hpA hηA hpB hηB hr).smul μ⁻¹).normM ≤ B / μ := by
  have h1 := sigma_insert_of_pathZero hpA hηA hpB hηB hr T hP
  have hD : 0 ≤ T.normD := T.normD_nonneg
  have hε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsig : (κ / 2) * μ ≤ T.signedMean := by
    have hdiff := (abs_sub_le_iff.mp h1).2
    nlinarith
  have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
  rw [CenteredTestInstance.smul_mean, CenteredTestInstance.smul_normD,
    CenteredTestInstance.smul_normM, LowTest2.toCenteredTestInstance_mean,
    LowTest2.toCenteredTestInstance_normD, LowTest2.toCenteredTestInstance_normM,
    abs_of_pos hμinv]
  constructor
  · calc κ / 2 = μ⁻¹ * ((κ / 2) * μ) := by field_simp [hμ.ne']
      _ ≤ μ⁻¹ * T.signedMean := mul_le_mul_of_nonneg_left hsig hμinv.le
  · calc μ⁻¹ * T.normD + μ⁻¹ * T.normM = μ⁻¹ * (T.normM + T.normD) := by ring
      _ ≤ μ⁻¹ * B := mul_le_mul_of_nonneg_left hnorm hμinv.le
      _ = B / μ := (div_eq_inv_mul B μ).symm

/-- **Regime-1 Lemma 4 instance (path-0)**: same as `regime1_instance_of_error`, from
`Lemma9StatementPathZero` and requiring only `PathZeroErrOnFam1` (directly matching
`V2.low_path_reduction_v2`'s `PathZeroAccurate`). -/
theorem regime1_instance_of_pathZero (h9 : Lemma9StatementPathZero) :
    ∃ (δ γ c₁ κ₁ C₁ α : ℝ) (n₁ : ℕ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < c₁ ∧ 0 < κ₁ ∧ 0 < C₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ,
              PathZeroErrOnFam1 (Dat k) P (Sectors.std hD)
                (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
              b ^ 3 * ε ≤ c₁ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              (∀ (hp : δ / b ∈ Set.Icc (0 : ℝ) 1) (hη : γ / b ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam1Eq (Sectors.std hD) (δ / b) (γ / b) hp hη) ∧
              κ₁ ≤ I.mean ∧ I.normD + I.normM ≤ C₁ * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, γ, α, c₀, κ, C, n₉, hδ, hδ1, hγ, hγ1, hα, hα1, hc₀, hκ, hC, hmain⟩ := h9
  refine ⟨δ, γ, min (c₀ * δ * γ ^ 2) ((κ * δ / (4 * C)) ^ 2), κ / 2, C / δ, α, n₉,
    hδ, hδ1, hγ, hγ1, lt_min (by positivity) (by positivity), half_pos hκ, div_pos hC hδ,
    hα, hα1, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hP hsmall
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb
  have hp : δ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ.le hbpos.le, div_le_one_of_le₀ (hδ1.trans hb) hbpos.le⟩
  have hη : γ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hγ.le hbpos.le, div_le_one_of_le₀ (hγ1.trans hb) hbpos.le⟩
  have hr : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hε : 0 ≤ ε := pathZeroErrOnFam1_nonneg hP hp hη hp hη hr
  have hε_le : ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 := by
    rw [le_div_iff₀ (pow_pos hbpos 3), mul_comm]
    exact hsmall.trans (min_le_left _ _)
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn b m hb hbα hm P hAlt ε hε hP hε_le
  have hsmall_inst : 2 * Real.sqrt ε * (C * Real.sqrt b) ≤ (κ / 2) * (δ / b) := by
    have hsq_b : b ^ 3 * ε ≤ (κ * δ / (4 * C)) ^ 2 := hsmall.trans (min_le_right _ _)
    have hsq : (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 ≤ ((κ / 2) * (δ / b)) ^ 2 := by
      have hl : (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 =
          4 * C ^ 2 / b ^ 2 * (b ^ 3 * ε) := by
        rw [show (2 * Real.sqrt ε * (C * Real.sqrt b)) ^ 2 =
            4 * C ^ 2 * (Real.sqrt ε ^ 2 * Real.sqrt b ^ 2) by ring,
          Real.sq_sqrt hε, Real.sq_sqrt hbpos.le]
        field_simp [hbpos.ne']
      have hr' : 4 * C ^ 2 / b ^ 2 * (κ * δ / (4 * C)) ^ 2 = ((κ / 2) * (δ / b)) ^ 2 := by
        field_simp [hC.ne', hbpos.ne']
        ring
      rw [hl, ← hr']
      exact mul_le_mul_of_nonneg_left hsq_b (by positivity)
    exact le_of_sq_le_sq hsq (by positivity)
  have hsc := scaled_instance_of_lowTest2_of_pathZero hp hη hp hη hr T hP (div_pos hδ hbpos)
    hmean hnorm hsmall_inst
  refine ⟨(T.toCenteredTestInstance hp hη hp hη hr).smul (δ / b)⁻¹,
    fun _ _ => rfl, hsc.1, ?_⟩
  refine hsc.2.trans (le_of_eq ?_)
  rw [← TCParamsAux.mul_sqrt_self_eq_rpow hbpos.le]
  field_simp [hδ.ne', hbpos.ne']

end PathZero

end

end Indefinite.TC
