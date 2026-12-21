import Indefinite.LCPhase
import Indefinite.LCTableG
import Indefinite.LCOrders
import Indefinite.LCSlope

/-!
# Regime 2 (high range): `eq:rotation`, `[H34]`/`[S5]`, padding, and Lemma 4 (`TCRegimeHigh`)

Tier C shared module, wave 4 (master plan Tier C outline, Part 5.1, row `TCRegimeHigh`).
Imports the Tier C modules `LCPhase`, `LCTableG`, `LCOrders` and `LCSlope` only.  Merges LC's
`LCRegime2` (equal budgets, C46, Lemma 4) and LApp's `LAppRegimeHigh` (two lists, `[H34]` and
`[S5]`, Theorem 6) in the unified two-list form (master plan R5).

**Paper.**
* Appendix B (`sections/force.tex`, `sec:follow`, after Lemma `lem:adaptive`): combining
  eq. `(phase)` (`LCPhase`), the cancellation table `a_first = κ Re E T + O(b^{3/2} √ε)`
  (`LCTableG`), eq. `(transfer-orders)` `a_first = (1 - p) a_second + O(b^{3/2} √ε)` (`LCOrders`),
  and the centered `U`-test eq. `(backward)` on `a_second` (`LCOrders`) yields:
  * `a_second ≥ 3/64` when `b³ ε` is sufficiently small, giving Lemma 4 (`lem:backward`) and
    `eq:goallb` in the high range `b ≥ n`;
  * eq. `(rotation)`, `|Re E T| ≲ b^{3/2} √ε`.
* Appendix F (`sections/unequal.tex`, `app:separate`, "When the longer list supports sampling"):
  in the remaining range (`β b > N` or `β > α n / 2`), raise both budgets to `β' = max(β, n)`,
  `b' = max(b, n)` when `β > α n / 2` (cost `(2 / α)³` in `β b²`), rename the larger box `A`
  (`P.relabel`), and combine eq. `(phase)` with the two-list eq. `(rotation)` (norm scale `b √β`)
  to obtain `1 ≲ √(b ε / p) + b √(β ε)`, hence `ε ≳ 1 / (β b²)`.

**Plan.**  Tier C outline Part 3.3, Part 3.5 (`Lemma10TwoList`, `Lemma10Statement`),
Part 4 resolution R5, Part 5.1 row `TCRegimeHigh`, and Part 7 issues P42–P44 (FL-10, FL20, FL29,
FL41).  Source plans: lower-bound outline C46, C48 and §5.4 `LCRegime2` (`regime2`,
`regime2_instance`); lower-bound appendix outline `[H33]`, `[H34]`, `[S5]` and §5.4 `LAppRegimeHigh`
(`regime_high`, padding `β' = max(β, n)`, `b' = max(b, n)`, box relabelling).

## Consumers

* `LAppSeparateLarge` (`SeparateLargeStatement`, `[S3]`–`[S6]`): calls `regime_high h10` (with
  `HP = LApp.Sep.highParams csH csL.α_le_one k hMAB h2` and `P.relabel`) — or `regime_high_s5 h10`
  directly — to obtain `c_high / (HP.β * HP.b ^ 2) ≤ ε`.
* `LCLemma4` (`lemma4` and `goallb`, LC C15–C16): calls `regime2_instance h10` (for Lemma 4's
  `CenteredTestInstance` with mean `≥ 3/64` and `normD + normM ≤ C₂ b^{3/2}`, both for `b ≥ n` and
  for the padded middle range `α n < b < n` at `b' = n`) and `regime2 h10` (for `c₂ ≤ b³ ε` in
  `b ≥ n`), or the `_of_twoList` wrappers.

## Contents

* **Calibration bound:** `three_quarters_le_one_sub_inv_four_pow` and
  `three_quarters_le_highParams_κ` (`3 / 4 ≤ 1 - 1 / 4^k` for `2 ≤ 2^k`).
* **Single-`WeightData` assembly (C48 / `[H33]`–`[H34]`):** `eq_rotation` and
  `eq_rotation_twoList` (`|Re E T| ≤ (32 / 3) B √ε`, combining `LCTableG.a_first_bound` and
  `LCOrders.eq_rotation_of_a_first`), `phase_le_rotation_twoList`, `bound_of_weightData_twoList`
  (feeding `HighParams.h34_arith`), `a_second_ge_of_weightData` (`3 / 64 ≤ W.aSecond`), and
  `centeredTestInstance_of_weightData` (via `LC.U_centeredTestInstance`).
* **Two-list high-range bounds, padding and relabelling (`[H34]`, `[S5]`):**
  `regime_high_instance`, **`regime_high`**, `regime_high_relabel`, **`regime_high_pad`**
  (`HighParams.pad`: `β' = max(β, 2^k)`, `b' = max(b, 2^k)`), `regime_high_pad_cost`, and
  `regime_high_s5`.
* **Equal-budget high-range bound and Lemma 4 instance (LC C46):** **`regime2_instance`**,
  **`regime2`**, and the one-line two-list wrappers `regime2_instance_of_twoList` and
  `regime2_of_twoList`.

## Proof routes

The following eight lemmas give the main steps.

1. `phase_le_rotation_twoList`: apply `LC.phase_re_ET HP.p_pos (by linarith [HP.p_le_half]) W
   HP.b_pos.le hP hW hA` to get `(1 - HP.p) * (1 / 2 - 2 * C * √(HP.b * ε / HP.p)) ≤ W.ET.re`.
   Since `0 < C` gives `2 * C ≤ (32 / 3) * C`, `0 ≤ 1 - HP.p` (`HP.half_le_one_sub_p`), and
   `0 ≤ √(HP.b * ε / HP.p)`, the LHS is at most `W.ET.re`; chain with `le_abs_self W.ET.re` and
   `eq_rotation_twoList HP W hk hP hF hS` (reassociating `(32 / 3) * C * ...`).
2. `a_second_ge_of_weightData`: apply `LC.phase_re_ET hp0 (by linarith) W hb hP hW hA`,
   `LC.a_first_bound W hP ⟨hp0.le, by linarith⟩ hF`, and
   `LC.transfer_orders_le W hP ⟨hp0.le, by linarith⟩ hF hS`.  From `1 / 2 ≤ 1 - p` and `hphase`,
   `1 / 8 ≤ W.ET.re`; from `three_quarters_le_one_sub_inv_four_pow hk`,
   `3 / 32 - 2 * B * √ε ≤ W.aFirst`; from `transfer_orders_le`,
   `3 / 32 - 6 * B * √ε ≤ (1 - p) * W.aSecond`; from `hord`, `3 / 64 ≤ (1 - p) * W.aSecond`.
   Since `0 < 1 - p ≤ 1`, `W.aSecond ≥ 0` (by `nlinarith`), hence `(1 - p) * W.aSecond ≤ W.aSecond`.
3. `regime_high_instance`: unpack `h10` to `(cs, c₀, C, n₁₀, hc₀, hC, hmain)`.  Set
   `c_inst := min c₀ (min (cs.δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2))`, `C_inst := C`,
   `n_high := max n₁₀ 2`.  From `HP.β * HP.b ^ 2 * ε ≤ c_inst`, obtain `ε ≤ c₀ / (HP.β * HP.b ^ 2)`
   (`le_div_iff₀`) and apply `hmain` to get `W`.  Check `2 * C * √(HP.b * ε / HP.p) ≤ 1 / 4`
   (rewriting `HP.b * ε / HP.p = HP.β * HP.b ^ 2 * ε / cs.δ` and squaring) and
   `C * (HP.b * √HP.β) * √ε ≤ 1 / 128` (squaring, using `Real.sq_sqrt`).  Conclude with
   `centeredTestInstance_of_weightData`.
4. `regime_high`: unpack `h10` to `(cs, c₀, C, n₁₀, hc₀, hC, hmain)`.  Set
   `c_high := min c₀ (cs.δ / (64 * ((32 / 3) * C) ^ 2))`, `n_high := max n₁₀ 2`.  Case split on
   `le_or_gt ε (c₀ / (HP.β * HP.b ^ 2))`: in the small-`ε` case, apply `hmain` and
   `bound_of_weightData_twoList` (`div_le_div_of_nonneg_right` with `min_le_right`); in the
   large-`ε` case, `c_high / (HP.β * HP.b ^ 2) ≤ c₀ / (HP.β * HP.b ^ 2) ≤ ε`.
5. `regime_high_pad_cost`: since `0 < α ≤ 1`, `1 ≤ 2 / α`; from `α * 2^k / 2 < β`, get
   `2^k ≤ (2 / α) * β ≤ (2 / α) * b` (`le_div_iff₀`, `div_lt_iff₀`).  Hence
   `max β (2^k) ≤ (2 / α) * β` and `max b (2^k) ≤ (2 / α) * b` (both `β, b > 0`); multiply and
   square (`pow_le_pow_left₀`, `mul_le_mul`).
6. `regime_high_s5`: unpack `regime_high h10` to `(cs, c_high, n_high, hc, hmain)`.  Split on
   `by_cases hβ : α * 2 ^ k / 2 < β`.  If `hβ`, build `HP := HighParams.pad cs k β b m ℓ …`, apply
   `hmain` to `P.relabel` (`hcount.relabel.mono HighParams.le_pad_m HighParams.le_pad_ℓ`,
   `hP.relabel`), and combine with `regime_high_pad_cost hα hα1 hβb hβ`.  If `¬ hβ`, then
   `β ≤ α * 2^k / 2 ≤ 2^k / 2` and `(4 : ℝ) ^ k ≤ β * b` (from `hreg.resolve_right hβ`), giving
   `2^k ≤ b` (`TCParamsAux.four_pow_eq_sq`); construct `HP : HighParams cs k` without padding,
   apply `hmain` to `P.relabel`, and note `(α / 2) ^ 3 ≤ 1`.
7. `regime2_instance`: unpack `h10` to `(δ, c₀, C, n₁₀, hδ0, hδhalf, hc₀, hC, hmain)`.  Set
   `c₂ := min c₀ (min (δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2))`, `C₂ := C`, `n₂ := max n₁₀ 2`.
   For `b ≥ 2^k ≥ 2`, `0 < δ / b ^ 2 ≤ 1 / 2`, `(δ / b ^ 2) * b = δ / b`, and
   `b ^ 3 * ε ≤ c₂` gives `ε ≤ c₀ / b ^ 3`, `2 * C * √(b * ε / (δ / b ^ 2)) ≤ 1 / 4`, and
   `(C * b ^ ((3 : ℝ) / 2)) * √ε ≤ 1 / 128` (using `(b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3`,
   `Real.rpow_mul` / `TCParamsAux.mul_sqrt_self_eq_rpow`).  Conclude with
   `centeredTestInstance_of_weightData`.
8. `regime2`: unpack `regime2_instance h10` to `(c₂, C₂, n₂, hc₂, hC₂, hinst)` and set
   `c₂' := min c₂ (((3 : ℝ) / 64 / (2 * C₂)) ^ 2)`.  If `b ^ 3 * ε ≤ c₂`, apply `bound_of_instance`
   to the instance `I` from `hinst` and multiply by `b ^ 3` using `(b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3`;
   otherwise `c₂' ≤ c₂ < b ^ 3 * ε`.

Private helpers go in the namespace `Indefinite.TC.TCRegimeHighAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.TC

noncomputable section

/-! ### Calibration constant lower bound (`3 / 4 ≤ κ`) -/

section CalibrationBound

/-- For `n = 2 ^ k ≥ 2` (i.e. `k ≥ 1`), the calibration constant `κ = 1 - 1 / 4 ^ k` satisfies
`3 / 4 ≤ 1 - 1 / 4 ^ k`. -/
theorem three_quarters_le_one_sub_inv_four_pow {k : ℕ} (hk : 2 ≤ 2 ^ k) :
    (3 : ℝ) / 4 ≤ 1 - 1 / (4 : ℝ) ^ k := by
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
  have hinv : 1 / (4 : ℝ) ^ k ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) h4
  linarith

/-- For `HP : HighParams cs k` with `2 ≤ 2 ^ k`, `3 / 4 ≤ HP.κ`. -/
theorem three_quarters_le_highParams_κ {cs : HighConsts} {k : ℕ} (HP : HighParams cs k)
    (hk : 2 ≤ 2 ^ k) : (3 : ℝ) / 4 ≤ HP.κ :=
  three_quarters_le_one_sub_inv_four_pow hk

end CalibrationBound

/-! ### `eq:rotation` (C48 / `[H33]`) and single-`WeightData` assembly -/

section WeightDataBounds

variable {k D : ℕ} [NeZero D] {S : Sectors k D}
  {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- **C48 (`eq:rotation`, LApp `[H33]`, generic norm scale `B`)**: combining
`LCTableG.a_first_bound` with `LCOrders.eq_rotation_of_a_first` for `n = 2 ^ k ≥ 2` yields
`|Re E T| ≤ (32 / 3) B √ε`. -/
theorem eq_rotation {p : ℝ} (W : LC.WeightData S p P) {ε B : ℝ}
    (hk : 2 ≤ 2 ^ k) (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B) :
    |W.ET.re| ≤ (32 / 3) * B * Real.sqrt ε :=
  LC.eq_rotation_of_a_first W hP hp (three_quarters_le_one_sub_inv_four_pow hk)
    (LC.a_first_bound W hP hp hF) hF hS

/-- **C48 (`eq:rotation`, LApp `[H33]`, two-list `HighParams` form)**: with norm scale
`C · b √β`, `|Re E T| ≤ (32 / 3) C (b √β) √ε`. -/
theorem eq_rotation_twoList {cs : HighConsts} (HP : HighParams cs k)
    (W : LC.WeightData S HP.p P) {ε C : ℝ} (hk : 2 ≤ 2 ^ k) (hP : P.ErrLE ε)
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.ET.re| ≤ (32 / 3) * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [mul_assoc] using eq_rotation W hk hP (LC.highP_mem_Icc HP) hF hS

/-- Combining `LCPhase.phase_re_ET` (`eq:phase`) with `eq_rotation_twoList` (`eq:rotation`), in the
exact shape required by `HighParams.h34_arith` with `A = (32 / 3) * C`. -/
theorem phase_le_rotation_twoList {cs : HighConsts} (HP : HighParams cs k)
    (W : LC.WeightData S HP.p P) {ε C : ℝ} (hk : 2 ≤ 2 ^ k) (hC : 0 < C) (hP : P.ErrLE ε)
    (hA : HP.p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (HP.p * HP.b))
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    (1 - HP.p) * (1 / 2 - ((32 / 3) * C) * Real.sqrt (HP.b * ε / HP.p)) ≤
      ((32 / 3) * C) * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  have hph := LC.phase_re_ET HP.p_pos (by linarith [HP.p_le_half]) W HP.b_pos.le hP hW hA
  have h1p0 : 0 ≤ 1 - HP.p := by linarith [HP.p_le_half]
  have hcoef : 2 * C ≤ (32 / 3) * C := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt (HP.b * ε / HP.p) := Real.sqrt_nonneg _
  have hinner : 1 / 2 - ((32 / 3) * C) * Real.sqrt (HP.b * ε / HP.p) ≤
      1 / 2 - 2 * C * Real.sqrt (HP.b * ε / HP.p) := by nlinarith
  have hrot := eq_rotation_twoList HP W hk hP hF hS
  calc (1 - HP.p) * (1 / 2 - ((32 / 3) * C) * Real.sqrt (HP.b * ε / HP.p))
      ≤ (1 - HP.p) * (1 / 2 - 2 * C * Real.sqrt (HP.b * ε / HP.p)) :=
        mul_le_mul_of_nonneg_left hinner h1p0
    _ ≤ W.ET.re := hph
    _ ≤ |W.ET.re| := le_abs_self _
    _ ≤ (32 / 3) * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := hrot

/-- **Single-`WeightData` `[H34]` bound**: any `WeightData` satisfying the conclusions of Lemma 10′
for `HP : HighParams cs k` (with `2 ≤ 2 ^ k` and `0 < C`) forces
`cs.δ / (64 * ((32 / 3) * C) ^ 2) / (HP.β * HP.b ^ 2) ≤ ε`. -/
theorem bound_of_weightData_twoList {cs : HighConsts} (HP : HighParams cs k)
    (W : LC.WeightData S HP.p P) {ε C : ℝ} (hk : 2 ≤ 2 ^ k) (hC : 0 < C) (hP : P.ErrLE ε)
    (hA : HP.p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (HP.p * HP.b))
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    cs.δ / (64 * ((32 / 3) * C) ^ 2) / (HP.β * HP.b ^ 2) ≤ ε :=
  HP.h34_arith (by positivity) hP.nonneg
    (phase_le_rotation_twoList HP W hk hC hP hA hW hF hS)

/-- **Lower bound on `W.aSecond` (LC C46 steps 2–4, for `regime_high_instance` and
`regime2_instance`)**: combining `LCPhase.phase_re_ET`, `LCTableG.a_first_bound`, and
`LCOrders.transfer_orders_le` for `2 ≤ 2 ^ k` and `0 < p ≤ 1 / 2` gives `3 / 64 ≤ W.aSecond` once
`2 C √(b ε / p) ≤ 1 / 4` and `B √ε ≤ 1 / 128`. -/
theorem a_second_ge_of_weightData {p : ℝ} (W : LC.WeightData S p P) {ε C b B : ℝ}
    (hk : 2 ≤ 2 ^ k) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hb : 0 ≤ b)
    (hP : P.ErrLE ε) (hA : p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B)
    (hphase : 2 * C * Real.sqrt (b * ε / p) ≤ 1 / 4) (hord : B * Real.sqrt ε ≤ 1 / 128) :
    (3 : ℝ) / 64 ≤ W.aSecond := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have h1p_half : (1 : ℝ) / 2 ≤ 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le_one : 1 - p ≤ 1 := by linarith
  have hph := LC.phase_re_ET hp0 (by linarith) W hb hP hW hA
  have hET : (1 : ℝ) / 8 ≤ W.ET.re := by nlinarith
  have hκ : (3 : ℝ) / 4 ≤ 1 - 1 / (4 : ℝ) ^ k := three_quarters_le_one_sub_inv_four_pow hk
  have haf : |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re| ≤ 2 * B * Real.sqrt ε :=
    LC.a_first_bound W hP hp hF
  have haf_lo : (3 : ℝ) / 32 - 2 * B * Real.sqrt ε ≤ W.aFirst := by
    have hmul : (3 : ℝ) / 32 ≤ (1 - 1 / (4 : ℝ) ^ k) * W.ET.re := by nlinarith
    linarith [neg_le_of_abs_le haf]
  have htr : |W.aFirst - (1 - p) * W.aSecond| ≤ 4 * B * Real.sqrt ε :=
    LC.transfer_orders_le W hP hp hF hS
  have hmul_lo : (3 : ℝ) / 64 ≤ (1 - p) * W.aSecond := by
    have htr_hi : W.aFirst - (1 - p) * W.aSecond ≤ 4 * B * Real.sqrt ε :=
      (le_abs_self _).trans htr
    linarith
  have hsec_nonneg : 0 ≤ W.aSecond := by nlinarith
  nlinarith

/-- Packaging `a_second_ge_of_weightData` as a `CenteredTestInstance` (via
`LC.U_centeredTestInstance`, order *second*, `U`-variation): mean at least `3 / 64` and
`normD + normM ≤ B`. -/
theorem centeredTestInstance_of_weightData {p : ℝ} (W : LC.WeightData S p P) {ε C b B : ℝ}
    (hk : 2 ≤ 2 ^ k) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hb : 0 ≤ b)
    (hP : P.ErrLE ε) (hA : p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B)
    (hphase : 2 * C * Real.sqrt (b * ε / p) ≤ 1 / 4) (hord : B * Real.sqrt ε ≤ 1 / 128) :
    (3 : ℝ) / 64 ≤ (LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩).mean ∧
      (LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩).normD +
        (LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩).normM ≤ B := by
  refine ⟨?_, ?_⟩
  · rw [LC.U_centeredTestInstance_mean]
    exact a_second_ge_of_weightData W hk hp0 hp_half hb hP hA hW hF hS hphase hord
  · rw [LC.U_centeredTestInstance_normD_add_normM]
    exact hS

end WeightDataBounds

/-! ### Two-list high-range lower bound, padding, and relabelling (`[H34]`, `[S5]`) -/

section TwoList

/-- **Two-list regime-2 centered-test instance**: from `Lemma10TwoList`, whenever
`HP.β * HP.b ^ 2 * ε ≤ c_inst` for a protocol with `CountLE HP.m HP.ℓ` and `ErrLE ε`, there is a
`CenteredTestInstance` with mean at least `3 / 64` and `normD + normM ≤ C_inst (HP.b √HP.β)`. -/
theorem regime_high_instance (h10 : Lemma10TwoList) :
    ∃ (cs : HighConsts) (c_inst C_inst : ℝ) (n_high : ℕ), 0 < c_inst ∧ 0 < C_inst ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.m HP.ℓ → ∀ ε : ℝ, P.ErrLE ε → HP.β * HP.b ^ 2 * ε ≤ c_inst →
          ∃ I : CenteredTestInstance (Sectors.std hD) P,
            (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C_inst * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h10
  refine ⟨cs, min c₀ (min (cs.δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2)), C, max n₁₀ 2,
    lt_min hc₀ (lt_min (div_pos cs.δ_pos (by positivity)) (by positivity)), hC, ?_⟩
  intro k D _ hD hn HP P hcount ε hP hsmall
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hk : 2 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hε : 0 ≤ ε := hP.nonneg
  have hβb2 : 0 < HP.β * HP.b ^ 2 := mul_pos HP.β_pos (pow_pos HP.b_pos 2)
  have hεc0 : ε ≤ c₀ / (HP.β * HP.b ^ 2) :=
    (le_div_iff₀' hβb2).2 (hsmall.trans (min_le_left _ _))
  obtain ⟨W, hA, hW, hS, hF⟩ := hmain k D hD hn10 HP P hcount ε hε hP hεc0
  have hphase : 2 * C * Real.sqrt (HP.b * ε / HP.p) ≤ 1 / 4 := by
    have hδ : HP.β * HP.b ^ 2 * ε ≤ cs.δ / (64 * C ^ 2) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hratio : HP.b * ε / HP.p = HP.β * HP.b ^ 2 * ε / cs.δ := by
      unfold HighParams.p
      field_simp [cs.δ_pos.ne', HP.β_pos.ne', HP.b_pos.ne']
    have hsq : (2 * C * Real.sqrt (HP.b * ε / HP.p)) ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg HP.b_pos.le hε) HP.p_pos.le), hratio]
      have hdiv : HP.β * HP.b ^ 2 * ε / cs.δ ≤ 1 / (64 * C ^ 2) := by
        rw [div_le_div_iff₀ cs.δ_pos (by positivity : (0 : ℝ) < 64 * C ^ 2), one_mul]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * C ^ 2)).mp hδ
      calc (2 * C) ^ 2 * (HP.β * HP.b ^ 2 * ε / cs.δ)
          ≤ (2 * C) ^ 2 * (1 / (64 * C ^ 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((1 : ℝ) / 4) ^ 2 := by field_simp [hC.ne']; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hord : C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε ≤ 1 / 128 := by
    have h128 : HP.β * HP.b ^ 2 * ε ≤ (1 / (128 * C)) ^ 2 :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : (C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε) ^ 2 ≤ ((1 : ℝ) / 128) ^ 2 := by
      calc (C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε) ^ 2
          = C ^ 2 * (HP.b ^ 2 * (Real.sqrt HP.β) ^ 2 * (Real.sqrt ε) ^ 2) := by ring
        _ = C ^ 2 * (HP.β * HP.b ^ 2 * ε) := by
            rw [Real.sq_sqrt HP.β_pos.le, Real.sq_sqrt hε]; ring
        _ ≤ C ^ 2 * (1 / (128 * C)) ^ 2 := mul_le_mul_of_nonneg_left h128 (by positivity)
        _ = ((1 : ℝ) / 128) ^ 2 := by field_simp [hC.ne']
    exact le_of_sq_le_sq hsq (by norm_num)
  exact ⟨LC.U_centeredTestInstance W ⟨HP.p_pos.le, by linarith [HP.p_le_half]⟩,
    centeredTestInstance_of_weightData W hk HP.p_pos HP.p_le_half HP.b_pos.le hP hA hW hF hS
      hphase hord⟩

/-- **Two-list high-range lower bound** (`regime_high`, master plan 5.1; LApp `[H34]`, `[S5]`):
from `Lemma10TwoList`, there are high-range constants `cs`, `c_high > 0` and `n_high` such that
for every `k`, `D ≥ 6 · 2^k` with `2^k ≥ n_high`, every `HP : HighParams cs k`, and every
protocol with `CountLE HP.m HP.ℓ` (marked box first) and `ErrLE ε`, we have
`c_high / (HP.β * HP.b ^ 2) ≤ ε`.

Used by `LAppSeparateLarge` with `HP = LApp.Sep.highParams csH csL.α_le_one k hMAB h2` and the
relabelled protocol `P.relabel`. -/
theorem regime_high (h10 : Lemma10TwoList) :
    ∃ (cs : HighConsts) (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.m HP.ℓ → ∀ ε : ℝ, P.ErrLE ε →
          c_high / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h10
  refine ⟨cs, min c₀ (cs.δ / (64 * ((32 / 3) * C) ^ 2)), max n₁₀ 2,
    lt_min hc₀ (div_pos cs.δ_pos (by positivity)), ?_⟩
  intro k D _ hD hn HP P hcount ε hP
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hk : 2 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hβb2 : 0 < HP.β * HP.b ^ 2 := mul_pos HP.β_pos (pow_pos HP.b_pos 2)
  rcases le_or_gt ε (c₀ / (HP.β * HP.b ^ 2)) with hle | hgt
  · obtain ⟨W, hA, hW, hS, hF⟩ := hmain k D hD hn10 HP P hcount ε hP.nonneg hP hle
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hβb2.le).trans
      (bound_of_weightData_twoList HP W hk hC hP hA hW hF hS)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hβb2.le).trans hgt.le

/-- **Box-relabelled two-list high-range lower bound** (`[S5]`, shorter list first): for a protocol
with `CountLE HP.ℓ HP.m` (as in Theorem 6 before renaming the larger box `A`), relabelling the
boxes (`P.relabel`) gives `c_high / (HP.β * HP.b ^ 2) ≤ ε`. -/
theorem regime_high_relabel (h10 : Lemma10TwoList) :
    ∃ (cs : HighConsts) (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.ℓ HP.m → ∀ ε : ℝ, P.ErrLE ε →
          c_high / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨cs, c_high, n_high, hc, hmain⟩ := regime_high h10
  exact ⟨cs, c_high, n_high, hc, fun k D _ hD hn HP P hcount ε hP =>
    hmain k D hD hn HP P.relabel hcount.relabel ε hP.relabel⟩

/-- **Padded two-list high-range lower bound** (master plan 5.1, `[S5]` padding `β' = max(β, n)`,
`b' = max(b, n)` via `HighParams.pad`): for any `1 ≤ β ≤ b` with `m = b N`, `ℓ = β N` and any
protocol with `CountLE m ℓ` and `ErrLE ε`, raising both budgets to at least `n N` yields
`c_high / (max β (2^k) * (max b (2^k)) ^ 2) ≤ ε`. -/
theorem regime_high_pad (h10 : Lemma10TwoList) :
    ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n_high ≤ 2 ^ k →
        ∀ (β b : ℝ) (m ℓ : ℕ), 1 ≤ β → β ≤ b → (m : ℝ) = b * 4 ^ k → (ℓ : ℝ) = β * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE m ℓ →
            ∀ ε : ℝ, P.ErrLE ε →
            c_high / (max β (2 ^ k) * (max b (2 ^ k)) ^ 2) ≤ ε := by
  obtain ⟨cs, c_high, n_high, hc, hmain⟩ := regime_high h10
  refine ⟨c_high, n_high, hc, fun k D _ hD hn β b m ℓ hβ hβb hm hℓ P hcount ε hP => ?_⟩
  let HP := HighParams.pad cs k β b m ℓ hβ hβb hm hℓ
  simpa [HP] using hmain k D hD hn HP P (hcount.mono HighParams.le_pad_m HighParams.le_pad_ℓ) ε hP

/-- **`[S5]` padding cost** (generic real budgets): when `0 < α ≤ 1`, `β ≤ b`, and
`α · 2^k / 2 < β`, padding to `β' = max(β, 2^k)` and `b' = max(b, 2^k)` increases `β b²` by at
most `(2 / α)³`. -/
theorem regime_high_pad_cost {α β b : ℝ} {k : ℕ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβb : β ≤ b) (hβ : α * 2 ^ k / 2 < β) :
    max β (2 ^ k) * (max b (2 ^ k)) ^ 2 ≤ (2 / α) ^ 3 * (β * b ^ 2) := by
  have h2α : 1 ≤ 2 / α := (one_le_div hα).2 (by linarith)
  have hβ0 : 0 < β := lt_trans (by positivity) hβ
  have hb0 : 0 < b := lt_of_lt_of_le hβ0 hβb
  have h2k_β : (2 : ℝ) ^ k ≤ (2 / α) * β := by
    have hmul : (2 : ℝ) ^ k * α ≤ 2 * β := by linarith
    have hdiv : (2 : ℝ) ^ k ≤ (2 * β) / α := (le_div_iff₀ hα).2 hmul
    simpa [div_mul_eq_mul_div] using hdiv
  have h2k_b : (2 : ℝ) ^ k ≤ (2 / α) * b :=
    h2k_β.trans (mul_le_mul_of_nonneg_left hβb (by positivity))
  have hmβ : max β (2 ^ k) ≤ (2 / α) * β :=
    max_le (le_mul_of_one_le_left hβ0.le h2α) h2k_β
  have hmb : max b (2 ^ k) ≤ (2 / α) * b :=
    max_le (le_mul_of_one_le_left hb0.le h2α) h2k_b
  have hmb2 : (max b (2 ^ k)) ^ 2 ≤ ((2 / α) * b) ^ 2 :=
    pow_le_pow_left₀ (le_trans hb0.le (le_max_left _ _)) hmb 2
  calc max β (2 ^ k) * (max b (2 ^ k)) ^ 2
      ≤ ((2 / α) * β) * ((2 / α) * b) ^ 2 :=
        mul_le_mul hmβ hmb2 (sq_nonneg _) (by positivity)
    _ = (2 / α) ^ 3 * (β * b ^ 2) := by ring

/-- **Full `[S5]` regime-2 lower bound** (combining `β b ≥ N`, padding `β' = max(β, n)`,
`b' = max(b, n)` when `β > α n / 2`, and box relabelling): for any `0 < α ≤ 1`, any
`1 ≤ β ≤ b` with `ℓ = β N`, `m = b N` in the regime-2 region `4^k ≤ β b ∨ α · 2^k / 2 < β`, and
any protocol with `CountLE ℓ m` (shorter list first) and `ErrLE ε`,
`c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤ ε`. -/
theorem regime_high_s5 (h10 : Lemma10TwoList) :
    ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ {α : ℝ}, 0 < α → α ≤ 1 →
        ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n_high ≤ 2 ^ k →
          ∀ (β b : ℝ) (ℓ m : ℕ), 1 ≤ β → β ≤ b →
            (ℓ : ℝ) = β * 4 ^ k → (m : ℝ) = b * 4 ^ k →
            ((4 : ℝ) ^ k ≤ β * b ∨ α * 2 ^ k / 2 < β) →
            ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE ℓ m →
              ∀ ε : ℝ, P.ErrLE ε →
              c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤ ε := by
  obtain ⟨cs, c_high, n_high, hc, hmain⟩ := regime_high h10
  refine ⟨c_high, n_high, hc, fun {α} hα hα1 k D _ hD hn β b ℓ m hβ hβb hℓ hm hreg P hcount ε hP => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hb0 : 0 < b := lt_of_lt_of_le hβ0 hβb
  have hβb2 : 0 < β * b ^ 2 := mul_pos hβ0 (pow_pos hb0 2)
  by_cases hβ2 : α * 2 ^ k / 2 < β
  · let HP := HighParams.pad cs k β b m ℓ hβ hβb hm hℓ
    have hlow : c_high / (max β (2 ^ k) * (max b (2 ^ k)) ^ 2) ≤ ε := by
      simpa [HP] using hmain k D hD hn HP P.relabel
        (hcount.relabel.mono HighParams.le_pad_m HighParams.le_pad_ℓ) ε hP.relabel
    have hcost := regime_high_pad_cost hα hα1 hβb hβ2
    have hpad_pos : 0 < max β (2 ^ k) * (max b (2 ^ k)) ^ 2 :=
      mul_pos (lt_of_lt_of_le hβ0 (le_max_left _ _))
        (pow_pos (lt_of_lt_of_le hb0 (le_max_left _ _)) 2)
    have hstep : c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤
        c_high / (max β (2 ^ k) * (max b (2 ^ k)) ^ 2) := by
      have heq : c_high * (α / 2) ^ 3 / (β * b ^ 2) =
          c_high / ((2 / α) ^ 3 * (β * b ^ 2)) := by
        field_simp [hα.ne', hβb2.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left hc.le hpad_pos hcost
    exact hstep.trans hlow
  · have hN : (4 : ℝ) ^ k ≤ β * b := hreg.resolve_right hβ2
    have hβ_le : β ≤ (2 : ℝ) ^ k := by
      have h1 : β ≤ α * 2 ^ k / 2 := not_lt.mp hβ2
      nlinarith [hα1, (by positivity : (0 : ℝ) ≤ 2 ^ k)]
    have hn_le_b : (2 : ℝ) ^ k ≤ b := by
      have hsq : (2 : ℝ) ^ k * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * b := by
        calc (2 : ℝ) ^ k * (2 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := (sq _).symm
          _ = (4 : ℝ) ^ k := (TCParamsAux.four_pow_eq_sq k).symm
          _ ≤ β * b := hN
          _ ≤ (2 : ℝ) ^ k * b := mul_le_mul_of_nonneg_right hβ_le hb0.le
      exact le_of_mul_le_mul_left hsq (by positivity)
    let HP : HighParams cs k := ⟨β, b, m, ℓ, hn_le_b, hN, hβ, hβb, hm, hℓ⟩
    have hlow : c_high / (β * b ^ 2) ≤ ε :=
      hmain k D hD hn HP P.relabel hcount.relabel ε hP.relabel
    have hfac : (α / 2) ^ 3 ≤ 1 := by
      have : α / 2 ≤ 1 := by linarith
      exact pow_le_one₀ (by positivity) this
    have hstep : c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤ c_high / (β * b ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le hfac) hβb2.le
    exact hstep.trans hlow

end TwoList

/-! ### Equal-budget high-range bound and Lemma 4 instance (LC C46, consumer `LCLemma4`) -/

section EqualBudget

/-- **Regime-2 Lemma 4 instance** (`regime2_instance`, LC C46 for C15, master plan 5.1): from
`Lemma10Statement`, for `b ≥ 2 ^ k`, an alternating protocol `(AB)^m` with `m = b N` and
`P.ErrLE ε` satisfying `b³ ε ≤ c₂` admits a `CenteredTestInstance` (order *second*, `U`-test) with
mean at least `3 / 64` and `normD + normM ≤ C₂ b^{3/2}`.

Used by `LCLemma4` (`lemma4`), both for `b ≥ n` and (after padding to `m' = n N`) for the middle
range `α n < b < n`. -/
theorem regime2_instance (h10 : Lemma10Statement) :
    ∃ (c₂ C₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → b ^ 3 * ε ≤ c₂ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, c₀, C, n₁₀, hδ0, hδhalf, hc₀, hC, hmain⟩ := h10
  refine ⟨min c₀ (min (δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2)), C, max n₁₀ 2,
    lt_min hc₀ (lt_min (div_pos hδ0 (by positivity)) (by positivity)), hC, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hP hsmall
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hk : 2 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb
  have hp0 : 0 < δ / b ^ 2 := div_pos hδ0 (pow_pos hb0 2)
  have hp_half : δ / b ^ 2 ≤ 1 / 2 := (div_le_self hδ0.le (one_le_pow₀ hb1)).trans hδhalf
  have hε : 0 ≤ ε := hP.nonneg
  have hεc0 : ε ≤ c₀ / b ^ 3 :=
    (le_div_iff₀' (pow_pos hb0 3)).2 (hsmall.trans (min_le_left _ _))
  obtain ⟨W, hA, hW, hS, hF⟩ := hmain k D hD hn10 b m hb hm P hAlt ε hε hP hεc0
  have hpb : (δ / b ^ 2) * b = δ / b := by field_simp [hb0.ne']
  rw [← hpb] at hW
  have hphase : 2 * C * Real.sqrt (b * ε / (δ / b ^ 2)) ≤ 1 / 4 := by
    have hδ : b ^ 3 * ε ≤ δ / (64 * C ^ 2) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hratio : b * ε / (δ / b ^ 2) = b ^ 3 * ε / δ := by field_simp [hδ0.ne', hb0.ne']
    have hsq : (2 * C * Real.sqrt (b * ε / (δ / b ^ 2))) ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hb0.le hε) hp0.le), hratio]
      have hdiv : b ^ 3 * ε / δ ≤ 1 / (64 * C ^ 2) := by
        rw [div_le_div_iff₀ hδ0 (by positivity : (0 : ℝ) < 64 * C ^ 2), one_mul]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * C ^ 2)).mp hδ
      calc (2 * C) ^ 2 * (b ^ 3 * ε / δ)
          ≤ (2 * C) ^ 2 * (1 / (64 * C ^ 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((1 : ℝ) / 4) ^ 2 := by field_simp [hC.ne']; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hord : C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε ≤ 1 / 128 := by
    have h128 : b ^ 3 * ε ≤ (1 / (128 * C)) ^ 2 :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq32 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hsq : (C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε) ^ 2 ≤ ((1 : ℝ) / 128) ^ 2 := by
      calc (C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε) ^ 2
          = C ^ 2 * ((b ^ ((3 : ℝ) / 2)) ^ 2 * (Real.sqrt ε) ^ 2) := by ring
        _ = C ^ 2 * (b ^ 3 * ε) := by rw [hsq32, Real.sq_sqrt hε]
        _ ≤ C ^ 2 * (1 / (128 * C)) ^ 2 := mul_le_mul_of_nonneg_left h128 (by positivity)
        _ = ((1 : ℝ) / 128) ^ 2 := by field_simp [hC.ne']
    exact le_of_sq_le_sq hsq (by norm_num)
  exact ⟨LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩,
    centeredTestInstance_of_weightData W hk hp0 hp_half hb0.le hP hA hW hF hS hphase hord⟩

/-- **Equal-budget high-range lower bound** (`regime2`, LC §5.4 `LCRegime2`, C46): from
`Lemma10Statement`, for `b ≥ 2 ^ k`, an alternating protocol `(AB)^m` with `m = b N` and
`P.ErrLE ε` satisfies `c₂ ≤ b³ ε`.

Used by `LCLemma4` (`goallb`). -/
theorem regime2 (h10 : Lemma10Statement) :
    ∃ (c₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → c₂ ≤ b ^ 3 * ε := by
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, hinst⟩ := regime2_instance h10
  refine ⟨min c₂ (((3 : ℝ) / 64 / (2 * C₂)) ^ 2), n₂,
    lt_min hc₂ (by positivity), ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hP
  rcases le_or_gt (b ^ 3 * ε) c₂ with hle | hgt
  · obtain ⟨I, hmean, hnorm⟩ := hinst k D hD hn b m hb hm P hAlt ε hP hle
    have hbnd := bound_of_instance I hP (by norm_num) hmean hnorm
    have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
    have hsq32 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hdiv : ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 ≤ b ^ 3 * ε := by
      have h1 : ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 / b ^ 3 ≤ ε := by
        calc ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 / b ^ 3
            = ((3 : ℝ) / 64 / (2 * (C₂ * b ^ ((3 : ℝ) / 2)))) ^ 2 := by
              rw [← hsq32]; ring
          _ ≤ ε := hbnd
      exact (div_le_iff₀' (pow_pos hb0 3)).mp h1
    exact (min_le_right _ _).trans hdiv
  · exact (min_le_left _ _).trans hgt.le

/-- Two-list wrapper for `regime2_instance`. -/
theorem regime2_instance_of_twoList (h10 : Lemma10TwoList) :
    ∃ (c₂ C₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → b ^ 3 * ε ≤ c₂ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2) :=
  regime2_instance (lemma10Statement_of_twoList h10)

/-- Two-list wrapper for `regime2`. -/
theorem regime2_of_twoList (h10 : Lemma10TwoList) :
    ∃ (c₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, P.ErrLE ε → c₂ ≤ b ^ 3 * ε :=
  regime2 (lemma10Statement_of_twoList h10)

end EqualBudget

/-! ### Family-local regime-2 bounds (`*_of_error`, `*_of_twoListOn`) -/

section FamilyLocal

variable {k D : ℕ} [NeZero D] {S : Sectors k D}
  {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- **C48 (`eq:rotation`, generic norm scale `B`, family-local)**: from `ErrLEOnFam2Zero P S p ε`,
`|Re E T| ≤ (32 / 3) B √ε`. -/
theorem eq_rotation_of_error {p : ℝ} (W : LC.WeightData S p P) {ε B : ℝ}
    (hk : 2 ≤ 2 ^ k) (hP : ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B) :
    |W.ET.re| ≤ (32 / 3) * B * Real.sqrt ε :=
  LC.eq_rotation_of_a_first_of_error W hP hp (three_quarters_le_one_sub_inv_four_pow hk)
    (LC.a_first_bound_of_error W hP hp hF) hF hS

/-- **C48 (`eq:rotation`, two-list `HighParams` form, family-local)**: from
`ErrLEOnFam2Zero P S HP.p ε`, `|Re E T| ≤ (32 / 3) C (b √β) √ε`. -/
theorem eq_rotation_twoList_of_error {cs : HighConsts} (HP : HighParams cs k)
    (W : LC.WeightData S HP.p P) {ε C : ℝ} (hk : 2 ≤ 2 ^ k) (hP : ErrLEOnFam2Zero P S HP.p ε)
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.ET.re| ≤ (32 / 3) * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [mul_assoc] using eq_rotation_of_error W hk hP (LC.highP_mem_Icc HP) hF hS

/-- Combining `LCPhase.phase_re_ET_of_error` with `eq_rotation_twoList_of_error` under
`ErrLEOnFam2Zero P S HP.p ε`. -/
theorem phase_le_rotation_twoList_of_error {cs : HighConsts} (HP : HighParams cs k)
    (W : LC.WeightData S HP.p P) {ε C : ℝ} (hk : 2 ≤ 2 ^ k) (hC : 0 < C)
    (hP : ErrLEOnFam2Zero P S HP.p ε)
    (hA : HP.p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (HP.p * HP.b))
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    (1 - HP.p) * (1 / 2 - ((32 / 3) * C) * Real.sqrt (HP.b * ε / HP.p)) ≤
      ((32 / 3) * C) * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  have hph := LC.phase_re_ET_of_error HP.p_pos (by linarith [HP.p_le_half]) W HP.b_pos.le hP hW hA
  have h1p0 : 0 ≤ 1 - HP.p := by linarith [HP.p_le_half]
  have hcoef : 2 * C ≤ (32 / 3) * C := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt (HP.b * ε / HP.p) := Real.sqrt_nonneg _
  have hinner : 1 / 2 - ((32 / 3) * C) * Real.sqrt (HP.b * ε / HP.p) ≤
      1 / 2 - 2 * C * Real.sqrt (HP.b * ε / HP.p) := by nlinarith
  have hrot := eq_rotation_twoList_of_error HP W hk hP hF hS
  calc (1 - HP.p) * (1 / 2 - ((32 / 3) * C) * Real.sqrt (HP.b * ε / HP.p))
      ≤ (1 - HP.p) * (1 / 2 - 2 * C * Real.sqrt (HP.b * ε / HP.p)) :=
        mul_le_mul_of_nonneg_left hinner h1p0
    _ ≤ W.ET.re := hph
    _ ≤ |W.ET.re| := le_abs_self _
    _ ≤ (32 / 3) * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := hrot

/-- **Single-`WeightData` `[H34]` bound (family-local)**: under `ErrLEOnFam2Zero P S HP.p ε`. -/
theorem bound_of_weightData_twoList_of_error {cs : HighConsts} (HP : HighParams cs k)
    (W : LC.WeightData S HP.p P) {ε C : ℝ} (hk : 2 ≤ 2 ^ k) (hC : 0 < C)
    (hP : ErrLEOnFam2Zero P S HP.p ε)
    (hA : HP.p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (HP.p * HP.b))
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    cs.δ / (64 * ((32 / 3) * C) ^ 2) / (HP.β * HP.b ^ 2) ≤ ε :=
  HP.h34_arith (by positivity) (hP.nonneg (LC.highP_mem_Icc HP))
    (phase_le_rotation_twoList_of_error HP W hk hC hP hA hW hF hS)

/-- **Lower bound on `W.aSecond` (family-local)**: under `ErrLEOnFam2Zero P S p ε`. -/
theorem a_second_ge_of_weightData_of_error {p : ℝ} (W : LC.WeightData S p P) {ε C b B : ℝ}
    (hk : 2 ≤ 2 ^ k) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hb : 0 ≤ b)
    (hP : ErrLEOnFam2Zero P S p ε) (hA : p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B)
    (hphase : 2 * C * Real.sqrt (b * ε / p) ≤ 1 / 4) (hord : B * Real.sqrt ε ≤ 1 / 128) :
    (3 : ℝ) / 64 ≤ W.aSecond := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have h1p_half : (1 : ℝ) / 2 ≤ 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le_one : 1 - p ≤ 1 := by linarith
  have hph := LC.phase_re_ET_of_error hp0 (by linarith) W hb hP hW hA
  have hET : (1 : ℝ) / 8 ≤ W.ET.re := by nlinarith
  have hκ : (3 : ℝ) / 4 ≤ 1 - 1 / (4 : ℝ) ^ k := three_quarters_le_one_sub_inv_four_pow hk
  have haf : |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re| ≤ 2 * B * Real.sqrt ε :=
    LC.a_first_bound_of_error W hP hp hF
  have haf_lo : (3 : ℝ) / 32 - 2 * B * Real.sqrt ε ≤ W.aFirst := by
    have hmul : (3 : ℝ) / 32 ≤ (1 - 1 / (4 : ℝ) ^ k) * W.ET.re := by nlinarith
    linarith [neg_le_of_abs_le haf]
  have htr : |W.aFirst - (1 - p) * W.aSecond| ≤ 4 * B * Real.sqrt ε :=
    LC.transfer_orders_le_of_error W hP hp hF hS
  have hmul_lo : (3 : ℝ) / 64 ≤ (1 - p) * W.aSecond := by
    have htr_hi : W.aFirst - (1 - p) * W.aSecond ≤ 4 * B * Real.sqrt ε :=
      (le_abs_self _).trans htr
    linarith
  have hsec_nonneg : 0 ≤ W.aSecond := by nlinarith
  nlinarith

/-- Packaging `a_second_ge_of_weightData_of_error` as a `CenteredTestInstance`. -/
theorem centeredTestInstance_of_weightData_of_error {p : ℝ} (W : LC.WeightData S p P) {ε C b B : ℝ}
    (hk : 2 ≤ 2 ^ k) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hb : 0 ≤ b)
    (hP : ErrLEOnFam2Zero P S p ε) (hA : p / 2 ≤ W.aStar) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B)
    (hphase : 2 * C * Real.sqrt (b * ε / p) ≤ 1 / 4) (hord : B * Real.sqrt ε ≤ 1 / 128) :
    (3 : ℝ) / 64 ≤ (LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩).mean ∧
      (LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩).normD +
        (LC.U_centeredTestInstance W ⟨hp0.le, by linarith⟩).normM ≤ B := by
  refine ⟨?_, ?_⟩
  · rw [LC.U_centeredTestInstance_mean]
    exact a_second_ge_of_weightData_of_error W hk hp0 hp_half hb hP hA hW hF hS hphase hord
  · rw [LC.U_centeredTestInstance_normD_add_normM]
    exact hS

/-- **Two-list regime-2 centered-test instance (family-local)**: from `Lemma10TwoListOn` and
`ErrLEOnFam2 P (Sectors.std hD) HP.p ε`, also certifying `I.fam.ErrOn P ε` and `I.fam = LC.fam2`. -/
theorem regime_high_instance_of_error (h10 : Lemma10TwoListOn) :
    ∃ (cs : HighConsts) (c_inst C_inst : ℝ) (n_high : ℕ), 0 < c_inst ∧ 0 < C_inst ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.m HP.ℓ → ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) HP.p ε →
          HP.β * HP.b ^ 2 * ε ≤ c_inst →
          ∃ I : CenteredTestInstance (Sectors.std hD) P,
            I.fam.ErrOn P ε ∧
            (∀ (hp : HP.p ∈ Set.Icc (0 : ℝ) 1),
              I.fam = LC.fam2 (Sectors.std hD) HP.p 0 0 0 hp ⟨by norm_num, by norm_num⟩) ∧
            (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C_inst * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h10
  refine ⟨cs, min c₀ (min (cs.δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2)), C, max n₁₀ 2,
    lt_min hc₀ (lt_min (div_pos cs.δ_pos (by positivity)) (by positivity)), hC, ?_⟩
  intro k D _ hD hn HP P hcount ε hP hsmall
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hk : 2 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hpIcc : HP.p ∈ Set.Icc (0 : ℝ) 1 := LC.highP_mem_Icc HP
  have hε : 0 ≤ ε := hP.nonneg hpIcc
  have hβb2 : 0 < HP.β * HP.b ^ 2 := mul_pos HP.β_pos (pow_pos HP.b_pos 2)
  have hεc0 : ε ≤ c₀ / (HP.β * HP.b ^ 2) :=
    (le_div_iff₀' hβb2).2 (hsmall.trans (min_le_left _ _))
  obtain ⟨W, hA, hW, hS, hF⟩ := hmain k D hD hn10 HP P hcount ε hε hP hεc0
  have hphase : 2 * C * Real.sqrt (HP.b * ε / HP.p) ≤ 1 / 4 := by
    have hδ : HP.β * HP.b ^ 2 * ε ≤ cs.δ / (64 * C ^ 2) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hratio : HP.b * ε / HP.p = HP.β * HP.b ^ 2 * ε / cs.δ := by
      unfold HighParams.p
      field_simp [cs.δ_pos.ne', HP.β_pos.ne', HP.b_pos.ne']
    have hsq : (2 * C * Real.sqrt (HP.b * ε / HP.p)) ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg HP.b_pos.le hε) HP.p_pos.le), hratio]
      have hdiv : HP.β * HP.b ^ 2 * ε / cs.δ ≤ 1 / (64 * C ^ 2) := by
        rw [div_le_div_iff₀ cs.δ_pos (by positivity : (0 : ℝ) < 64 * C ^ 2), one_mul]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * C ^ 2)).mp hδ
      calc (2 * C) ^ 2 * (HP.β * HP.b ^ 2 * ε / cs.δ)
          ≤ (2 * C) ^ 2 * (1 / (64 * C ^ 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((1 : ℝ) / 4) ^ 2 := by field_simp [hC.ne']; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hord : C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε ≤ 1 / 128 := by
    have h128 : HP.β * HP.b ^ 2 * ε ≤ (1 / (128 * C)) ^ 2 :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : (C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε) ^ 2 ≤ ((1 : ℝ) / 128) ^ 2 := by
      calc (C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε) ^ 2
          = C ^ 2 * (HP.b ^ 2 * (Real.sqrt HP.β) ^ 2 * (Real.sqrt ε) ^ 2) := by ring
        _ = C ^ 2 * (HP.β * HP.b ^ 2 * ε) := by
            rw [Real.sq_sqrt HP.β_pos.le, Real.sq_sqrt hε]; ring
        _ ≤ C ^ 2 * (1 / (128 * C)) ^ 2 := mul_le_mul_of_nonneg_left h128 (by positivity)
        _ = ((1 : ℝ) / 128) ^ 2 := by field_simp [hC.ne']
    exact le_of_sq_le_sq hsq (by norm_num)
  have hinst := centeredTestInstance_of_weightData_of_error W hk HP.p_pos HP.p_le_half
    HP.b_pos.le hP.toZero hA hW hF hS hphase hord
  exact ⟨LC.U_centeredTestInstance W ⟨HP.p_pos.le, by linarith [HP.p_le_half]⟩,
    hP.toZero.fam2_errOn ⟨HP.p_pos.le, by linarith [HP.p_le_half]⟩,
    fun _ => rfl, hinst.1, hinst.2⟩

/-- **Two-list high-range lower bound (family-local)**: from `Lemma10TwoListOn` and
`ErrLEOnFam2 P (Sectors.std hD) HP.p ε`. -/
theorem regime_high_of_error (h10 : Lemma10TwoListOn) :
    ∃ (cs : HighConsts) (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.m HP.ℓ → ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) HP.p ε →
          c_high / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h10
  refine ⟨cs, min c₀ (cs.δ / (64 * ((32 / 3) * C) ^ 2)), max n₁₀ 2,
    lt_min hc₀ (div_pos cs.δ_pos (by positivity)), ?_⟩
  intro k D _ hD hn HP P hcount ε hP
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hk : 2 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hβb2 : 0 < HP.β * HP.b ^ 2 := mul_pos HP.β_pos (pow_pos HP.b_pos 2)
  rcases le_or_gt ε (c₀ / (HP.β * HP.b ^ 2)) with hle | hgt
  · obtain ⟨W, hA, hW, hS, hF⟩ :=
      hmain k D hD hn10 HP P hcount ε (hP.nonneg (LC.highP_mem_Icc HP)) hP hle
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hβb2.le).trans
      (bound_of_weightData_twoList_of_error HP W hk hC hP.toZero hA hW hF hS)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hβb2.le).trans hgt.le

/-- **Box-relabelled two-list high-range lower bound (family-local)**: from `Lemma10TwoListOn` and
`ErrLEOnFam2Swap P (Sectors.std hD) HP.p ε`. -/
theorem regime_high_relabel_of_error (h10 : Lemma10TwoListOn) :
    ∃ (cs : HighConsts) (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.ℓ HP.m → ∀ ε : ℝ, ErrLEOnFam2Swap P (Sectors.std hD) HP.p ε →
          c_high / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨cs, c_high, n_high, hc, hmain⟩ := regime_high_of_error h10
  exact ⟨cs, c_high, n_high, hc, fun k D _ hD hn HP P hcount ε hP =>
    hmain k D hD hn HP P.relabel hcount.relabel ε hP.relabel⟩

/-- **Padded two-list high-range lower bound (family-local)**: from `Lemma10TwoListOn` and
`ErrLEOnFam2 P (Sectors.std hD) p ε` at the padded mark probability. -/
theorem regime_high_pad_of_error (h10 : Lemma10TwoListOn) :
    ∃ (cs : HighConsts) (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
        ∀ (β b : ℝ) (m ℓ : ℕ), 1 ≤ β → β ≤ b → (m : ℝ) = b * 4 ^ k → (ℓ : ℝ) = β * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE m ℓ →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (cs.δ / (max β (2 ^ k) * max b (2 ^ k))) ε →
            c_high / (max β (2 ^ k) * (max b (2 ^ k)) ^ 2) ≤ ε := by
  obtain ⟨cs, c_high, n_high, hc, hmain⟩ := regime_high_of_error h10
  refine ⟨cs, c_high, n_high, hc, fun k D _ hD hn β b m ℓ hβ hβb hm hℓ P hcount ε hP => ?_⟩
  let HP := HighParams.pad cs k β b m ℓ hβ hβb hm hℓ
  simpa [HP] using hmain k D hD hn HP P (hcount.mono HighParams.le_pad_m HighParams.le_pad_ℓ) ε hP

/-- **Full `[S5]` regime-2 lower bound (family-local)**: from `Lemma10TwoListOn` and
`∀ p, ErrLEOnFam2Swap P (Sectors.std hD) p ε`. -/
theorem regime_high_s5_of_error (h10 : Lemma10TwoListOn) :
    ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ {α : ℝ}, 0 < α → α ≤ 1 →
        ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
          ∀ (β b : ℝ) (ℓ m : ℕ), 1 ≤ β → β ≤ b →
            (ℓ : ℝ) = β * 4 ^ k → (m : ℝ) = b * 4 ^ k →
            ((4 : ℝ) ^ k ≤ β * b ∨ α * 2 ^ k / 2 < β) →
            ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE ℓ m →
              ∀ ε : ℝ, (∀ p : ℝ, ErrLEOnFam2Swap P (Sectors.std hD) p ε) →
              c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤ ε := by
  obtain ⟨cs, c_high, n_high, hc, hmain⟩ := regime_high_of_error h10
  refine ⟨c_high, n_high, hc, fun {α} hα hα1 k D _ hD hn β b ℓ m hβ hβb hℓ hm hreg P hcount ε hP => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hb0 : 0 < b := lt_of_lt_of_le hβ0 hβb
  have hβb2 : 0 < β * b ^ 2 := mul_pos hβ0 (pow_pos hb0 2)
  by_cases hβ2 : α * 2 ^ k / 2 < β
  · let HP := HighParams.pad cs k β b m ℓ hβ hβb hm hℓ
    have hlow : c_high / (max β (2 ^ k) * (max b (2 ^ k)) ^ 2) ≤ ε := by
      simpa [HP] using hmain k D hD hn HP P.relabel
        (hcount.relabel.mono HighParams.le_pad_m HighParams.le_pad_ℓ) ε (hP HP.p).relabel
    have hcost := regime_high_pad_cost hα hα1 hβb hβ2
    have hpad_pos : 0 < max β (2 ^ k) * (max b (2 ^ k)) ^ 2 :=
      mul_pos (lt_of_lt_of_le hβ0 (le_max_left _ _))
        (pow_pos (lt_of_lt_of_le hb0 (le_max_left _ _)) 2)
    have hstep : c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤
        c_high / (max β (2 ^ k) * (max b (2 ^ k)) ^ 2) := by
      have heq : c_high * (α / 2) ^ 3 / (β * b ^ 2) =
          c_high / ((2 / α) ^ 3 * (β * b ^ 2)) := by
        field_simp [hα.ne', hβb2.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left hc.le hpad_pos hcost
    exact hstep.trans hlow
  · have hN : (4 : ℝ) ^ k ≤ β * b := hreg.resolve_right hβ2
    have hβ_le : β ≤ (2 : ℝ) ^ k := by
      have h1 : β ≤ α * 2 ^ k / 2 := not_lt.mp hβ2
      nlinarith [hα1, (by positivity : (0 : ℝ) ≤ 2 ^ k)]
    have hn_le_b : (2 : ℝ) ^ k ≤ b := by
      have hsq : (2 : ℝ) ^ k * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * b := by
        calc (2 : ℝ) ^ k * (2 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := (sq _).symm
          _ = (4 : ℝ) ^ k := (TCParamsAux.four_pow_eq_sq k).symm
          _ ≤ β * b := hN
          _ ≤ (2 : ℝ) ^ k * b := mul_le_mul_of_nonneg_right hβ_le hb0.le
      exact le_of_mul_le_mul_left hsq (by positivity)
    let HP : HighParams cs k := ⟨β, b, m, ℓ, hn_le_b, hN, hβ, hβb, hm, hℓ⟩
    have hlow : c_high / (β * b ^ 2) ≤ ε :=
      hmain k D hD hn HP P.relabel hcount.relabel ε (hP HP.p).relabel
    have hfac : (α / 2) ^ 3 ≤ 1 := by
      have : α / 2 ≤ 1 := by linarith
      exact pow_le_one₀ (by positivity) this
    have hstep : c_high * (α / 2) ^ 3 / (β * b ^ 2) ≤ c_high / (β * b ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le hfac) hβb2.le
    exact hstep.trans hlow

/-- **Regime-2 Lemma 4 instance (family-local)**: from `Lemma10StatementOn` and
`ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε`, also certifying `I.fam.ErrOn P ε` and
`I.fam = LC.fam2 (Sectors.std hD) (δ / b ^ 2) 0 0 0 hp _`. -/
theorem regime2_instance_of_error (h10 : Lemma10StatementOn) :
    ∃ (δ c₂ C₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → b ^ 3 * ε ≤ c₂ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              I.fam.ErrOn P ε ∧
              (∀ (hp : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam2 (Sectors.std hD) (δ / b ^ 2) 0 0 0 hp ⟨by norm_num, by norm_num⟩) ∧
              (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, c₀, C, n₁₀, hδ0, hδhalf, hc₀, hC, hmain⟩ := h10
  refine ⟨δ, min c₀ (min (δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2)), C, max n₁₀ 2,
    hδ0, hδhalf, lt_min hc₀ (lt_min (div_pos hδ0 (by positivity)) (by positivity)), hC, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hP hsmall
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hk : 2 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb
  have hp0 : 0 < δ / b ^ 2 := div_pos hδ0 (pow_pos hb0 2)
  have hp_half : δ / b ^ 2 ≤ 1 / 2 := (div_le_self hδ0.le (one_le_pow₀ hb1)).trans hδhalf
  have hpIcc : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hε : 0 ≤ ε := hP.nonneg hpIcc
  have hεc0 : ε ≤ c₀ / b ^ 3 :=
    (le_div_iff₀' (pow_pos hb0 3)).2 (hsmall.trans (min_le_left _ _))
  obtain ⟨W, hA, hW, hS, hF⟩ := hmain k D hD hn10 b m hb hm P hAlt ε hε hP hεc0
  have hpb : (δ / b ^ 2) * b = δ / b := by field_simp [hb0.ne']
  rw [← hpb] at hW
  have hphase : 2 * C * Real.sqrt (b * ε / (δ / b ^ 2)) ≤ 1 / 4 := by
    have hδ : b ^ 3 * ε ≤ δ / (64 * C ^ 2) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hratio : b * ε / (δ / b ^ 2) = b ^ 3 * ε / δ := by field_simp [hδ0.ne', hb0.ne']
    have hsq : (2 * C * Real.sqrt (b * ε / (δ / b ^ 2))) ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hb0.le hε) hp0.le), hratio]
      have hdiv : b ^ 3 * ε / δ ≤ 1 / (64 * C ^ 2) := by
        rw [div_le_div_iff₀ hδ0 (by positivity : (0 : ℝ) < 64 * C ^ 2), one_mul]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * C ^ 2)).mp hδ
      calc (2 * C) ^ 2 * (b ^ 3 * ε / δ)
          ≤ (2 * C) ^ 2 * (1 / (64 * C ^ 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((1 : ℝ) / 4) ^ 2 := by field_simp [hC.ne']; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hord : C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε ≤ 1 / 128 := by
    have h128 : b ^ 3 * ε ≤ (1 / (128 * C)) ^ 2 :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq32 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hsq : (C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε) ^ 2 ≤ ((1 : ℝ) / 128) ^ 2 := by
      calc (C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε) ^ 2
          = C ^ 2 * ((b ^ ((3 : ℝ) / 2)) ^ 2 * (Real.sqrt ε) ^ 2) := by ring
        _ = C ^ 2 * (b ^ 3 * ε) := by rw [hsq32, Real.sq_sqrt hε]
        _ ≤ C ^ 2 * (1 / (128 * C)) ^ 2 := mul_le_mul_of_nonneg_left h128 (by positivity)
        _ = ((1 : ℝ) / 128) ^ 2 := by field_simp [hC.ne']
    exact le_of_sq_le_sq hsq (by norm_num)
  have hinst := centeredTestInstance_of_weightData_of_error W hk hp0 hp_half hb0.le
    hP.toZero hA hW hF hS hphase hord
  exact ⟨LC.U_centeredTestInstance W hpIcc, hP.toZero.fam2_errOn hpIcc, fun _ => rfl,
    hinst.1, hinst.2⟩

/-- **Equal-budget high-range lower bound (family-local)**: from `Lemma10StatementOn` and
`ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε`. -/
theorem regime2_of_error (h10 : Lemma10StatementOn) :
    ∃ (δ c₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → c₂ ≤ b ^ 3 * ε := by
  obtain ⟨δ, c₂, C₂, n₂, hδ0, hδhalf, hc₂, hC₂, hinst⟩ := regime2_instance_of_error h10
  refine ⟨δ, min c₂ (((3 : ℝ) / 64 / (2 * C₂)) ^ 2), n₂,
    hδ0, hδhalf, lt_min hc₂ (by positivity), ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hP
  rcases le_or_gt (b ^ 3 * ε) c₂ with hle | hgt
  · obtain ⟨I, hIerr, -, hmean, hnorm⟩ := hinst k D hD hn b m hb hm P hAlt ε hP hle
    have hbnd := bound_of_instance_of_error I hIerr (by norm_num) hmean hnorm
    have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
    have hsq32 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hdiv : ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 ≤ b ^ 3 * ε := by
      have h1 : ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 / b ^ 3 ≤ ε := by
        calc ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 / b ^ 3
            = ((3 : ℝ) / 64 / (2 * (C₂ * b ^ ((3 : ℝ) / 2)))) ^ 2 := by
              rw [← hsq32]; ring
          _ ≤ ε := hbnd
      exact (div_le_iff₀' (pow_pos hb0 3)).mp h1
    exact (min_le_right _ _).trans hdiv
  · exact (min_le_left _ _).trans hgt.le

/-- Two-list family-local wrapper for `regime2_instance_of_error`. -/
theorem regime2_instance_of_twoListOn (h10 : Lemma10TwoListOn) :
    ∃ (δ c₂ C₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → b ^ 3 * ε ≤ c₂ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              I.fam.ErrOn P ε ∧
              (∀ (hp : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam2 (Sectors.std hD) (δ / b ^ 2) 0 0 0 hp ⟨by norm_num, by norm_num⟩) ∧
              (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2) :=
  regime2_instance_of_error (lemma10StatementOn_of_twoListOn h10)

/-- Two-list family-local wrapper for `regime2_of_error`. -/
theorem regime2_of_twoListOn (h10 : Lemma10TwoListOn) :
    ∃ (δ c₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → c₂ ≤ b ^ 3 * ε :=
  regime2_of_error (lemma10StatementOn_of_twoListOn h10)

end FamilyLocal

end

end Indefinite.TC
