import Indefinite.TCSectors
import Indefinite.TCParams
import Mathlib.Algebra.Order.Floor.Div

/-!
# The parameters of Theorem 6 in large dimension (`LAppParamsSep`)

LApp module, wave 1 (Theorem 6, lower half); it imports only `TCSectors`, `TCParams` and
Mathlib.  Everything here is arithmetic on natural and real numbers.

**Paper.** Appendix F (`app:separate`, `sections/unequal.tex`), from "For larger `d` choose a
power of two `n = Θ(d)`": put `N = n²`, pad the lists to `βN` and `bN` calls with
`β = max(1, 2M_A/N)` and `b = max(1, 4M_B/N)`, and show `εβb² ≳ 1`; the target rate is
`f = min{1, d²/M_A}·min{1, d²/M_B}²` (Theorem 6, `thm:separate`, Section 4).  The two
subsections split the range: "We can still locate both calls when `β ≤ αn/2` and `βb ≤ N`"
(regime 1) and "In the remaining range either `βb > N` or `β > αn/2`.  In the latter case we may
raise both budgets to at least `nN` at constant cost" (regime 2).  The schedule is the one of the
second paragraph: `m = 2M_A` blocks `A B^k`, `k = ⌈M_B/M_A⌉`, so `ℓ = mk ≤ 4M_B` calls to `B`.

**Plan.** Tier C outline Part 5.10, row `LAppParamsSep` (`[S3]`: `f_le` with
`C_f = 288·576²`, `f_le_small`, slot counts, regime split, padding cost), Part 3.4 (`C_f`),
issues P44 and P54; the source plan lower-bound appendix outline §5.5 `LAppParamsSep`, §1.E
(`[S3]`, `[S5]`, `[S6]`), §2.E (proofs of `[S3]`, `[S5]`, `[S6]`) and §1.F (order of the
constants: `d₀ = 12 n₀`, `c = ½ min(c_q/d₀⁶, c_r/C_f)`).

## Conventions

* `n = 2^k`, `N = n² = 4^k`, written as real powers `(2:ℝ)^k`, `(4:ℝ)^k` as in `TCParams`
  (`TCParamsAux.four_pow_eq_sq`).  For Theorem 6, `k = chooseK d` (`TCSectors`: `n` maximal with
  `6n ≤ d`, so `d < 12n`); the lemmas below take `k` as a parameter and assume only what they use.
* Everything lives in the namespace `Indefinite.LApp.Sep`: `Sep.β k MA`, `Sep.b k MB`, `Sep.C_f`,
  `Sep.f_le`, …  (the names `β`, `b` mirror the paper; they are not the fields `LowParams.β`,
  `HighParams.b` of `TCParams`, which the constructors below fill with them).
* In Lean `x / 0 = 0`, so the rate is `0` when `M_A = 0` or `M_B = 0`; the statements below are
  true without the hypothesis `1 ≤ M_A` unless they say otherwise.

## Contents

* `C_f = 288·576²`; `rate d MA MB = min 1 (d²/M_A) * (min 1 (d²/M_B))²` (the frozen statement's
  `c * min 1 (…) * (min 1 (…))²` is `c * rate`, `mul_rate_eq`).
* `β k MA = max 1 (2M_A/N)`, `b k MB = max 1 (4M_B/N)`; the integer slot counts
  `slotsA k MA = max N (2M_A) = βN`, `slotsB k MB = max N (4M_B) = bN` (`slotsA_eq`, `slotsB_eq`);
  `1 ≤ β ≤ b` for `M_A ≤ M_B`.
* `slot_counts`: `pattern MA MB` (`TCWordFit`: `2M_A` slots of `A`, `2M_A·⌈M_B/M_A⌉` of `B`)
  fits in `βN` and `bN` slots; `padWord k MA MB` pads it to exactly `βN` and `bN`
  (`add_padWord_count_false`, `add_padWord_count_true`).
* `[S3]`: `f_le` (`f ≤ C_f/(βb²)` when `d ≤ 12n`; `f_le_chooseK` for `k = chooseK d`) and
  `f_le_small` (`f ≤ d₀⁶/(M_A M_B²)` for `d ≤ d₀`); `dims` (`6n ≤ d < 12n`, `n₀ ≤ n`).
* `[S4]`/`[S5]`: `regime_split`; regime 1 gives `lowParams` (`LowParams.ofLists` of the padded
  lists); regime 2 gives `n_le_b_of_regime2` (no padding is needed when `β ≤ αn/2` and
  `βb > N`, since then `b ≥ n`), `padding_cost` (`β'b'² ≤ (2/α)³βb²` for `β' = max(β, n)`,
  `b' = max(b, n)`) and
  `highParams` (the high-range parameters after renaming the boxes, padded only when
  `β > αn/2`), with `highParams_cost`, `slotsB_le_highParams_m`, `slotsA_le_highParams_ℓ` and
  `le_of_highParams`.
* `[S6]`: `le_mul_C_f` (large `d`: a regime bound `c'/(βb²) ≤ c·f` gives `c' ≤ c·C_f`),
  `mul_rate_le_of_small` (bounded `d`: `[S2]`'s `c_q/(M_A M_B²)` dominates `c·f` once
  `c ≤ c_q/d₀⁶`) and `mul_rate_mono`.

## Use in `LAppSeparateLarge` and `LAppSeparate`

`LAppSeparateLarge` (`SeparateLargeStatement`, `d₀ = 12 n₀`): put `k = chooseK d` (`dims`);
compile the tree to a protocol with schedule `pattern MA MB ++ padWord k MA MB` (`TCCompile`),
which has `slotsA k MA` slots of `A` and `slotsB k MB` of `B`; split with
`regime_split cs.α k MA MB`.  Regime 1: `TCRegimeLow` on `lowParams cs k hMAB h1` (its `β`, `b`,
`mA`, `mB` are `β k MA`, `b k MB`, `slotsA k MA`, `slotsB k MB` by `simp`).  Regime 2: relabel
the boxes (`errLE_relabel`) and use `TCRegimeHigh` on `highParams csH cs.α_le_one k hMAB h2`; the
relabelled protocol has at most `.m` and `.ℓ` calls, and `le_of_highParams` turns
`c₂/(β'b'²) ≤ ε` into `c₂(α/2)³/(βb²) ≤ ε`.  At the error level `ε = c·f`, `le_mul_C_f` gives
`c_r ≤ c·C_f`, which fails for `c < c_r/C_f`.

`LAppSeparate` (`c = min(c_large, c_q/d₀⁶)`): for `d < d₀`, `mul_rate_le_of_small` with the
two-box qubit bound `[S2]`; for `d ≥ d₀`, `mul_rate_mono` with `SeparateLargeStatement`.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open Indefinite.TC

noncomputable section

namespace Sep

/-! ### The constant `C_f` and the rate `f` -/

/-- `C_f = 288·576²` (`[S3]`, master plan 3.4): `f ≤ (288/β)·(576/b)² = C_f/(βb²)`. -/
def C_f : ℝ := 288 * 576 ^ 2

theorem C_f_pos : 0 < C_f := by
  unfold C_f
  norm_num

/-- The rate of Theorem 6, `f = min{1, d²/M_A}·min{1, d²/M_B}²` (`thm:separate`).  In Lean
`x / 0 = 0`, so `f = 0` when `M_A = 0` or `M_B = 0`. -/
def rate (d MA MB : ℕ) : ℝ := min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2

theorem rate_nonneg (d MA MB : ℕ) : 0 ≤ rate d MA MB := by
  unfold rate
  exact mul_nonneg (le_min zero_le_one (by positivity)) (sq_nonneg _)

/-- The frozen statement's form `c * min 1 (d²/M_A) * (min 1 (d²/M_B))²` is `c * f`. -/
theorem mul_rate_eq (c : ℝ) (d MA MB : ℕ) :
    c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 = c * rate d MA MB := by
  unfold rate
  ring

/-! ### The list parameters `β`, `b` and the slot counts -/

/-- `β = max(1, 2M_A/N)`, `N = 4^k` (`unequal.tex`): box `A` gets `βN = max(N, 2M_A)` slots. -/
def β (k MA : ℕ) : ℝ := max 1 (2 * (MA : ℝ) / 4 ^ k)

/-- `b = max(1, 4M_B/N)`, `N = 4^k` (`unequal.tex`): box `B` gets `bN = max(N, 4M_B)` slots. -/
def b (k MB : ℕ) : ℝ := max 1 (4 * (MB : ℝ) / 4 ^ k)

/-- `βN = max(N, 2M_A)`: the number of scheduled slots of box `A` (an integer, `[S3]`). -/
def slotsA (k MA : ℕ) : ℕ := max (4 ^ k) (2 * MA)

/-- `bN = max(N, 4M_B)`: the number of scheduled slots of box `B` (an integer, `[S3]`). -/
def slotsB (k MB : ℕ) : ℕ := max (4 ^ k) (4 * MB)

theorem one_le_β (k MA : ℕ) : 1 ≤ β k MA := le_max_left _ _

theorem one_le_b (k MB : ℕ) : 1 ≤ b k MB := le_max_left _ _

theorem β_pos (k MA : ℕ) : 0 < β k MA := lt_of_lt_of_le one_pos (one_le_β k MA)

theorem b_pos (k MB : ℕ) : 0 < b k MB := lt_of_lt_of_le one_pos (one_le_b k MB)

theorem β_mul_b_sq_pos (k MA MB : ℕ) : 0 < β k MA * b k MB ^ 2 :=
  mul_pos (β_pos k MA) (pow_pos (b_pos k MB) 2)

/-- `β ≤ b` when `M_A ≤ M_B` (since `2M_A ≤ 4M_B`). -/
theorem β_le_b (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB) : β k MA ≤ b k MB := by
  unfold β b
  refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  have h' : (MA : ℝ) ≤ MB := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ MA := Nat.cast_nonneg MA
  linarith

/-- `βN = max(N, 2M_A)` is the integer `slotsA k MA`. -/
theorem slotsA_eq (k MA : ℕ) : (slotsA k MA : ℝ) = β k MA * 4 ^ k := by
  unfold slotsA β
  push_cast
  rw [max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 4 ^ k), one_mul,
    div_mul_cancel₀ _ (by positivity : (4 : ℝ) ^ k ≠ 0)]

/-- `bN = max(N, 4M_B)` is the integer `slotsB k MB`. -/
theorem slotsB_eq (k MB : ℕ) : (slotsB k MB : ℝ) = b k MB * 4 ^ k := by
  unfold slotsB b
  push_cast
  rw [max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 4 ^ k), one_mul,
    div_mul_cancel₀ _ (by positivity : (4 : ℝ) ^ k ≠ 0)]

theorem two_mul_le_slotsA (k MA : ℕ) : 2 * MA ≤ slotsA k MA := le_max_right _ _

/-- `[S3]` slot counts: the schedule `(A B^k)^{2M_A}`, `k = ⌈M_B/M_A⌉`, has `2M_A ≤ βN` slots
of `A` and `2M_A⌈M_B/M_A⌉ ≤ 2M_B + 2M_A ≤ 4M_B ≤ bN` slots of `B` (for `M_A ≤ M_B`).  The
counts are those of `TCWordFit.pattern MA MB` (`pattern_count_false`,
`pattern_count_true_eq`). -/
theorem slot_counts (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB) :
    2 * MA ≤ slotsA k MA ∧ 2 * MA * (MB ⌈/⌉ MA) ≤ slotsB k MB := by
  refine ⟨two_mul_le_slotsA k MA, le_trans ?_ (le_max_right (4 ^ k) (4 * MB))⟩
  rcases Nat.eq_zero_or_pos MA with h0 | hpos
  · subst h0
    simp
  · have h1 : MA * (MB ⌈/⌉ MA) ≤ MB + MA - 1 := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact Nat.mul_div_le (MB + MA - 1) MA
    rw [Nat.mul_assoc]
    omega

/-- The padding word of `[S3]` ("pad the pattern to exactly `βN` and `bN` slots"): after
`pattern MA MB`, `βN - 2M_A` more slots of `A` and `bN - 2M_A⌈M_B/M_A⌉` more slots of `B`. -/
def padWord (k MA MB : ℕ) : List Bool :=
  List.replicate (slotsA k MA - 2 * MA) false ++
    List.replicate (slotsB k MB - 2 * MA * (MB ⌈/⌉ MA)) true

theorem padWord_count_false (k MA MB : ℕ) :
    (padWord k MA MB).count false = slotsA k MA - 2 * MA := by
  simp [padWord, List.count_replicate]

theorem padWord_count_true (k MA MB : ℕ) :
    (padWord k MA MB).count true = slotsB k MB - 2 * MA * (MB ⌈/⌉ MA) := by
  simp [padWord, List.count_replicate]

/-- `pattern MA MB ++ padWord k MA MB` has exactly `βN` slots of `A`. -/
theorem add_padWord_count_false (k MA MB : ℕ) :
    2 * MA + (padWord k MA MB).count false = slotsA k MA := by
  rw [padWord_count_false]
  exact Nat.add_sub_of_le (two_mul_le_slotsA k MA)

/-- `pattern MA MB ++ padWord k MA MB` has exactly `bN` slots of `B` (for `M_A ≤ M_B`). -/
theorem add_padWord_count_true (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB) :
    2 * MA * (MB ⌈/⌉ MA) + (padWord k MA MB).count true = slotsB k MB := by
  rw [padWord_count_true]
  exact Nat.add_sub_of_le (slot_counts k h).2

/-! ### `[S3]`: the rate in large and in bounded dimension -/

/-- `[S3]`: `n = 2^k` maximal with `6n ≤ d` (`k = chooseK d`) has `6n ≤ d < 12n`, and
`12 n₀ ≤ d` gives `n₀ ≤ n` (`TCSectors`). -/
theorem dims {d n₀ : ℕ} (hd : 12 * n₀ ≤ d) (h6 : 6 ≤ d) :
    6 * 2 ^ chooseK d ≤ d ∧ d < 12 * 2 ^ chooseK d ∧ n₀ ≤ 2 ^ chooseK d :=
  ⟨(chooseK_spec h6).1, (chooseK_spec h6).2, (lt_two_pow_chooseK hd).le⟩

/-- `d ≤ 12n` gives `d² ≤ 144N`. -/
theorem d_sq_le {d k : ℕ} (hd : d ≤ 12 * 2 ^ k) : (d : ℝ) ^ 2 ≤ 144 * 4 ^ k := by
  have h : (d : ℝ) ≤ 12 * 2 ^ k := by exact_mod_cast hd
  calc (d : ℝ) ^ 2 ≤ (12 * 2 ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    _ = 144 * 4 ^ k := by
        rw [TCParamsAux.four_pow_eq_sq]
        ring

/-- One factor of `[S3]`: `min(1, D/M)·max(1, cM/N) ≤ 144c` when `D ≤ 144N`, `N > 0`, `c, M ≥ 0`
and `1 ≤ 144c`.  If `cM/N ≤ 1` the product is at most `1`; otherwise it is at most
`(D/M)(cM/N) = cD/N ≤ 144c` (and `0` when `M = 0`). -/
private lemma min_mul_max_le_aux {D M N c : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hD : D ≤ 144 * N) (hc1 : 1 ≤ c * 144) :
    min 1 (D / M) * max 1 (c * M / N) ≤ c * 144 := by
  have hxy : D / M * (c * M / N) ≤ c * 144 := by
    rcases hM.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, zero_mul]
      exact mul_nonneg hc (by norm_num)
    · calc D / M * (c * M / N) = c * D / N * (M / M) := by ring
        _ = c * D / N := by rw [div_self hpos.ne', mul_one]
        _ ≤ c * 144 := by
          rw [div_le_iff₀ hN]
          calc c * D ≤ c * (144 * N) := mul_le_mul_of_nonneg_left hD hc
            _ = c * 144 * N := by ring
  rcases le_total (c * M / N) 1 with h | h
  · rw [max_eq_left h, mul_one]
    exact (min_le_left _ _).trans hc1
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans h)).trans hxy

/-- **`[S3]`**: if `d ≤ 12n` (`n = 2^k`, `N = 4^k`), then `d² ≤ 144N`, so
`min(1, d²/M_A) ≤ 288/β` and `min(1, d²/M_B) ≤ 576/b`, hence `f ≤ C_f/(βb²)`.

Proof: if `2M_A ≤ N` then `β = 1` and `min(1, ·) ≤ 1 ≤ 288`; otherwise `β = 2M_A/N`, `M_A > 0`
and `min(1, d²/M_A) ≤ d²/M_A ≤ 144N/M_A = 288/β`.  The same with `4M_B`, `b` and `576`; multiply
(both factors are nonnegative). -/
theorem f_le {d k : ℕ} (MA MB : ℕ) (hd : d ≤ 12 * 2 ^ k) :
    rate d MA MB ≤ C_f / (β k MA * b k MB ^ 2) := by
  have hN : (0 : ℝ) < 4 ^ k := by positivity
  have hD := d_sq_le hd
  have hA : min 1 ((d : ℝ) ^ 2 / MA) * β k MA ≤ 2 * 144 := by
    unfold β
    exact min_mul_max_le_aux hN (by norm_num) (Nat.cast_nonneg MA) hD (by norm_num)
  have hB : min 1 ((d : ℝ) ^ 2 / MB) * b k MB ≤ 4 * 144 := by
    unfold b
    exact min_mul_max_le_aux hN (by norm_num) (Nat.cast_nonneg MB) hD (by norm_num)
  have hB0 : 0 ≤ min 1 ((d : ℝ) ^ 2 / MB) := le_min zero_le_one (by positivity)
  rw [le_div_iff₀ (β_mul_b_sq_pos k MA MB)]
  unfold rate C_f
  calc min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 * (β k MA * b k MB ^ 2)
      = (min 1 ((d : ℝ) ^ 2 / MA) * β k MA) * (min 1 ((d : ℝ) ^ 2 / MB) * b k MB) ^ 2 := by
        ring
    _ ≤ (2 * 144) * (4 * 144) ^ 2 :=
        mul_le_mul hA (pow_le_pow_left₀ (mul_nonneg hB0 (b_pos k MB).le) hB 2) (sq_nonneg _)
          (by norm_num)
    _ = 288 * 576 ^ 2 := by norm_num

/-- `[S3]` for Theorem 6's choice `k = chooseK d` (`d < 12n` always). -/
theorem f_le_chooseK (d MA MB : ℕ) :
    rate d MA MB ≤ C_f / (β (chooseK d) MA * b (chooseK d) MB ^ 2) :=
  f_le MA MB (lt_twelve_mul_two_pow_chooseK d).le

/-- **Bounded dimension** (`[S6]`, case `d < d₀`): `f ≤ (d²/M_A)(d²/M_B)² = d⁶/(M_A M_B²) ≤
d₀⁶/(M_A M_B²)`.  (True for all `M_A`, `M_B`: both sides vanish when one of them is `0`.) -/
theorem f_le_small {d d₀ : ℕ} (MA MB : ℕ) (hd : d ≤ d₀) :
    rate d MA MB ≤ (d₀ : ℝ) ^ 6 / (MA * MB ^ 2) := by
  have hdd : (d : ℝ) ≤ d₀ := by exact_mod_cast hd
  have hB0 : 0 ≤ min 1 ((d : ℝ) ^ 2 / MB) := le_min zero_le_one (by positivity)
  unfold rate
  calc min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2
      ≤ ((d : ℝ) ^ 2 / MA) * ((d : ℝ) ^ 2 / MB) ^ 2 :=
        mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hB0 (min_le_right _ _) 2)
          (sq_nonneg _) (by positivity)
    _ = (d : ℝ) ^ 6 / (MA * MB ^ 2) := by ring
    _ ≤ (d₀ : ℝ) ^ 6 / (MA * MB ^ 2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d) hdd 6) (by positivity)

/-! ### `[S4]`, `[S5]`: the regime split and the padding of regime 2 -/

/-- `[S4]`/`[S5]`: either regime 1 (`β ≤ αn/2` and `βb ≤ N`: "we can still locate both calls")
or regime 2 (`βb > N` or `β > αn/2`). -/
theorem regime_split (α : ℝ) (k MA MB : ℕ) :
    (β k MA ≤ α * 2 ^ k / 2 ∧ β k MA * b k MB ≤ 4 ^ k) ∨
      ((4 : ℝ) ^ k < β k MA * b k MB ∨ α * 2 ^ k / 2 < β k MA) := by
  by_cases h1 : β k MA ≤ α * 2 ^ k / 2
  · by_cases h2 : β k MA * b k MB ≤ 4 ^ k
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl (not_le.1 h2))
  · exact Or.inr (Or.inr (not_le.1 h1))

/-- `[S5]`, regime 2 without padding: `βb > N` and `β ≤ αn/2 ≤ n/2` give `b > N/β ≥ 2n/α ≥ n`. -/
theorem n_le_b_of_regime2 {α : ℝ} (hα1 : α ≤ 1) {k MA MB : ℕ} (hβ : β k MA ≤ α * 2 ^ k / 2)
    (hN : (4 : ℝ) ^ k < β k MA * b k MB) : (2 : ℝ) ^ k ≤ b k MB := by
  have hn : (0 : ℝ) < 2 ^ k := by positivity
  have hβ' : β k MA ≤ 2 ^ k / 2 := by
    refine hβ.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    calc α * 2 ^ k ≤ 1 * 2 ^ k := mul_le_mul_of_nonneg_right hα1 hn.le
      _ = 2 ^ k := one_mul _
  refine not_lt.1 fun hlt => ?_
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [TCParamsAux.four_pow_eq_sq, sq]
  have hle : β k MA * b k MB ≤ 4 ^ k :=
    calc β k MA * b k MB ≤ (2 ^ k / 2) * b k MB :=
          mul_le_mul_of_nonneg_right hβ' (b_pos k MB).le
      _ ≤ (2 ^ k / 2) * 2 ^ k := mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ ≤ 2 ^ k * 2 ^ k := mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ = 4 ^ k := h4.symm
  linarith

/-- **`[S5]` padding cost**: if `β > αn/2`, raising both lists to `β' = max(β, n)`,
`b' = max(b, n)` costs at most `(2/α)³` in `βb²`, since `n < 2β/α ≤ 2b/α` gives
`β' ≤ (2/α)β` and `b' ≤ (2/α)b`. -/
theorem padding_cost {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB)
    (hβ : α * 2 ^ k / 2 < β k MA) :
    max (β k MA) (2 ^ k) * max (b k MB) (2 ^ k) ^ 2 ≤ (2 / α) ^ 3 * (β k MA * b k MB ^ 2) := by
  have hβ0 := β_pos k MA
  have hb0 := b_pos k MB
  have hc : 1 ≤ 2 / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hc0 : 0 ≤ 2 / α := zero_le_one.trans hc
  -- `n < 2β/α`
  have hn : (2 : ℝ) ^ k ≤ 2 / α * β k MA := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    have h' := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hβ
    linarith
  have h1 : max (β k MA) (2 ^ k) ≤ 2 / α * β k MA :=
    max_le (le_mul_of_one_le_left hβ0.le hc) hn
  have h2 : max (b k MB) (2 ^ k) ≤ 2 / α * b k MB :=
    max_le (le_mul_of_one_le_left hb0.le hc)
      (hn.trans (mul_le_mul_of_nonneg_left (β_le_b k h) hc0))
  calc max (β k MA) (2 ^ k) * max (b k MB) (2 ^ k) ^ 2
      ≤ (2 / α * β k MA) * (2 / α * b k MB) ^ 2 :=
        mul_le_mul h1 (pow_le_pow_left₀ (le_max_of_le_left hb0.le) h2 2) (sq_nonneg _)
          (mul_nonneg hc0 hβ0.le)
    _ = (2 / α) ^ 3 * (β k MA * b k MB ^ 2) := by ring

/-! ### The parameters of the two regimes -/

/-- `[S4]`, regime 1 (`β ≤ αn/2`, `βb ≤ N`): the low-range parameters of the padded lists,
`LowParams.ofLists` (`c = min(b, αn/2)`, `r = c/b`) with `m_A = βN`, `m_B = bN`. -/
def lowParams (cs : LowConsts) (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB)
    (h1 : β k MA ≤ cs.α * 2 ^ k / 2 ∧ β k MA * b k MB ≤ 4 ^ k) : LowParams cs k :=
  LowParams.ofLists cs k (β k MA) (b k MB) (slotsA k MA) (slotsB k MB) (one_le_β k MA)
    (β_le_b k h) h1.1 h1.2 (slotsA_eq k MA) (slotsB_eq k MB)

section lowParams

variable {cs : LowConsts} {k MA MB : ℕ} {h : MA ≤ MB}
  {h1 : β k MA ≤ cs.α * 2 ^ k / 2 ∧ β k MA * b k MB ≤ 4 ^ k}

@[simp] theorem lowParams_β : (lowParams cs k h h1).β = β k MA := rfl

@[simp] theorem lowParams_b : (lowParams cs k h h1).b = b k MB := rfl

@[simp] theorem lowParams_mA : (lowParams cs k h h1).mA = slotsA k MA := rfl

@[simp] theorem lowParams_mB : (lowParams cs k h h1).mB = slotsB k MB := rfl

end lowParams

/-- `[S5]`, regime 2 (`βb > N` or `β > αn/2`): the high-range parameters after renaming the
boxes, so that the longer list (of the theorem's box `B`) is the marked box with `m = bN` slots
and the other box has `ℓ = βN` slots.  If `β > αn/2`, both lists are padded to
`β' = max(β, n)`, `b' = max(b, n)` (`HighParams.pad`, cost `padding_cost`); otherwise
`βb > N` and `β ≤ αn/2` already give `n ≤ b` (`n_le_b_of_regime2`) and nothing is padded. -/
def highParams (cs : HighConsts) {α : ℝ} (hα1 : α ≤ 1) (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB)
    (h2 : (4 : ℝ) ^ k < β k MA * b k MB ∨ α * 2 ^ k / 2 < β k MA) : HighParams cs k :=
  if hβ : α * 2 ^ k / 2 < β k MA then
    HighParams.pad cs k (β k MA) (b k MB) (slotsB k MB) (slotsA k MA) (one_le_β k MA)
      (β_le_b k h) (slotsB_eq k MB) (slotsA_eq k MA)
  else
    { β := β k MA
      b := b k MB
      m := slotsB k MB
      ℓ := slotsA k MA
      n_le_b := n_le_b_of_regime2 hα1 (not_lt.1 hβ) (h2.resolve_right hβ)
      N_le_βb := (h2.resolve_right hβ).le
      one_le_β := one_le_β k MA
      β_le_b := β_le_b k h
      hm := slotsB_eq k MB
      hℓ := slotsA_eq k MA }

section highParams

variable (cs : HighConsts) {α : ℝ} (hα1 : α ≤ 1) (k : ℕ) {MA MB : ℕ} (h : MA ≤ MB)
  (h2 : (4 : ℝ) ^ k < β k MA * b k MB ∨ α * 2 ^ k / 2 < β k MA)

/-- The marked list of the renamed protocol, `bN` slots, fits in `m`. -/
theorem slotsB_le_highParams_m : slotsB k MB ≤ (highParams cs hα1 k h h2).m := by
  unfold highParams
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- The other list of the renamed protocol, `βN` slots, fits in `ℓ`. -/
theorem slotsA_le_highParams_ℓ : slotsA k MA ≤ (highParams cs hα1 k h h2).ℓ := by
  unfold highParams
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- The cost of regime 2: `β'b'² ≤ (2/α)³βb²` (`padding_cost` when padded; `(2/α)³ ≥ 1`
otherwise). -/
theorem highParams_cost (hα : 0 < α) :
    (highParams cs hα1 k h h2).β * (highParams cs hα1 k h h2).b ^ 2 ≤
      (2 / α) ^ 3 * (β k MA * b k MB ^ 2) := by
  unfold highParams
  split_ifs with hβ
  · exact padding_cost hα hα1 k h hβ
  · have hc : 1 ≤ 2 / α := by
      rw [le_div_iff₀ hα]
      linarith
    exact le_mul_of_one_le_left (β_mul_b_sq_pos k MA MB).le (one_le_pow₀ hc)

/-- `[S5]` in the form used by `[S6]`: a regime-2 bound `c/(β'b'²) ≤ ε` gives
`c(α/2)³/(βb²) ≤ ε` (by `highParams_cost`). -/
theorem le_of_highParams (hα : 0 < α) {c ε : ℝ} (hc : 0 ≤ c)
    (hε : c / ((highParams cs hα1 k h h2).β * (highParams cs hα1 k h h2).b ^ 2) ≤ ε) :
    c * (α / 2) ^ 3 / (β k MA * b k MB ^ 2) ≤ ε := by
  have hD := β_mul_b_sq_pos k MA MB
  have hD' : 0 < (highParams cs hα1 k h h2).β * (highParams cs hα1 k h h2).b ^ 2 :=
    mul_pos (highParams cs hα1 k h h2).β_pos (pow_pos (highParams cs hα1 k h h2).b_pos 2)
  have hcost := highParams_cost cs hα1 k h h2 hα
  have hε0 : 0 ≤ ε := (div_nonneg hc hD'.le).trans hε
  have h1 : c ≤ ε * ((highParams cs hα1 k h h2).β * (highParams cs hα1 k h h2).b ^ 2) :=
    (div_le_iff₀ hD').1 hε
  have h3 : c ≤ ε * ((2 / α) ^ 3 * (β k MA * b k MB ^ 2)) :=
    h1.trans (mul_le_mul_of_nonneg_left hcost hε0)
  have hinv : 2 / α * (α / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 α]
    exact div_self (mul_ne_zero hα.ne' two_ne_zero)
  rw [div_le_iff₀ hD]
  calc c * (α / 2) ^ 3 ≤ ε * ((2 / α) ^ 3 * (β k MA * b k MB ^ 2)) * (α / 2) ^ 3 :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg (div_nonneg hα.le zero_le_two) 3)
    _ = ε * (β k MA * b k MB ^ 2) * (2 / α * (α / 2)) ^ 3 := by ring
    _ = ε * (β k MA * b k MB ^ 2) := by rw [hinv, one_pow, mul_one]

end highParams

/-! ### `[S6]`: combining the constants -/

/-- `[S6]`, large `d` (`d ≤ 12n`): a regime bound `c'/(βb²) ≤ ε` at the error level
`ε = c·f` (in the frozen statement's form) gives `c' ≤ c·C_f`, by `f_le`. -/
theorem le_mul_C_f {d k MA MB : ℕ} (hd : d ≤ 12 * 2 ^ k) {c c' : ℝ} (hc : 0 ≤ c)
    (h : c' / (β k MA * b k MB ^ 2) ≤
      c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2) :
    c' ≤ c * C_f := by
  have hpos := β_mul_b_sq_pos k MA MB
  have h1 : c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
      c * C_f / (β k MA * b k MB ^ 2) := by
    rw [mul_rate_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (f_le MA MB hd) hc
  have h2 := h.trans h1
  rwa [div_le_div_iff_of_pos_right hpos] at h2

/-- `[S6]`, bounded `d` (`d < d₀`): if `c ≤ c_q/d₀⁶`, the two-box qubit bound
`c_q/(M_A M_B²) ≤ e` (`[S2]`) gives `c·f ≤ e`, by `f_le_small`. -/
theorem mul_rate_le_of_small {d d₀ MA MB : ℕ} (hd : d < d₀) {c c_q e : ℝ} (hc : 0 ≤ c)
    (hcq : c ≤ c_q / (d₀ : ℝ) ^ 6) (he : c_q / (MA * MB ^ 2) ≤ e) :
    c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤ e := by
  have hd₀ : (0 : ℝ) < (d₀ : ℝ) ^ 6 :=
    pow_pos (Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le d) hd)) 6
  have hcq' : c * (d₀ : ℝ) ^ 6 ≤ c_q := (le_div_iff₀ hd₀).1 hcq
  have h0 : (0 : ℝ) ≤ MA * MB ^ 2 := by positivity
  calc c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 = c * rate d MA MB :=
        mul_rate_eq c d MA MB
    _ ≤ c * ((d₀ : ℝ) ^ 6 / (MA * MB ^ 2)) :=
        mul_le_mul_of_nonneg_left (f_le_small MA MB hd.le) hc
    _ = c * (d₀ : ℝ) ^ 6 / (MA * MB ^ 2) := (mul_div_assoc _ _ _).symm
    _ ≤ c_q / (MA * MB ^ 2) := div_le_div_of_nonneg_right hcq' h0
    _ ≤ e := he

/-- `c·f` is monotone in `c` (`f ≥ 0`): a bound for `c'` gives one for every `c ≤ c'`. -/
theorem mul_rate_mono {c c' : ℝ} (hcc : c ≤ c') (d MA MB : ℕ) :
    c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
      c' * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  rw [mul_rate_eq, mul_rate_eq]
  exact mul_le_mul_of_nonneg_right hcc (rate_nonneg d MA MB)

end Sep

end

end Indefinite.LApp
