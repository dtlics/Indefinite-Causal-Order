import Indefinite.TCRegimeLow
import Indefinite.TCRegimeHigh

/-!
# Lemma 4 (`lem:backward`) and `eq:goallb` (`LCLemma4`)

Tier C lower-bound core module, wave 4 (master plan Tier C outline, Part 3.6 and
Part 5.3, row `LCLemma4`).  Imports the Tier C modules `TCRegimeLow` and `TCRegimeHigh` only.

**Paper.**
* Section 3 (`sections/lower.tex`, Lemma `lem:backward` = Lemma 4 and eq. `(goallb)`):
  pad `q` calls to `m = max(q, N)` per box (`N = n² = 4^k`) and put `b = m / N`.  For
  sufficiently large `n = 2^k` and small enough `b³ ε`, after possibly exchanging the boxes and
  increasing `m` by a constant factor, there exist channels and centered tests with
  `E ⟨w | Σ M | w⟩ ≳ 1` and `‖𝒟 v‖₂ + ‖M w‖₂ ≲ b^{3/2}`.  Combining Lemma 4 with eq. `(backward)`
  gives eq. `(goallb)`: `1 ≲ b^{3/2} √ε`, hence `q = Ω(n² / ε^{1/3})` for small `ε`.
* Appendix B (`sections/force.tex`, end of `sec:both` and end of `sec:follow`):
  * low range `1 ≤ b ≤ α n`: `TCRegimeLow.regime1_instance` / `regime1` (from Lemma 9);
  * high range `b ≥ n`: `TCRegimeHigh.regime2_instance` / `regime2` (from Lemma 10);
  * middle range `α n < b < n`: pad to `m' = n N = n³` calls per box, increasing `b` by at most
    `1 / α` (cost `α³` in `b³ ε`), and apply regime 2.

**Plan.**  Tier C outline Part 3.1 (`TCFinal` exports `TC.lemma4`), Part 3.6 (Lemma 4
specification, P18), Part 5.1 (`CenteredTestInstance` moved to `TCInterfaces`), Part 5.3 rows
`LCLemma4` and `LCPairs`, Part 7 issues P18 (FL-3), P32 (FL-27), P48 (FL-4).  Source plan:
lower-bound outline C15–C16 (§1.D and §2.E), C47 (§1.G and §2.D), §5.5 (`LCLemma4`, `LCPairs`),
flags FL-3, FL-4, FL-27.

## Deviations from the source plan

* `CenteredTestInstance` (and `bound_of_instance`) are defined upstream in `Indefinite.TCInterfaces`
  (`TC.CenteredTestInstance`, master plan Part 5.1) rather than here, since `TCRegimeLow` and
  `TCRegimeHigh` already return `TC.CenteredTestInstance`.  `TC.CenteredTestInstance` does not
  carry `ε` in its type; `P.ErrLE ε` is passed to `goallb_of_instance` and `TC.bound_of_instance`.
* `lemma4` explicitly records `P.Implements T` (the protocol `P` computes the same channel as the
  given tree `T` for all complete Kraus families), so `hImpl.errLE hT : P.ErrLE ε` connects `P`
  back to `T` and allows `goallb` to follow directly from `lemma4` via `cube_mul_err_of_instance`.
* `lemma4`, `goallb`, `middle_range_instance` and `middle_range_bound` do not assume `0 < ε`
  separately, because `P.ErrLE ε` already forces `0 ≤ ε` (`TC.Protocol.ErrLE.nonneg`); the
  cube-root query lower bound (`query_lower_of_goallb`, `goallb_small_err`) keeps `0 < ε` and
  `ε < c`.

## Consumers

* `LCPairs` (`PairsBoundStatement`, LC C47, C57): calls `goallb h9 h10` (for the small-error
  inequality `c_* ≤ (max q (4^k) / 4^k)³ ε`), `query_lower_of_goallb` / `goallb_small_err` (for
  `ε < c_*`), or `middle_range_bound` alongside `TC.regime1` and `TC.regime2`.
* `TCFinal` (master plan 3.1, 3.6, 5.12): re-exports `TC.lemma4` unconditionally by applying
  `lemma4` (or `lemma4_of_twoList`) to the discharged Lemmas 9 and 10.

## Contents

* Arithmetic helpers (`LCLemma4Aux`, all proved): `rpow_three_halves_sq`, `rpow_one_third_cube`,
  `paddedRatio_ge_one`, `paddedCalls_eq_mul`, `middle_pad_le`, `middle_pad_cube_mul_le`,
  `middle_pad_cube_mul_ge`.
* From an instance to an error bound: `goallb_of_instance` (proved, LC §5.5) and
  `cube_mul_err_of_instance`.
* Middle-range padding (`α n < b < n`, C47, FL-27): `middle_range_instance` and
  `middle_range_bound`.
* **Lemma 4 (`lem:backward`, C15, master plan 3.6):** `lemma4` and the two-list wrapper
  `lemma4_of_twoList`.
* **Eq. `(goallb)` (C16):** `goallb`, `goallb_of_twoList`, `gt_four_pow_of_goallb` (proved),
  `query_lower_of_goallb`, and `goallb_small_err` (proved from `goallb` and
  `query_lower_of_goallb`).

## Proof routes

The following 6 results give the main steps.

1. `cube_mul_err_of_instance`: apply `TC.bound_of_instance I hP hκ hm hn` to get
   `(κ / (2 * (C * b' ^ ((3 : ℝ) / 2)))) ^ 2 ≤ ε`.  Multiply by `b' ^ 3 > 0`, rewrite
   `(b' ^ ((3 : ℝ) / 2)) ^ 2 = b' ^ 3` (`LCLemma4Aux.rpow_three_halves_sq hb'.le`) to get
   `κ ^ 2 / (4 * C ^ 2) ≤ b' ^ 3 * ε`.  Since `0 < b' ≤ A * b`, `b' ^ 3 ≤ A ^ 3 * b ^ 3`;
   multiply by `0 ≤ ε` (`hP.nonneg`) and divide by `A ^ 3 > 0`.
2. `middle_range_instance`: unpack `TC.regime2_instance h10` to `(c₂, C₂, n₂, hc₂, hC₂, hmain)`.
   Set `m' := 2 ^ k * 4 ^ k`.  From `LCLemma4Aux.middle_pad_le hα hgt hlt`, obtain
   `hm' : max q (4 ^ k) ≤ m'` and `hm'A : (m' : ℝ) ≤ (1 / α) * max q (4 ^ k)`.  Compile `T`
   with `TC.schedule_exists T m' ((le_max_left q (4 ^ k)).trans hm')` to get `P` with
   `P.Alternating m'` and `hImpl : P.Implements T`, hence `hP : P.ErrLE ε := hImpl.errLE hT`.
   By `LCLemma4Aux.middle_pad_cube_mul_le hα (by positivity) hP.nonneg hgt hsmall`,
   `((2 : ℝ) ^ k) ^ 3 * ε ≤ c₂`.  Apply `hmain k D hD hn ((2 : ℝ) ^ k) m' le_rfl (by push_cast;
   rfl) P hAlt ε hP hsmall'` and note `(m' : ℝ) / (4 : ℝ) ^ k = (2 : ℝ) ^ k`.
3. `middle_range_bound`: unpack `TC.regime2 h10` to `(c₂, n₂, hc₂, hmain)`.  Set
   `m' := 2 ^ k * 4 ^ k`, get `hm' : max q (4 ^ k) ≤ m'` from `LCLemma4Aux.middle_pad_le`,
   compile `T` via `TC.schedule_errLE T m' ((le_max_left q (4 ^ k)).trans hm') hT`, apply `hmain`
   at `b' = (2 : ℝ) ^ k`, and conclude with `LCLemma4Aux.middle_pad_cube_mul_ge`.
4. `lemma4` (LC §2.E C15): unpack `TC.regime1_instance h9` to `(c₁, κ₁, C₁, α, n₁, …)` and
   `TC.regime2_instance h10` to `(c₂, C₂, n₂, …)`.  Set `n₄ := max n₁ n₂`,
   `c₄ := min c₁ (α ^ 3 * c₂)`, `κ₄ := min κ₁ (3 / 64)`, `C₄ := max C₁ C₂`, `A₄ := 1 / α`
   (note `1 ≤ A₄` since `0 < α ≤ 1`, and `c₄ ≤ α ^ 3 * c₂ ≤ c₂`).  Given `k, D, hD, hn, T, ε,
   hT, hsmall`, let `m := max q (4 ^ k)` and `b := (m : ℝ) / (4 : ℝ) ^ k`.  Case split on
   `b ≤ α * (2 : ℝ) ^ k`, `(2 : ℝ) ^ k ≤ b`, or `α * (2 : ℝ) ^ k < b ∧ b < (2 : ℝ) ^ k`:
   * low range (`b ≤ α * 2^k`): compile `T` with `TC.schedule_exists T m (le_max_left _ _)`,
     apply `regime1_instance` with `LCLemma4Aux.paddedRatio_ge_one` and `paddedCalls_eq_mul`,
     use `1 ≤ A₄`, `κ₄ ≤ κ₁`, `C₁ ≤ C₄`;
   * high range (`2^k ≤ b`): compile `T` with `TC.schedule_exists T m (le_max_left _ _)`,
     apply `regime2_instance`, use `c₄ ≤ c₂`, `1 ≤ A₄`, `κ₄ ≤ 3 / 64`, `C₂ ≤ C₄`;
   * middle range (`α * 2^k < b < 2^k`): pad to `m' = 2 ^ k * 4 ^ k` as in `middle_range_instance`,
     using `LCLemma4Aux.middle_pad_le` and `middle_pad_cube_mul_le`.
5. `goallb` (LC §2.E C16): unpack `lemma4 h9 h10` to `(n₄, c₄, κ₄, C₄, A₄, …)` and set
   `n₁₆ := n₄`, `c₁₆ := min c₄ (κ₄ ^ 2 / (4 * C₄ ^ 2 * A₄ ^ 3))`.  Split on
   `le_or_gt (b ^ 3 * ε) c₄`: in the small case, apply `lemma4` to get `(m', P, I)` and conclude
   with `cube_mul_err_of_instance` (noting `0 < (m' : ℝ) / (4 : ℝ) ^ k` and
   `(m' : ℝ) / (4 : ℝ) ^ k ≤ A₄ * b`); in the large case, `c₁₆ ≤ c₄ ≤ b ^ 3 * ε`.
6. `query_lower_of_goallb`: from `gt_four_pow_of_goallb hεc h`, `4 ^ k < q`, so
   `max q (4 ^ k) = q`.  Raise both sides of the target inequality to the `3`-rd power via
   `pow_le_pow_iff_left₀`, apply `LCLemma4Aux.rpow_one_third_cube`, and rearrange
   `c * ((4 : ℝ) ^ k) ^ 3 / ε ≤ (q : ℝ) ^ 3` from `c ≤ ((q : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε`.

Private helpers go in the namespace `Indefinite.LC.LCLemma4Aux`.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Arithmetic helpers (`LCLemma4Aux`) -/

namespace LCLemma4Aux

/-- `(x ^ (3 / 2)) ^ 2 = x ^ 3` for `0 ≤ x`. -/
theorem rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  calc (x ^ ((3 : ℝ) / 2)) ^ 2
      = (x ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = x ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (3 : ℝ) := by norm_num
    _ = x ^ 3 := Real.rpow_natCast x 3

/-- `(x ^ (1 / 3)) ^ 3 = x` for `0 ≤ x`. -/
theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  calc (x ^ ((1 : ℝ) / 3)) ^ 3
      = (x ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
    _ = x ^ (((1 : ℝ) / 3) * 3) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (1 : ℝ) := by norm_num
    _ = x := Real.rpow_one x

/-- The padded budget ratio `b = max(q, 4^k) / 4^k` satisfies `1 ≤ b`. -/
theorem paddedRatio_ge_one (q k : ℕ) :
    (1 : ℝ) ≤ ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k := by
  have hN : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  rw [one_le_div hN]
  exact_mod_cast le_max_right q (4 ^ k)

/-- `max(q, 4^k) = (max(q, 4^k) / 4^k) * 4^k` in `ℝ`. -/
theorem paddedCalls_eq_mul (q k : ℕ) :
    ((max q (4 ^ k) : ℕ) : ℝ) =
      (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) * (4 : ℝ) ^ k := by
  have hN : ((4 : ℝ) ^ k) ≠ 0 := by positivity
  exact (div_mul_cancel₀ _ hN).symm

/-- Middle-range padding bounds (FL-27, C47): if `α · 2^k < max(q, 4^k) / 4^k < 2^k` with
`0 < α`, then `m' = 2^k · 4^k` satisfies `max(q, 4^k) ≤ m' ≤ (1 / α) · max(q, 4^k)`. -/
theorem middle_pad_le {q k : ℕ} {α : ℝ} (hα : 0 < α)
    (hgt : α * (2 : ℝ) ^ k < ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k)
    (hlt : ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k < (2 : ℝ) ^ k) :
    max q (4 ^ k) ≤ 2 ^ k * 4 ^ k ∧
      ((2 ^ k * 4 ^ k : ℕ) : ℝ) ≤ (1 / α) * ((max q (4 ^ k) : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hcast : ((2 ^ k * 4 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
    push_cast
    rfl
  constructor
  · have hlt' : ((max q (4 ^ k) : ℕ) : ℝ) < ((2 ^ k * 4 ^ k : ℕ) : ℝ) := by
      rw [hcast]
      exact (div_lt_iff₀ hN).mp hlt
    exact_mod_cast hlt'.le
  · have hgt' : α * ((2 ^ k * 4 ^ k : ℕ) : ℝ) < ((max q (4 ^ k) : ℕ) : ℝ) := by
      rw [hcast]
      have h := (lt_div_iff₀ hN).mp hgt
      linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]
    exact hgt'.le

/-- Middle-range threshold transfer (for `lemma4` / `middle_range_instance`): if `α n < b`,
`0 < α`, `0 ≤ n`, `0 ≤ ε`, and `b³ ε ≤ α³ c₂`, then `n³ ε ≤ c₂`. -/
theorem middle_pad_cube_mul_le {b n α c₂ ε : ℝ} (hα : 0 < α) (hn : 0 ≤ n) (hε : 0 ≤ ε)
    (hgt : α * n < b) (hsmall : b ^ 3 * ε ≤ α ^ 3 * c₂) :
    n ^ 3 * ε ≤ c₂ := by
  have hα3 : (0 : ℝ) < α ^ 3 := pow_pos hα 3
  have hcube : α ^ 3 * n ^ 3 ≤ b ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hα.le hn) hgt.le 3
  have hmul : α ^ 3 * (n ^ 3 * ε) ≤ α ^ 3 * c₂ :=
    calc α ^ 3 * (n ^ 3 * ε) = (α ^ 3 * n ^ 3) * ε := by ring
      _ ≤ b ^ 3 * ε := mul_le_mul_of_nonneg_right hcube hε
      _ ≤ α ^ 3 * c₂ := hsmall
  exact le_of_mul_le_mul_left hmul hα3

/-- Middle-range lower-bound transfer (for `middle_range_bound`, C47): if `α n < b`, `0 < α`,
`0 ≤ n`, `0 ≤ ε`, and `c₂ ≤ n³ ε`, then `α³ c₂ ≤ b³ ε`. -/
theorem middle_pad_cube_mul_ge {b n α c₂ ε : ℝ} (hα : 0 < α) (hn : 0 ≤ n) (hε : 0 ≤ ε)
    (hgt : α * n < b) (hge : c₂ ≤ n ^ 3 * ε) :
    α ^ 3 * c₂ ≤ b ^ 3 * ε := by
  have hcube : α ^ 3 * n ^ 3 ≤ b ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hα.le hn) hgt.le 3
  calc α ^ 3 * c₂ ≤ α ^ 3 * (n ^ 3 * ε) := mul_le_mul_of_nonneg_left hge (pow_pos hα 3).le
    _ = (α ^ 3 * n ^ 3) * ε := by ring
    _ ≤ b ^ 3 * ε := mul_le_mul_of_nonneg_right hcube hε

end LCLemma4Aux

/-! ### From a `CenteredTestInstance` to an error lower bound (LC §5.5, C16) -/

section FromInstance

/-- **Eq. `(backward)` in linear form** (LC §5.5 `goallb_of_instance`): a `CenteredTestInstance`
for a protocol with `P.ErrLE ε`, signed mean at least `κ`, and `normD + normM ≤ C b'^{3/2}`
yields `κ ≤ 2 √ε C b'^{3/2}`. -/
theorem goallb_of_instance {k D : ℕ} [NeZero D] {S : TC.Sectors k D}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (I : TC.CenteredTestInstance S P) {ε κ C b' : ℝ}
    (hP : P.ErrLE ε) (hm : κ ≤ I.mean)
    (hn : I.normD + I.normM ≤ C * b' ^ ((3 : ℝ) / 2)) :
    κ ≤ 2 * Real.sqrt ε * C * b' ^ ((3 : ℝ) / 2) := by
  simpa [mul_assoc] using I.le_two_mul_sqrt hP hm hn

/-- **Cubic error bound from a padded `CenteredTestInstance`** (LC C16): if `0 ≤ κ ≤ I.mean`,
`I.normD + I.normM ≤ C b'^{3/2}`, and `0 < b' ≤ A b` (with `0 < C`, `0 < A`), then
`κ² / (4 C² A³) ≤ b³ ε`. -/
theorem cube_mul_err_of_instance {k D : ℕ} [NeZero D] {S : TC.Sectors k D}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (I : TC.CenteredTestInstance S P) {ε κ C A b b' : ℝ}
    (hP : P.ErrLE ε) (hκ : 0 ≤ κ) (hC : 0 < C) (hA : 0 < A)
    (hb' : 0 < b') (hb'A : b' ≤ A * b)
    (hm : κ ≤ I.mean) (hn : I.normD + I.normM ≤ C * b' ^ ((3 : ℝ) / 2)) :
    κ ^ 2 / (4 * C ^ 2 * A ^ 3) ≤ b ^ 3 * ε := by
  have hbnd := TC.bound_of_instance I hP hκ hm hn
  have hsq32 : (b' ^ ((3 : ℝ) / 2)) ^ 2 = b' ^ 3 :=
    LCLemma4Aux.rpow_three_halves_sq hb'.le
  have hb'3 : 0 < b' ^ 3 := pow_pos hb' 3
  have hA3 : 0 < A ^ 3 := pow_pos hA 3
  have h1 : κ ^ 2 / (4 * C ^ 2) ≤ b' ^ 3 * ε := by
    have hmul := mul_le_mul_of_nonneg_left hbnd hb'3.le
    have heq : b' ^ 3 * (κ / (2 * (C * b' ^ ((3 : ℝ) / 2)))) ^ 2 = κ ^ 2 / (4 * C ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hsq32]
      field_simp [hC.ne', hb'.ne']
      ring
    rwa [heq] at hmul
  have hcube : b' ^ 3 ≤ A ^ 3 * b ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb'.le hb'A 3
  have h2 : κ ^ 2 / (4 * C ^ 2) ≤ A ^ 3 * (b ^ 3 * ε) := by
    calc κ ^ 2 / (4 * C ^ 2) ≤ b' ^ 3 * ε := h1
      _ ≤ (A ^ 3 * b ^ 3) * ε := mul_le_mul_of_nonneg_right hcube hP.nonneg
      _ = A ^ 3 * (b ^ 3 * ε) := by ring
  rw [show κ ^ 2 / (4 * C ^ 2 * A ^ 3) = (κ ^ 2 / (4 * C ^ 2)) / A ^ 3 by ring]
  exact (div_le_iff₀' hA3).mpr h2

end FromInstance

/-! ### Middle-range padding (`α n < b < n`, LC C47, FL-27) -/

section MiddleRange

/-- **Middle-range Lemma 4 instance by padding** (LC C47, FL-27): for any `0 < α`, if
`α · 2^k < max(q, 4^k) / 4^k < 2^k` and `(max(q, 4^k) / 4^k)³ ε ≤ α³ c₂`, padding the tree to
`m' = 2^k · 4^k` slots per box (`b' = 2^k`) and applying `TC.regime2_instance` produces a
`CenteredTestInstance` with mean at least `3 / 64` and `normD + normM ≤ C₂ (m' / 4^k)^{3/2}`. -/
theorem middle_range_instance (h10 : TC.Lemma10Statement) {α : ℝ} (hα : 0 < α) :
    ∃ (c₂ C₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          α * (2 : ℝ) ^ k < ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k →
          ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k < (2 : ℝ) ^ k →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ α ^ 3 * c₂ →
          ∃ (m' : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ (1 / α) * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            (3 : ℝ) / 64 ≤ I.mean ∧
            I.normD + I.normM ≤ C₂ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, hmain⟩ := TC.regime2_instance h10
  refine ⟨c₂, C₂, n₂, hc₂, hC₂, fun k D _ hD hn q M _ _ T ε hgt hlt hT hsmall => ?_⟩
  let m' : ℕ := 2 ^ k * 4 ^ k
  obtain ⟨hm', hm'A⟩ := LCLemma4Aux.middle_pad_le hα hgt hlt
  obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m' ((le_max_left q (4 ^ k)).trans hm')
  have hP : P.ErrLE ε := hImpl.errLE hT
  have hsmall' : ((2 : ℝ) ^ k) ^ 3 * ε ≤ c₂ :=
    LCLemma4Aux.middle_pad_cube_mul_le hα (by positivity) hP.nonneg hgt hsmall
  have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
    simp only [m']
    push_cast
    rfl
  obtain ⟨I, hmean, hnorm⟩ :=
    hmain k D hD hn ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP hsmall'
  have hratio : (m' : ℝ) / (4 : ℝ) ^ k = (2 : ℝ) ^ k := by
    rw [hm'_eq, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨m', P, I, hm', hm'A, hAlt, hImpl, hmean, ?_⟩
  rwa [hratio]

/-- **Middle-range error lower bound** (LC C47, FL-27): for any `0 < α`, if
`α · 2^k < max(q, 4^k) / 4^k < 2^k`, padding to `m' = 2^k · 4^k` slots per box and applying
`TC.regime2` yields `α³ c₂ ≤ (max(q, 4^k) / 4^k)³ ε`. -/
theorem middle_range_bound (h10 : TC.Lemma10Statement) {α : ℝ} (hα : 0 < α) :
    ∃ (c₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₂ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          α * (2 : ℝ) ^ k < ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k →
          ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k < (2 : ℝ) ^ k →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          α ^ 3 * c₂ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨c₂, n₂, hc₂, hmain⟩ := TC.regime2 h10
  refine ⟨c₂, n₂, hc₂, fun k D _ hD hn q M _ _ T ε hgt hlt hT => ?_⟩
  let m' : ℕ := 2 ^ k * 4 ^ k
  obtain ⟨hm', _⟩ := LCLemma4Aux.middle_pad_le hα hgt hlt
  obtain ⟨P, hAlt, hP⟩ := TC.schedule_errLE T m' ((le_max_left q (4 ^ k)).trans hm') hT
  have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
    simp only [m']
    push_cast
    rfl
  have hge : c₂ ≤ ((2 : ℝ) ^ k) ^ 3 * ε :=
    hmain k D hD hn ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP
  exact LCLemma4Aux.middle_pad_cube_mul_ge hα (by positivity) hP.nonneg hgt hge

end MiddleRange

/-! ### Lemma 4 (`lem:backward`, LC C15, master plan 3.6) -/

section Lemma4

/-- **Lemma 4 (`lem:backward`, LC C15, master plan Part 3.6)**: from `Lemma9Statement` and
`Lemma10Statement`, there are `n₄ : ℕ`, `c₄, κ₄, C₄ > 0`, and `A₄ ≥ 1` with the following
property.  For every `k, D` with `6 · 2^k ≤ D` and `n₄ ≤ 2^k`, every query tree `T` of budget `q`
on `Fin D` whose error is at most `ε` for every pair of complete Kraus families, and
`b³ ε ≤ c₄` (where `b = max(q, 4^k) / 4^k`), there exist `m' ∈ [max(q, 4^k), A₄ · max(q, 4^k)]`,
an alternating protocol `P` of `m'` slots per box implementing `T`, and a `CenteredTestInstance`
`I` for `P` with `κ₄ ≤ I.mean` and `I.normD + I.normM ≤ C₄ (m' / 4^k)^{3/2}`. -/
theorem lemma4 (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement) :
    ∃ (n₄ : ℕ) (c₄ κ₄ C₄ A₄ : ℝ),
      0 < c₄ ∧ 0 < κ₄ ∧ 0 < C₄ ∧ 1 ≤ A₄ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₄ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c₄ →
          ∃ (m' : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ A₄ * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            κ₄ ≤ I.mean ∧
            I.normD + I.normM ≤ C₄ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
  obtain ⟨c₁, κ₁, C₁, α, n₁, hc₁, hκ₁, hC₁, hα, hα1, hreg1⟩ := TC.regime1_instance h9
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, hreg2⟩ := TC.regime2_instance h10
  have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
  have hα3_le_one : α ^ 3 ≤ 1 := pow_le_one₀ hα.le hα1
  have hA4 : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
  refine ⟨max n₁ n₂, min c₁ (α ^ 3 * c₂), min κ₁ ((3 : ℝ) / 64), max C₁ C₂, 1 / α,
    lt_min hc₁ (mul_pos hα3_pos hc₂), lt_min hκ₁ (by norm_num),
    lt_of_lt_of_le hC₁ (le_max_left _ _), hA4, ?_⟩
  intro k D _ hD hn q M _ _ T ε hT hsmall
  have hn1 : n₁ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ 2 ^ k := (le_max_right _ _).trans hn
  let m : ℕ := max q (4 ^ k)
  let b : ℝ := (m : ℝ) / (4 : ℝ) ^ k
  have hm_eq : (m : ℝ) = b * (4 : ℝ) ^ k := LCLemma4Aux.paddedCalls_eq_mul q k
  have hb1 : (1 : ℝ) ≤ b := LCLemma4Aux.paddedRatio_ge_one q k
  have hb0 : 0 ≤ b := le_trans zero_le_one hb1
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb32_nonneg : 0 ≤ b ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hb0 _
  by_cases hlow : b ≤ α * (2 : ℝ) ^ k
  · obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m (le_max_left q (4 ^ k))
    have hP : P.ErrLE ε := hImpl.errLE hT
    obtain ⟨I, hmean, hnorm⟩ :=
      hreg1 k D hD hn1 b m hb1 hlow hm_eq P hAlt ε hP (hsmall.trans (min_le_left _ _))
    refine ⟨m, P, I, le_rfl, le_mul_of_one_le_left hm0 hA4, hAlt, hImpl,
      (min_le_left _ _).trans hmean, ?_⟩
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb32_nonneg)
  · push_neg at hlow
    by_cases hhigh : (2 : ℝ) ^ k ≤ b
    · obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m (le_max_left q (4 ^ k))
      have hP : P.ErrLE ε := hImpl.errLE hT
      have hsmall2 : b ^ 3 * ε ≤ c₂ :=
        (hsmall.trans (min_le_right _ _)).trans (mul_le_of_le_one_left hc₂.le hα3_le_one)
      obtain ⟨I, hmean, hnorm⟩ :=
        hreg2 k D hD hn2 b m hhigh hm_eq P hAlt ε hP hsmall2
      refine ⟨m, P, I, le_rfl, le_mul_of_one_le_left hm0 hA4, hAlt, hImpl,
        (min_le_right _ _).trans hmean, ?_⟩
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb32_nonneg)
    · push_neg at hhigh
      let m' : ℕ := 2 ^ k * 4 ^ k
      obtain ⟨hm', hm'A⟩ := LCLemma4Aux.middle_pad_le hα hlow hhigh
      obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m' ((le_max_left q (4 ^ k)).trans hm')
      have hP : P.ErrLE ε := hImpl.errLE hT
      have hsmall' : ((2 : ℝ) ^ k) ^ 3 * ε ≤ c₂ :=
        LCLemma4Aux.middle_pad_cube_mul_le hα (by positivity) hP.nonneg hlow
          (hsmall.trans (min_le_right _ _))
      have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
        simp only [m']
        push_cast
        rfl
      obtain ⟨I, hmean, hnorm⟩ :=
        hreg2 k D hD hn2 ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP hsmall'
      have hratio : (m' : ℝ) / (4 : ℝ) ^ k = (2 : ℝ) ^ k := by
        rw [hm'_eq, mul_div_cancel_right₀ _ (by positivity)]
      refine ⟨m', P, I, hm', hm'A, hAlt, hImpl, (min_le_right _ _).trans hmean, ?_⟩
      rw [hratio]
      exact hnorm.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

/-- Two-list wrapper for `lemma4` (for `TCFinal`). -/
theorem lemma4_of_twoList (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    ∃ (n₄ : ℕ) (c₄ κ₄ C₄ A₄ : ℝ),
      0 < c₄ ∧ 0 < κ₄ ∧ 0 < C₄ ∧ 1 ≤ A₄ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₄ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c₄ →
          ∃ (m' : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ A₄ * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            κ₄ ≤ I.mean ∧
            I.normD + I.normM ≤ C₄ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) :=
  lemma4 (TC.lemma9Statement_of_twoList h9) (TC.lemma10Statement_of_twoList h10)

end Lemma4

/-! ### Eq. `(goallb)` and its small-error query lower bound (LC C16, consumer `LCPairs`) -/

section GoalLB

/-- **Eq. `(goallb)` (LC C16)**: combining Lemma 4 with eq. `(backward)`, there are `n₁₆ : ℕ`
and `c₁₆ > 0` such that for every `k, D` with `6 · 2^k ≤ D` and `n₁₆ ≤ 2^k` and every query tree
`T` of budget `q` on `Fin D` with error at most `ε` for all pairs of complete Kraus families,
`c₁₆ ≤ (max(q, 4^k) / 4^k)³ ε`. -/
theorem goallb (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement) :
    ∃ (n₁₆ : ℕ) (c₁₆ : ℝ), 0 < c₁₆ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₁₆ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          c₁₆ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨n₄, c₄, κ₄, C₄, A₄, hc₄, hκ₄, hC₄, hA₄, hmain⟩ := lemma4 h9 h10
  have hA4_pos : 0 < A₄ := lt_of_lt_of_le one_pos hA₄
  refine ⟨n₄, min c₄ (κ₄ ^ 2 / (4 * C₄ ^ 2 * A₄ ^ 3)),
    lt_min hc₄ (by positivity), fun k D _ hD hn q M _ _ T ε hT => ?_⟩
  let b : ℝ := ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k
  rcases le_or_gt (b ^ 3 * ε) c₄ with hsmall | hlarge
  · obtain ⟨m', P, I, hm', hm'A, _, hImpl, hmean, hnorm⟩ :=
      hmain k D hD hn T ε hT hsmall
    have hP : P.ErrLE ε := hImpl.errLE hT
    have hN : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    let b' : ℝ := (m' : ℝ) / (4 : ℝ) ^ k
    have hm'_pos : 0 < m' :=
      lt_of_lt_of_le (by positivity : 0 < 4 ^ k) ((le_max_right q (4 ^ k)).trans hm')
    have hb'_pos : 0 < b' := div_pos (by exact_mod_cast hm'_pos) hN
    have hb'A : b' ≤ A₄ * b := by
      calc (m' : ℝ) / (4 : ℝ) ^ k
          ≤ (A₄ * ((max q (4 ^ k) : ℕ) : ℝ)) / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hm'A hN.le
        _ = A₄ * b := mul_div_assoc _ _ _
    exact (min_le_right _ _).trans
      (cube_mul_err_of_instance I hP hκ₄.le hC₄ hA4_pos hb'_pos hb'A hmean hnorm)
  · exact (min_le_left _ _).trans hlarge.le

/-- Two-list wrapper for `goallb`. -/
theorem goallb_of_twoList (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    ∃ (n₁₆ : ℕ) (c₁₆ : ℝ), 0 < c₁₆ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₁₆ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          c₁₆ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε :=
  goallb (TC.lemma9Statement_of_twoList h9) (TC.lemma10Statement_of_twoList h10)

/-- Second part of C16 (step 1): if `ε < c` and `c ≤ (max(q, 4^k) / 4^k)³ ε`, then `4^k < q`. -/
theorem gt_four_pow_of_goallb {q k : ℕ} {c ε : ℝ} (hεc : ε < c)
    (h : c ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε) : 4 ^ k < q := by
  by_contra hlt
  have hle : q ≤ 4 ^ k := Nat.le_of_not_lt hlt
  rw [max_eq_right hle] at h
  have hN : ((4 : ℝ) ^ k) ≠ 0 := by positivity
  have h1 : (((4 ^ k : ℕ) : ℝ) / (4 : ℝ) ^ k) = 1 := by
    push_cast
    exact div_self hN
  rw [h1] at h
  linarith

/-- Second part of C16 (step 2, for `LCPairs`): if `0 < ε < c` and
`c ≤ (max(q, 4^k) / 4^k)³ ε`, then `c^{1/3} · 4^k / ε^{1/3} ≤ q`. -/
theorem query_lower_of_goallb {q k : ℕ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hεc : ε < c)
    (h : c ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε) :
    c ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  have hgt : 4 ^ k < q := gt_four_pow_of_goallb hεc h
  rw [max_eq_left hgt.le] at h
  have hN : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hcube :
      (c ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3)) ^ 3 ≤ (q : ℝ) ^ 3 := by
    rw [div_pow, mul_pow, LCLemma4Aux.rpow_one_third_cube hc.le,
      LCLemma4Aux.rpow_one_third_cube hε.le, div_le_iff₀ hε]
    rw [div_pow] at h
    have hmul := mul_le_mul_of_nonneg_right h (pow_pos hN 3).le
    have heq : ((q : ℝ) ^ 3 / ((4 : ℝ) ^ k) ^ 3 * ε) * ((4 : ℝ) ^ k) ^ 3 = (q : ℝ) ^ 3 * ε := by
      field_simp [hN.ne']
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg q) (by norm_num : 3 ≠ 0)).mp hcube

/-- **Small-error query lower bound from `goallb`** (LC C16, second sentence; consumer `LCPairs`):
for `0 < ε < c₁₆`, every query tree `T` on `Fin D` (`6 · 2^k ≤ D`, `n₁₆ ≤ 2^k`) with error at
most `ε` for all pairs satisfies `4^k < q` and `c₁₆^{1/3} · 4^k / ε^{1/3} ≤ q`. -/
theorem goallb_small_err (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement) :
    ∃ (n₁₆ : ℕ) (c₁₆ : ℝ), 0 < c₁₆ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₁₆ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ), 0 < ε → ε < c₁₆ →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          4 ^ k < q ∧ c₁₆ ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨n₁₆, c₁₆, hc, hmain⟩ := goallb h9 h10
  refine ⟨n₁₆, c₁₆, hc, fun k D _ hD hn q M _ _ T ε hε hεc hT => ?_⟩
  have h := hmain k D hD hn T ε hT
  exact ⟨gt_four_pow_of_goallb hεc h, query_lower_of_goallb hc hε hεc h⟩

end GoalLB

/-! ### Family-local Lemma 4 and eq. `(goallb)` (`*_of_error`, `*_of_twoListOn`) -/

section FamilyLocal

/-- Tree-level family-local error bound on all equal-budget regime-1 pairs `fam1Eq`. -/
def TreeErrOnFam1Eq {k D q : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M]
    (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
    (S : TC.Sectors k D) (ε : ℝ) : Prop :=
  ∀ (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k (TC.Dat k)),
    TC.simulationError T
      (TC.krausOf (LC.boxA1 S p η θ).iso) (TC.krausOf (LC.boxB1 S p η 1 θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hp hη θ))
      (TC.krausOf_complete (LC.boxB1_iso S hp hη ⟨zero_le_one, le_rfl⟩ θ)) ≤ ε

/-- Tree-level family-local error bound on all regime-2 pairs `boxA2` (`τ ∈ [-1, 1]`) and
`mixA2` (`τ = 0`) against `boxB2`. -/
def TreeErrOnFam2 {k D q : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M]
    (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
    (S : TC.Sectors k D) (ε : ℝ) : Prop :=
  (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k),
    TC.simulationError T
      (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) ∧
  (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
    TC.simulationError T
      (TC.krausOf (LC.mixA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)

theorem TreeErrOnFam1Eq.errLEOnFam1_of_implements {k D q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M]
    {T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)}
    {S : TC.Sectors k D} {ε : ℝ} (hT : TreeErrOnFam1Eq T S ε)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (hImpl : P.Implements T) (p η : ℝ) :
    TC.ErrLEOnFam1 (TC.Dat k) P S p η p η 1 ε := by
  intro hp hη _ _ _ θ
  rw [hImpl.error_eq]
  exact hT p η hp hη θ

theorem TreeErrOnFam2.errLEOnFam2_of_implements {k D q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M]
    {T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)}
    {S : TC.Sectors k D} {ε : ℝ} (hT : TreeErrOnFam2 T S ε)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (hImpl : P.Implements T) (p : ℝ) :
    TC.ErrLEOnFam2 P S p ε := by
  refine ⟨fun hp τ hτ H Y θ => ?_, fun hp θ => ?_⟩
  · rw [hImpl.error_eq]; exact hT.1 p hp τ hτ H Y θ
  · rw [hImpl.error_eq]; exact hT.2 p hp θ

/-- **Eq. `(backward)` in linear form (family-local)**: from `I.fam.ErrOn P ε`. -/
theorem goallb_of_instance_of_error {k D : ℕ} [NeZero D] {S : TC.Sectors k D}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (I : TC.CenteredTestInstance S P) {ε κ C b' : ℝ}
    (hP : I.fam.ErrOn P ε) (hm : κ ≤ I.mean)
    (hn : I.normD + I.normM ≤ C * b' ^ ((3 : ℝ) / 2)) :
    κ ≤ 2 * Real.sqrt ε * C * b' ^ ((3 : ℝ) / 2) := by
  simpa [mul_assoc] using I.le_two_mul_sqrt_of_error hP hm hn

/-- **Cubic error bound from a padded `CenteredTestInstance` (family-local)**:
from `I.fam.ErrOn P ε`. -/
theorem cube_mul_err_of_instance_of_error {k D : ℕ} [NeZero D] {S : TC.Sectors k D}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (I : TC.CenteredTestInstance S P) {ε κ C A b b' : ℝ}
    (hP : I.fam.ErrOn P ε) (hκ : 0 ≤ κ) (hC : 0 < C) (hA : 0 < A)
    (hb' : 0 < b') (hb'A : b' ≤ A * b)
    (hm : κ ≤ I.mean) (hn : I.normD + I.normM ≤ C * b' ^ ((3 : ℝ) / 2)) :
    κ ^ 2 / (4 * C ^ 2 * A ^ 3) ≤ b ^ 3 * ε := by
  have hbnd := TC.bound_of_instance_of_error I hP hκ hm hn
  have hsq32 : (b' ^ ((3 : ℝ) / 2)) ^ 2 = b' ^ 3 :=
    LCLemma4Aux.rpow_three_halves_sq hb'.le
  have hb'3 : 0 < b' ^ 3 := pow_pos hb' 3
  have hA3 : 0 < A ^ 3 := pow_pos hA 3
  have h1 : κ ^ 2 / (4 * C ^ 2) ≤ b' ^ 3 * ε := by
    have hmul := mul_le_mul_of_nonneg_left hbnd hb'3.le
    have heq : b' ^ 3 * (κ / (2 * (C * b' ^ ((3 : ℝ) / 2)))) ^ 2 = κ ^ 2 / (4 * C ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hsq32]
      field_simp [hC.ne', hb'.ne']
      ring
    rwa [heq] at hmul
  have hcube : b' ^ 3 ≤ A ^ 3 * b ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb'.le hb'A 3
  have h2 : κ ^ 2 / (4 * C ^ 2) ≤ A ^ 3 * (b ^ 3 * ε) := by
    calc κ ^ 2 / (4 * C ^ 2) ≤ b' ^ 3 * ε := h1
      _ ≤ (A ^ 3 * b ^ 3) * ε := mul_le_mul_of_nonneg_right hcube hP.nonneg
      _ = A ^ 3 * (b ^ 3 * ε) := by ring
  rw [show κ ^ 2 / (4 * C ^ 2 * A ^ 3) = (κ ^ 2 / (4 * C ^ 2)) / A ^ 3 by ring]
  exact (div_le_iff₀' hA3).mpr h2

/-- **Middle-range Lemma 4 instance by padding (family-local)**: from `TC.Lemma10StatementOn` and
`TreeErrOnFam2`. -/
theorem middle_range_instance_of_error (h10 : TC.Lemma10StatementOn) {α : ℝ} (hα : 0 < α) :
    ∃ (δ c₂ C₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          α * (2 : ℝ) ^ k < ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k →
          ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k < (2 : ℝ) ^ k →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ α ^ 3 * c₂ →
          ∃ (m' : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ (1 / α) * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            I.fam.ErrOn P ε ∧
            (∀ (hp : δ / ((2 : ℝ) ^ k) ^ 2 ∈ Set.Icc (0 : ℝ) 1),
              I.fam = LC.fam2 (TC.Sectors.std hD) (δ / ((2 : ℝ) ^ k) ^ 2) 0 0 0 hp
                ⟨by norm_num, by norm_num⟩) ∧
            (3 : ℝ) / 64 ≤ I.mean ∧
            I.normD + I.normM ≤ C₂ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, c₂, C₂, n₂, hδ0, hδhalf, hc₂, hC₂, hmain⟩ := TC.regime2_instance_of_error h10
  refine ⟨δ, c₂, C₂, n₂, hδ0, hδhalf, hc₂, hC₂, fun k D _ hD hn q M _ _ T ε hgt hlt hT hsmall => ?_⟩
  let m' : ℕ := 2 ^ k * 4 ^ k
  obtain ⟨hm', hm'A⟩ := LCLemma4Aux.middle_pad_le hα hgt hlt
  obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m' ((le_max_left q (4 ^ k)).trans hm')
  have hP : TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ / ((2 : ℝ) ^ k) ^ 2) ε :=
    hT.errLEOnFam2_of_implements hImpl _
  have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpIcc : δ / ((2 : ℝ) ^ k) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ0.le (sq_nonneg _),
      ((div_le_self hδ0.le (one_le_pow₀ h2k1)).trans hδhalf).trans (by norm_num)⟩
  have hsmall' : ((2 : ℝ) ^ k) ^ 3 * ε ≤ c₂ :=
    LCLemma4Aux.middle_pad_cube_mul_le hα (by positivity) (hP.nonneg hpIcc) hgt hsmall
  have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
    simp only [m']; push_cast; rfl
  obtain ⟨I, hIerr, hIfam, hmean, hnorm⟩ :=
    hmain k D hD hn ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP hsmall'
  have hratio : (m' : ℝ) / (4 : ℝ) ^ k = (2 : ℝ) ^ k := by
    rw [hm'_eq, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨m', P, I, hm', hm'A, hAlt, hImpl, hIerr, hIfam, hmean, ?_⟩
  rwa [hratio]

/-- **Middle-range error lower bound (family-local)**: from `TC.Lemma10StatementOn` and
`TreeErrOnFam2`. -/
theorem middle_range_bound_of_error (h10 : TC.Lemma10StatementOn) {α : ℝ} (hα : 0 < α) :
    ∃ (c₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          α * (2 : ℝ) ^ k < ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k →
          ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k < (2 : ℝ) ^ k →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          α ^ 3 * c₂ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨δ, c₂, n₂, hδ0, hδhalf, hc₂, hmain⟩ := TC.regime2_of_error h10
  refine ⟨c₂, n₂, hc₂, fun k D _ hD hn q M _ _ T ε hgt hlt hT => ?_⟩
  let m' : ℕ := 2 ^ k * 4 ^ k
  obtain ⟨hm', _⟩ := LCLemma4Aux.middle_pad_le hα hgt hlt
  obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m' ((le_max_left q (4 ^ k)).trans hm')
  have hP : TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ / ((2 : ℝ) ^ k) ^ 2) ε :=
    hT.errLEOnFam2_of_implements hImpl _
  have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpIcc : δ / ((2 : ℝ) ^ k) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ0.le (sq_nonneg _),
      ((div_le_self hδ0.le (one_le_pow₀ h2k1)).trans hδhalf).trans (by norm_num)⟩
  have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
    simp only [m']; push_cast; rfl
  have hge : c₂ ≤ ((2 : ℝ) ^ k) ^ 3 * ε :=
    hmain k D hD hn ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP
  exact LCLemma4Aux.middle_pad_cube_mul_ge hα (by positivity) (hP.nonneg hpIcc) hgt hge

/-- **Lemma 4 (`lem:backward`, family-local)**: from `TC.Lemma9StatementOn` and
`TC.Lemma10StatementOn`, requiring the query tree `T` to have error at most `ε` only on the
equal-budget regime-1 family (`TreeErrOnFam1Eq`) and the regime-2 family (`TreeErrOnFam2`).
Also certifies `I.fam.ErrOn P ε` and preserves the exact family identity (`fam1Eq` or `fam2`). -/
theorem lemma4_of_error (h9 : TC.Lemma9StatementOn) (h10 : TC.Lemma10StatementOn) :
    ∃ (n₄ : ℕ) (c₄ κ₄ C₄ A₄ : ℝ),
      0 < c₄ ∧ 0 < κ₄ ∧ 0 < C₄ ∧ 1 ≤ A₄ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₄ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c₄ →
          ∃ (m' : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ A₄ * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            I.fam.ErrOn P ε ∧
            ((∃ (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam1Eq (TC.Sectors.std hD) p η hp hη) ∨
             (∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam2 (TC.Sectors.std hD) p 0 0 0 hp ⟨by norm_num, by norm_num⟩)) ∧
            κ₄ ≤ I.mean ∧
            I.normD + I.normM ≤ C₄ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ₁, γ₁, c₁, κ₁, C₁, α, n₁, hδ₁, hδ₁1, hγ₁, hγ₁1, hc₁, hκ₁, hC₁, hα, hα1, hreg1⟩ :=
    TC.regime1_instance_of_error h9
  obtain ⟨δ₂, c₂, C₂, n₂, hδ₂, hδ₂half, hc₂, hC₂, hreg2⟩ := TC.regime2_instance_of_error h10
  have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
  have hα3_le_one : α ^ 3 ≤ 1 := pow_le_one₀ hα.le hα1
  have hA4 : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
  refine ⟨max n₁ n₂, min c₁ (α ^ 3 * c₂), min κ₁ ((3 : ℝ) / 64), max C₁ C₂, 1 / α,
    lt_min hc₁ (mul_pos hα3_pos hc₂), lt_min hκ₁ (by norm_num),
    lt_of_lt_of_le hC₁ (le_max_left _ _), hA4, ?_⟩
  intro k D _ hD hn q M _ _ T ε hT1 hT2 hsmall
  have hn1 : n₁ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ 2 ^ k := (le_max_right _ _).trans hn
  let m : ℕ := max q (4 ^ k)
  let b : ℝ := (m : ℝ) / (4 : ℝ) ^ k
  have hm_eq : (m : ℝ) = b * (4 : ℝ) ^ k := LCLemma4Aux.paddedCalls_eq_mul q k
  have hb1 : (1 : ℝ) ≤ b := LCLemma4Aux.paddedRatio_ge_one q k
  have hb0 : 0 ≤ b := le_trans zero_le_one hb1
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb1
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb32_nonneg : 0 ≤ b ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hb0 _
  by_cases hlow : b ≤ α * (2 : ℝ) ^ k
  · obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m (le_max_left q (4 ^ k))
    have hP : TC.ErrLEOnFam1 (TC.Dat k) P (TC.Sectors.std hD)
        (δ₁ / b) (γ₁ / b) (δ₁ / b) (γ₁ / b) 1 ε :=
      hT1.errLEOnFam1_of_implements hImpl (δ₁ / b) (γ₁ / b)
    obtain ⟨I, hIerr, hIfam, hmean, hnorm⟩ :=
      hreg1 k D hD hn1 b m hb1 hlow hm_eq P hAlt ε hP (hsmall.trans (min_le_left _ _))
    have hp1 : δ₁ / b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hδ₁.le hbpos.le, div_le_one_of_le₀ (hδ₁1.trans hb1) hbpos.le⟩
    have hη1 : γ₁ / b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hγ₁.le hbpos.le, div_le_one_of_le₀ (hγ₁1.trans hb1) hbpos.le⟩
    refine ⟨m, P, I, le_rfl, le_mul_of_one_le_left hm0 hA4, hAlt, hImpl, hIerr,
      Or.inl ⟨δ₁ / b, γ₁ / b, hp1, hη1, hIfam hp1 hη1⟩,
      (min_le_left _ _).trans hmean, ?_⟩
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb32_nonneg)
  · push Not at hlow
    by_cases hhigh : (2 : ℝ) ^ k ≤ b
    · obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m (le_max_left q (4 ^ k))
      have hP : TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ₂ / b ^ 2) ε :=
        hT2.errLEOnFam2_of_implements hImpl (δ₂ / b ^ 2)
      have hsmall2 : b ^ 3 * ε ≤ c₂ :=
        (hsmall.trans (min_le_right _ _)).trans (mul_le_of_le_one_left hc₂.le hα3_le_one)
      obtain ⟨I, hIerr, hIfam, hmean, hnorm⟩ :=
        hreg2 k D hD hn2 b m hhigh hm_eq P hAlt ε hP hsmall2
      have hp2 : δ₂ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hδ₂.le (sq_nonneg _),
          ((div_le_self hδ₂.le (one_le_pow₀ hb1)).trans hδ₂half).trans (by norm_num)⟩
      refine ⟨m, P, I, le_rfl, le_mul_of_one_le_left hm0 hA4, hAlt, hImpl, hIerr,
        Or.inr ⟨δ₂ / b ^ 2, hp2, hIfam hp2⟩,
        (min_le_right _ _).trans hmean, ?_⟩
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb32_nonneg)
    · push Not at hhigh
      let m' : ℕ := 2 ^ k * 4 ^ k
      obtain ⟨hm', hm'A⟩ := LCLemma4Aux.middle_pad_le hα hlow hhigh
      obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m' ((le_max_left q (4 ^ k)).trans hm')
      have hP : TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ₂ / ((2 : ℝ) ^ k) ^ 2) ε :=
        hT2.errLEOnFam2_of_implements hImpl (δ₂ / ((2 : ℝ) ^ k) ^ 2)
      have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hp2 : δ₂ / ((2 : ℝ) ^ k) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hδ₂.le (sq_nonneg _),
          ((div_le_self hδ₂.le (one_le_pow₀ h2k1)).trans hδ₂half).trans (by norm_num)⟩
      have hsmall' : ((2 : ℝ) ^ k) ^ 3 * ε ≤ c₂ :=
        LCLemma4Aux.middle_pad_cube_mul_le hα (by positivity) (hP.nonneg hp2) hlow
          (hsmall.trans (min_le_right _ _))
      have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
        simp only [m']; push_cast; rfl
      obtain ⟨I, hIerr, hIfam, hmean, hnorm⟩ :=
        hreg2 k D hD hn2 ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP hsmall'
      have hratio : (m' : ℝ) / (4 : ℝ) ^ k = (2 : ℝ) ^ k := by
        rw [hm'_eq, mul_div_cancel_right₀ _ (by positivity)]
      refine ⟨m', P, I, hm', hm'A, hAlt, hImpl, hIerr,
        Or.inr ⟨δ₂ / ((2 : ℝ) ^ k) ^ 2, hp2, hIfam hp2⟩,
        (min_le_right _ _).trans hmean, ?_⟩
      rw [hratio]
      exact hnorm.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

/-- Two-list family-local wrapper for `lemma4_of_error`. -/
theorem lemma4_of_twoListOn (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn) :
    ∃ (n₄ : ℕ) (c₄ κ₄ C₄ A₄ : ℝ),
      0 < c₄ ∧ 0 < κ₄ ∧ 0 < C₄ ∧ 1 ≤ A₄ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₄ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c₄ →
          ∃ (m' : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ A₄ * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            I.fam.ErrOn P ε ∧
            ((∃ (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam1Eq (TC.Sectors.std hD) p η hp hη) ∨
             (∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam2 (TC.Sectors.std hD) p 0 0 0 hp ⟨by norm_num, by norm_num⟩)) ∧
            κ₄ ≤ I.mean ∧
            I.normD + I.normM ≤ C₄ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) :=
  lemma4_of_error (TC.lemma9StatementOn_of_twoListOn h9) (TC.lemma10StatementOn_of_twoListOn h10)

/-- **Eq. `(goallb)` (family-local)**: from `TC.Lemma9StatementOn`, `TC.Lemma10StatementOn`,
`TreeErrOnFam1Eq`, and `TreeErrOnFam2`. -/
theorem goallb_of_error (h9 : TC.Lemma9StatementOn) (h10 : TC.Lemma10StatementOn) :
    ∃ (n₁₆ : ℕ) (c₁₆ : ℝ), 0 < c₁₆ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₆ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          c₁₆ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨n₄, c₄, κ₄, C₄, A₄, hc₄, hκ₄, hC₄, hA₄, hmain⟩ := lemma4_of_error h9 h10
  have hA4_pos : 0 < A₄ := lt_of_lt_of_le one_pos hA₄
  refine ⟨n₄, min c₄ (κ₄ ^ 2 / (4 * C₄ ^ 2 * A₄ ^ 3)),
    lt_min hc₄ (by positivity), fun k D _ hD hn q M _ _ T ε hT1 hT2 => ?_⟩
  let b : ℝ := ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k
  rcases le_or_gt (b ^ 3 * ε) c₄ with hsmall | hlarge
  · obtain ⟨m', P, I, hm', hm'A, _, _, hIerr, -, hmean, hnorm⟩ :=
      hmain k D hD hn T ε hT1 hT2 hsmall
    have hN : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    let b' : ℝ := (m' : ℝ) / (4 : ℝ) ^ k
    have hm'_pos : 0 < m' :=
      lt_of_lt_of_le (by positivity : 0 < 4 ^ k) ((le_max_right q (4 ^ k)).trans hm')
    have hb'_pos : 0 < b' := div_pos (by exact_mod_cast hm'_pos) hN
    have hb'A : b' ≤ A₄ * b := by
      calc (m' : ℝ) / (4 : ℝ) ^ k
          ≤ (A₄ * ((max q (4 ^ k) : ℕ) : ℝ)) / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hm'A hN.le
        _ = A₄ * b := mul_div_assoc _ _ _
    exact (min_le_right _ _).trans
      (cube_mul_err_of_instance_of_error I hIerr hκ₄.le hC₄ hA4_pos hb'_pos hb'A hmean hnorm)
  · exact (min_le_left _ _).trans hlarge.le

/-- Two-list family-local wrapper for `goallb_of_error`. -/
theorem goallb_of_twoListOn (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn) :
    ∃ (n₁₆ : ℕ) (c₁₆ : ℝ), 0 < c₁₆ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₆ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          c₁₆ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε :=
  goallb_of_error (TC.lemma9StatementOn_of_twoListOn h9) (TC.lemma10StatementOn_of_twoListOn h10)

/-- **Small-error query lower bound (family-local)**: from `goallb_of_error`. -/
theorem goallb_small_err_of_error (h9 : TC.Lemma9StatementOn) (h10 : TC.Lemma10StatementOn) :
    ∃ (n₁₆ : ℕ) (c₁₆ : ℝ), 0 < c₁₆ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₆ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ), 0 < ε → ε < c₁₆ →
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          4 ^ k < q ∧ c₁₆ ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨n₁₆, c₁₆, hc, hmain⟩ := goallb_of_error h9 h10
  refine ⟨n₁₆, c₁₆, hc, fun k D _ hD hn q M _ _ T ε hε hεc hT1 hT2 => ?_⟩
  have h := hmain k D hD hn T ε hT1 hT2
  exact ⟨gt_four_pow_of_goallb hεc h, query_lower_of_goallb hc hε hεc h⟩

end FamilyLocal

end

end Indefinite.LC
