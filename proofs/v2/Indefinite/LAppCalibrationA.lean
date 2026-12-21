import Indefinite.LAppRecord
import Indefinite.LCPauli
import Indefinite.LAppLoewner

/-!
# Calibration normalizations and bounds, part A: matrices and sampled weights (`LAppCalibrationA`)

First, self-contained part of `LAppCalibration`, split at the boundary between `n × n` matrix /
sampled-weight calibration (`[H7]` (1)–(5)) and register-level operators / regime-2 transferred
weights (`[H7]` (6)–(10), in `Indefinite.LAppCalibration`).  Consumers import `LAppCalibration`
only.

**Paper.**
* Appendix B (`sections/force.tex`), `sec:follow`, eq. `(calibration)`:
  `𝒰_s(Q)`, `D_s(Q)` are positive scalar multiples of `C_s^u Q C_s^u`, `C_s^v Q C_s^v`, chosen so
  that `N⁻¹ ∑_{H ≠ I} av(𝒰_s(Hᵀ) Hᵀ) = 1 - 1/N =: κ` and `N⁻¹ ∑_L av(D_s(L) L) = 1`.
* Appendix E (`sections/sampling.tex`), `app:record`, eq. `(maps)`:
  `𝒰_i(M) = c_i C_i^u M C_i^u` with `c_i = κ / ((av C_i^u)² - av((C_i^u)²)/N)` and
  `D_s(L) = R_s L R_s` with `R_s = C_s^v / av C_s^v`;
  "Each estimate has trace one, so `av C_i ≥ (1 + 2λ)⁻¹` by Jensen's inequality.  Since
  `‖C_i‖ ≤ 2`, both maps are bounded."  Also `app:mark` (`I - √c_s C_s^u` has diagonal Gram block
  `av((I - √c_s C_s^u)²) = O(λ)` on good samples) and `app:reserve`
  (`N⁻¹ ∑_{H ≠ I} 𝒰_t(Hᵀ) Hᵀ = c_t (C_t av C_t - C_t² / N)`).

**Plan.**  Tier C outline Part 5.8 (row `LAppCalibration`); lower-bound appendix outline
Def D.4, claim `[H7]` steps (1)–(5), `[H17]` step (2), and §5.4 entry `LAppCalibration`.

## Contents

1. **Matrix-level calibration** for any `C : CMatrix (TC.Dat k)` (`n = 2^k`, `N = 4^k`):
   * `calibDenom C = (av C).re² - (av C²).re / N`, `calibScalar C = (1 - 1/N) / calibDenom C`,
     `normWeight C = (av C).re⁻¹ • C`, `calibU C Q = calibScalar C • (C * Q * C)`,
     `calibD C Q = normWeight C * Q * normWeight C`;
   * `avg_sq_le_card_mul_sq_avg`, `calibDenom_ge`, `calibDenom_pos`, `calibScalar_nonneg`,
     `calibScalar_pos`, `calibScalar_le`;
   * mark-perturbation estimates (`LAppMarkScore`, `[H17]` (2)): `calibScalar_sub_one_eq`,
     `avg_one_sub_sqrt_calibScalar_mul_sq_le`;
   * `avg_normWeight`, `normWeight_isHermitian`, `normWeight_posDef`, `norm_normWeight_le`;
   * Pauli calibration (`[H7]` (1)–(3)): `sum_calibU_mul_pauli`, `calibU_calib`,
     `sum_calibD_mul_pauli`, `calibD_calib`, Hermiticity and operator-norm bounds.
2. **Sampled weights on `LAppRecord`** (`Cu`, `Cv`, `Ci`):
   * `ci`, `Rv`, `Ui`, `Ds` with predictability (`*_dependsBefore`);
   * `Ci_posDef`, `Cu_posDef`, `Cv_posDef`, `Ci_le_two`, **`norm_Ci_le`**, `norm_Cu_le`,
     `avg_Si_le`, **`avg_Ci_ge`**, `avg_Ci_ge_high`, `ci_nonneg`, **`c_le`**, `c_le_two`,
     `norm_Rv_le`, `norm_Ui_le`, `norm_Ds_le`, **`calib_U`**, **`calib_D`**.

## Conventions

* `TC.Dat k = Fin k → Fin 2` is reducibly equal to `LC.Bits k`, is always `Nonempty` (card `2^k`
  by `LC.card_bits`), and `N = 4^k`.  Every statement is checked at `k = 0` (`n = 1`, `N = 1`,
  `κ = 0`, `calibScalar C = 0`, `univ.erase 0 = ∅`).
* `avg` is `LAppLoewner.avg`; `‖·‖` is the L2 operator norm (`Matrix.Norms.L2Operator`).
* For `0 ≤ λ ≤ 1/8`, `c_i ≤ (1 + 1/2^k)(1 + 2λ)² ≤ 75/32 ≤ 3` holds for all `k : ℕ` (`c_le`),
  and `c_i ≤ 125/64 ≤ 2` for `2 ≤ k` (`c_le_two`; at `k = 1`, `c_i` can exceed `2`).

## Proof routes

* `avg_sq_le_card_mul_sq_avg`: eigenvalues `λᵢ ≥ 0` of `hC.isHermitian`
  (`Matrix.PosSemidef.eigenvalues_nonneg`), `C.trace = ∑ λᵢ` and `(C ^ 2).trace = ∑ λᵢ²`
  (`TC.trace_cfc`), and `∑ λᵢ² ≤ (∑ λᵢ)²` (expand `(∑ λᵢ)² - ∑ λᵢ² = ∑_{i ≠ j} λᵢ λⱼ ≥ 0`).
* `calibScalar_le`: for `k = 0` LHS is `0 ≤ RHS`; for `1 ≤ k`,
  `1 - 1/4^k = (1 - 1/2^k)(1 + 1/2^k)` and `calibDenom C ≥ (1 - 1/2^k) u² > 0` (`calibDenom_ge`).
* `avg_one_sub_sqrt_calibScalar_mul_sq_le`: `1 - s C = (1 - s) I + s (1 - C)` with
  `s = √(calibScalar C) ≥ 0`; `(A + B)² ≤ 2 A² + 2 B²` for Hermitian `A, B` (since
  `2 A² + 2 B² - (A + B)² = (A - B)ᴴ (A - B) ⪰ 0`); apply `re_avg_mono`, and
  `(1 - s)² ≤ (c - 1)²` since `c - 1 = (s - 1)(s + 1)` with `s + 1 ≥ 1`.
* `sum_calibU_mul_pauli`: unfold `calibU`, use `LC.pauli_transpose_sandwich`,
  `LC.pauli_twirl_erase` and `avg_bits_eq`.
* `calibU_calib`: for `k = 0` both sides are `0`; for `1 ≤ k`, apply `avg` to
  `sum_calibU_mul_pauli`, use `ofReal_calibDenom hC.isHermitian` and `calibDenom_pos hk hC`.
* `sum_calibD_mul_pauli`: unfold `calibD`, apply `LC.pauli_twirl`, `avg_bits_eq`, `avg_normWeight`.
* `avg_Si_le`: `avg_bits_eq`, `LAppRecord.trace_Si`, `Finset.card_filter_le` (`card (Fin L) = L`).
* `avg_Ci_ge`: split on `(2⁻¹ : ℂ) • 1 ≤ 1 + (a : ℂ) • Si …` (`Ci_of_le` / `Ci_of_not_le`);
  reset gives `1 ≥ (1 + 2λ)⁻¹`, otherwise `posDef_of_scalar_le`, `avg_Si_le`, and
  `LAppLoewner.inv_le_re_avg_inv`.
* `c_le`, `c_le_two`: `calibScalar_le (Cu_posDef …) (by positivity) (avg_Ci_ge …)` gives
  `ci ≤ (1 + (2^k)⁻¹)(1 + 2λ)²`; handle `k = 0` directly (`ci = 0`), `1 ≤ k` via `(3/2)(5/4)² ≤ 3`,
  and `2 ≤ k` via `(5/4)(5/4)² ≤ 2`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Matrix-level calibration definitions (eq. `(maps)`) -/

section MatrixDefs

variable {k : ℕ}

/-- The normalized trace on `TC.Dat k = LC.Bits k` is `Tr A / 2 ^ k`. -/
theorem avg_bits_eq (A : CMatrix (TC.Dat k)) :
    avg A = A.trace / (2 ^ k : ℂ) := by
  rw [avg, LC.card_bits, Nat.cast_pow, Nat.cast_ofNat]

/-- **The calibration denominator** `(av C)² - av(C²)/N` (real part; exact for Hermitian `C`,
`ofReal_calibDenom`), with `N = 4 ^ k`. -/
def calibDenom (C : CMatrix (TC.Dat k)) : ℝ :=
  (avg C).re ^ 2 - (avg (C ^ 2)).re / (4 : ℝ) ^ k

/-- **The calibration scalar** `c(C) = κ / ((av C)² - av(C²)/N)` with `κ = 1 - 1/N` (eq. `(maps)`).
Real-valued so that `Real.sqrt (calibScalar C)` is directly available (`LAppMarkScore`); equals
`0` when `k = 0`. -/
def calibScalar (C : CMatrix (TC.Dat k)) : ℝ :=
  (1 - ((4 : ℝ) ^ k)⁻¹) / calibDenom C

/-- **The trace-normalized weight** `R(C) = (av C)⁻¹ • C` (eq. `(maps)`: `R_s = C_s^v / av C_s^v`),
using the real part of `av C` so that Hermiticity and positivity are preserved unconditionally. -/
def normWeight (C : CMatrix (TC.Dat k)) : CMatrix (TC.Dat k) :=
  ((avg C).re : ℂ)⁻¹ • C

/-- **The calibrated map `𝒰`** for a weight `C` (eq. `(maps)`): `𝒰(C, Q) = c(C) • (C Q C)`. -/
def calibU (C Q : CMatrix (TC.Dat k)) : CMatrix (TC.Dat k) :=
  (calibScalar C : ℂ) • (C * Q * C)

/-- **The calibrated map `D`** for a weight `C` (eq. `(maps)`): `D(C, Q) = R(C) Q R(C)`. -/
def calibD (C Q : CMatrix (TC.Dat k)) : CMatrix (TC.Dat k) :=
  normWeight C * Q * normWeight C

end MatrixDefs

/-! ### Matrix-level bounds and perturbation estimates -/

section MatrixBounds

variable {k : ℕ}

/-- For Hermitian `C`, the complex denominator `(av C)² - av(C²)/N` is the real `calibDenom C`. -/
theorem ofReal_calibDenom {C : CMatrix (TC.Dat k)} (hC : C.IsHermitian) :
    (calibDenom C : ℂ) = avg C ^ 2 - avg (C ^ 2) / (4 ^ k : ℂ) := by
  have hC2 : (C ^ 2).IsHermitian := by
    rw [sq]
    show (C * C)ᴴ = C * C
    rw [Matrix.conjTranspose_mul, hC.eq]
  rw [calibDenom, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, ofReal_re_avg hC, ofReal_re_avg hC2]

/-- For positive semidefinite `C`, `av(C²) ≤ n (av C)²` (since `∑ λᵢ² ≤ (∑ λᵢ)²` for `λᵢ ≥ 0`). -/
theorem avg_sq_le_card_mul_sq_avg {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) :
    (avg (C ^ 2)).re ≤ (2 : ℝ) ^ k * (avg C).re ^ 2 := by
  have hH := hC.isHermitian
  have hev : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hC.eigenvalues_nonneg i
  have htr : C.trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) := by
    have h := TC.trace_cfc hH (fun x : ℝ => x)
    rwa [TC.cfc_id_eq hH] at h
  have htr2 : (C ^ 2).trace = ∑ i, ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    have hsq : C ^ 2 = cfc (fun x : ℝ => x * x) C := by
      have h := TC.cfc_mul_cfc (fun x : ℝ => x) (fun x : ℝ => x) C
      rw [TC.cfc_id_eq hH, ← sq] at h
      exact h
    rw [hsq, TC.trace_cfc hH]
    simp only [sq]
  have h1 : (avg C).re = (∑ i, hH.eigenvalues i) / (2 : ℝ) ^ k := by
    rw [avg_bits_eq, htr, ← Complex.ofReal_sum, show (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]
  have h2 : (avg (C ^ 2)).re = (∑ i, hH.eigenvalues i ^ 2) / (2 : ℝ) ^ k := by
    rw [avg_bits_eq, htr2, ← Complex.ofReal_sum, show (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]
  have hsum : ∑ i, hH.eigenvalues i ^ 2 ≤ (∑ i, hH.eigenvalues i) ^ 2 := by
    calc ∑ i, hH.eigenvalues i ^ 2
        = ∑ i, hH.eigenvalues i * hH.eigenvalues i :=
          Finset.sum_congr rfl fun i _ => sq _
      _ ≤ ∑ i, hH.eigenvalues i * ∑ j, hH.eigenvalues j :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)) (hev i)
      _ = (∑ i, hH.eigenvalues i) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [h1, h2]
  rw [show (2 : ℝ) ^ k * ((∑ i, hH.eigenvalues i) / (2 : ℝ) ^ k) ^ 2 =
      (∑ i, hH.eigenvalues i) ^ 2 / (2 : ℝ) ^ k by field_simp [h2pos.ne']]
  exact div_le_div_of_nonneg_right hsum h2pos.le

/-- **Denominator lower bound**: `(1 - 1/n) (av C)² ≤ calibDenom C` for every `C ⪰ 0`. -/
theorem calibDenom_ge {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) :
    (1 - ((2 : ℝ) ^ k)⁻¹) * (avg C).re ^ 2 ≤ calibDenom C := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hsq : (avg (C ^ 2)).re / (4 : ℝ) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * (avg C).re ^ 2 := by
    rw [h4, div_le_iff₀ (mul_pos h2 h2)]
    calc (avg (C ^ 2)).re ≤ (2 : ℝ) ^ k * (avg C).re ^ 2 := avg_sq_le_card_mul_sq_avg hC
      _ = ((2 : ℝ) ^ k)⁻¹ * (avg C).re ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
        field_simp [h2.ne']
  unfold calibDenom
  linarith

/-- For `k ≥ 1` and `C ≻ 0`, the calibration denominator is strictly positive. -/
theorem calibDenom_pos (hk : 1 ≤ k) {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    0 < calibDenom C := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h1 : 0 < 1 - ((2 : ℝ) ^ k)⁻¹ := by
    have : ((2 : ℝ) ^ k)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  exact lt_of_lt_of_le (mul_pos h1 (pow_pos (re_avg_pos hC) 2)) (calibDenom_ge hC.posSemidef)

/-- The calibration scalar is nonnegative for every `C ⪰ 0` (and every `k`, including `k = 0`). -/
theorem calibScalar_nonneg {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) :
    0 ≤ calibScalar C := by
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hnum : 0 ≤ 1 - ((4 : ℝ) ^ k)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ h4)
  have hden : 0 ≤ calibDenom C :=
    (mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h2)) (sq_nonneg _)).trans
      (calibDenom_ge hC)
  exact div_nonneg hnum hden

/-- For `k ≥ 1` and `C ≻ 0`, the calibration scalar is strictly positive. -/
theorem calibScalar_pos (hk : 1 ≤ k) {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    0 < calibScalar C := by
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hnum : 0 < 1 - ((4 : ℝ) ^ k)⁻¹ := by
    have : ((4 : ℝ) ^ k)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
    linarith
  exact div_pos hnum (calibDenom_pos hk hC)

/-- **Upper bound on the calibration scalar** (`[H7]` (5)): for every `C ≻ 0` with `0 < u ≤ av C`,
`c(C) ≤ (1 + 1/n) / u²` (holds for `k = 0` as well, where `c(C) = 0`). -/
theorem calibScalar_le {C : CMatrix (TC.Dat k)} (hC : C.PosDef) {u : ℝ}
    (hu : 0 < u) (havg : u ≤ (avg C).re) :
    calibScalar C ≤ (1 + ((2 : ℝ) ^ k)⁻¹) / u ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [calibScalar]
    positivity
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h1sub : 0 < 1 - ((2 : ℝ) ^ k)⁻¹ := by
      have : ((2 : ℝ) ^ k)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2ge
      linarith
    have hnum_eq : 1 - ((4 : ℝ) ^ k)⁻¹ = (1 - ((2 : ℝ) ^ k)⁻¹) * (1 + ((2 : ℝ) ^ k)⁻¹) := by
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h4]
      field_simp [h2pos.ne']
      ring
    have hnum_nn : 0 ≤ 1 - ((4 : ℝ) ^ k)⁻¹ := by
      rw [hnum_eq]
      exact mul_nonneg h1sub.le (by positivity)
    have hden_ge : (1 - ((2 : ℝ) ^ k)⁻¹) * u ^ 2 ≤ calibDenom C :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le havg 2) h1sub.le).trans
        (calibDenom_ge hC.posSemidef)
    have hden_lb_pos : 0 < (1 - ((2 : ℝ) ^ k)⁻¹) * u ^ 2 := mul_pos h1sub (pow_pos hu 2)
    calc calibScalar C
        = (1 - ((4 : ℝ) ^ k)⁻¹) / calibDenom C := rfl
      _ ≤ (1 - ((4 : ℝ) ^ k)⁻¹) / ((1 - ((2 : ℝ) ^ k)⁻¹) * u ^ 2) :=
          div_le_div_of_nonneg_left hnum_nn hden_lb_pos hden_ge
      _ = (1 + ((2 : ℝ) ^ k)⁻¹) / u ^ 2 := by
          rw [hnum_eq, mul_div_mul_left _ _ h1sub.ne']

/-- **Exact deviation `c(C) - 1`** (for `LAppMarkScore`, `[H17]` (2)):
`c(C) - 1 = (1 - (av C)² + (av(C²) - 1)/N) / calibDenom C`. -/
theorem calibScalar_sub_one_eq (hk : 1 ≤ k) {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    calibScalar C - 1 =
      (1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k) / calibDenom C := by
  have hd : calibDenom C ≠ 0 := (calibDenom_pos hk hC).ne'
  rw [calibScalar, div_sub_one hd, calibDenom]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- **Diagonal Gram block of the mark perturbation** `D = I - √c C` (`LAppMarkScore`, `[H17]` (2),
matching `LAppBellWords.stack_gram_le_weighted`):
`av((I - √c C)(I - √c C)ᴴ) ≤ 2 (c - 1)² + 2 c av((I - C)²)`, for every `C ⪰ 0`. -/
theorem avg_one_sub_sqrt_calibScalar_mul_sq_le {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) :
    (avg ((1 - (Real.sqrt (calibScalar C) : ℂ) • C) *
        (1 - (Real.sqrt (calibScalar C) : ℂ) • C)ᴴ)).re ≤
      2 * (calibScalar C - 1) ^ 2 + 2 * calibScalar C * (avg ((1 - C) ^ 2)).re := by
  set c : ℝ := calibScalar C
  set s : ℝ := Real.sqrt c
  have hc0 : 0 ≤ c := calibScalar_nonneg hC
  have hs0 : 0 ≤ s := Real.sqrt_nonneg c
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc0
  set A : CMatrix (TC.Dat k) := ((1 - s : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))
  set B : CMatrix (TC.Dat k) := (s : ℂ) • (1 - C)
  have hsplit : (1 : CMatrix (TC.Dat k)) - (s : ℂ) • C = A + B := by
    simp only [A, B, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  have hAh : A.IsHermitian := by
    show Aᴴ = A
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hBh : B.IsHermitian := by
    show Bᴴ = B
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hC.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hABh : (A + B).IsHermitian := hAh.add hBh
  have hdiffh : (A - B).IsHermitian := hAh.sub hBh
  have hle : (A + B) * (A + B)ᴴ ≤ ((2 : ℝ) : ℂ) • (A * A) + ((2 : ℝ) : ℂ) • (B * B) := by
    rw [Matrix.le_iff, hABh.eq]
    have heq : ((2 : ℝ) : ℂ) • (A * A) + ((2 : ℝ) : ℂ) • (B * B) - (A + B) * (A + B) =
        (A - B)ᴴ * (A - B) := by
      rw [hdiffh.eq]
      simp only [Complex.ofReal_ofNat, two_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (A - B)
  have havgA : (avg (A * A)).re = (1 - s) ^ 2 := by
    have hAA : A * A = (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq,
        Complex.ofReal_mul]
    rw [hAA, avg_smul_one, Complex.ofReal_re]
  have havgB : (avg (B * B)).re = c * (avg ((1 - C) ^ 2)).re := by
    have hBB : B * B = (c : ℂ) • ((1 - C) ^ 2) := by
      change (s : ℂ) • (1 - C) * ((s : ℂ) • (1 - C)) = (c : ℂ) • ((1 - C) ^ 2)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq s, hs2, ← sq]
    rw [hBB, avg_smul, Complex.re_ofReal_mul]
  have h1s : (1 - s) ^ 2 ≤ (c - 1) ^ 2 := by
    have : (c - 1) ^ 2 - (1 - s) ^ 2 = (s - 1) ^ 2 * (s ^ 2 + 2 * s) := by
      rw [← hs2]; ring
    nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  calc (avg ((1 - (s : ℂ) • C) * (1 - (s : ℂ) • C)ᴴ)).re
      = (avg ((A + B) * (A + B)ᴴ)).re := by rw [hsplit]
    _ ≤ (avg (((2 : ℝ) : ℂ) • (A * A) + ((2 : ℝ) : ℂ) • (B * B))).re := re_avg_mono hle
    _ = 2 * (1 - s) ^ 2 + 2 * c * (avg ((1 - C) ^ 2)).re := by
        rw [avg_add, avg_smul, avg_smul, Complex.add_re, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, havgA, havgB]
        ring
    _ ≤ 2 * (c - 1) ^ 2 + 2 * c * (avg ((1 - C) ^ 2)).re := by linarith

/-- `av (normWeight C) = 1` for every `C ≻ 0`. -/
theorem avg_normWeight {C : CMatrix (TC.Dat k)} (hC : C.PosDef) : avg (normWeight C) = 1 := by
  have hpos : (avg C).re ≠ 0 := (re_avg_pos hC).ne'
  rw [normWeight, avg_smul]
  conv_lhs => rhs; rw [← ofReal_re_avg hC.isHermitian]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hpos)

theorem normWeight_isHermitian {C : CMatrix (TC.Dat k)} (hC : C.IsHermitian) :
    (normWeight C).IsHermitian := by
  show (((avg C).re : ℂ)⁻¹ • C)ᴴ = ((avg C).re : ℂ)⁻¹ • C
  rw [Matrix.conjTranspose_smul, hC.eq, Complex.star_def, map_inv₀, Complex.conj_ofReal]

theorem normWeight_posDef {C : CMatrix (TC.Dat k)} (hC : C.PosDef) : (normWeight C).PosDef := by
  have hpos : 0 < ((avg C).re)⁻¹ := inv_pos.2 (re_avg_pos hC)
  have h : normWeight C = ((((avg C).re)⁻¹ : ℝ) : ℂ) • C := by
    rw [normWeight, Complex.ofReal_inv]
  rw [h]
  exact hC.smul (Complex.zero_lt_real.2 hpos)

theorem norm_normWeight_le {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    ‖normWeight C‖ ≤ ‖C‖ / (avg C).re := by
  rw [normWeight, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (re_avg_pos hC).le,
    div_eq_inv_mul]

end MatrixBounds

/-! ### Pauli calibration of `calibU` and `calibD` (`[H7]` (1)–(3)) -/

section MatrixCalib

variable {k : ℕ}

/-- **Operator-level Pauli average of `calibU`** (`[H7]` (2), `sampling.tex` `app:reserve`):
`N⁻¹ ∑_{H ≠ I} 𝒰(C, Hᵀ) Hᵀ = c(C) (av(C) C - C² / N)`.  Holds for all `k` and all `C`. -/
theorem sum_calibU_mul_pauli (C : CMatrix (TC.Dat k)) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        calibU C (LC.pauli H)ᵀ * (LC.pauli H)ᵀ =
      (calibScalar C : ℂ) • (avg C • C - (4 ^ k : ℂ)⁻¹ • C ^ 2) := by
  have hterm : ∀ H : LC.PIdx k,
      calibU C (LC.pauli H)ᵀ * (LC.pauli H)ᵀ =
        (calibScalar C : ℂ) • (C * (LC.pauli H * C * LC.pauli H)) := by
    intro H
    rw [calibU, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (LC.pauli H)ᵀ C (LC.pauli H)ᵀ, LC.pauli_transpose_sandwich,
      Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Finset.smul_sum, smul_comm, ← Finset.mul_sum, ← Matrix.mul_smul, LC.pauli_twirl_erase C,
    ← avg_bits_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, ← sq]

/-- **Calibration of `calibU`** (`eq:calibration`, `[H7]` (2)):
`N⁻¹ ∑_{H ≠ I} av(𝒰(C, Hᵀ) Hᵀ) = 1 - 1/N = κ` for every `C ≻ 0` and every `k`. -/
theorem calibU_calib {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    (4 ^ k : ℂ)⁻¹ * ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        avg (calibU C (LC.pauli H)ᵀ * (LC.pauli H)ᵀ) =
      1 - (4 ^ k : ℂ)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : Finset.univ.erase (0 : LC.PIdx 0) = ∅ := by
      ext ⟨a, z⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      exact Prod.ext (funext fun q => Fin.elim0 q) (funext fun q => Fin.elim0 q)
    simp [hempty]
  · calc (4 ^ k : ℂ)⁻¹ * ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            avg (calibU C (LC.pauli H)ᵀ * (LC.pauli H)ᵀ)
        = avg ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            calibU C (LC.pauli H)ᵀ * (LC.pauli H)ᵀ) := by
          rw [avg_smul, avg_sum]
      _ = avg ((calibScalar C : ℂ) • (avg C • C - (4 ^ k : ℂ)⁻¹ • C ^ 2)) := by
          rw [sum_calibU_mul_pauli C]
      _ = (calibScalar C : ℂ) * (calibDenom C : ℂ) := by
          rw [avg_smul, avg_sub, avg_smul, avg_smul, ← sq, ← div_eq_inv_mul,
            ofReal_calibDenom hC.isHermitian]
      _ = ((calibScalar C * calibDenom C : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
      _ = ((1 - ((4 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
          rw [calibScalar, div_mul_cancel₀ _ (calibDenom_pos hk hC).ne']
      _ = 1 - (4 ^ k : ℂ)⁻¹ := by push_cast; rfl

/-- **Operator-level Pauli average of `calibD`** (`[H7]` (3)):
`N⁻¹ ∑_L D(C, L) L = R(C)` for every `C ≻ 0` and every `k`. -/
theorem sum_calibD_mul_pauli {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    (4 ^ k : ℂ)⁻¹ • ∑ M : LC.PIdx k, calibD C (LC.pauli M) * LC.pauli M = normWeight C := by
  have hterm : ∀ M : LC.PIdx k,
      calibD C (LC.pauli M) * LC.pauli M =
        normWeight C * (LC.pauli M * normWeight C * LC.pauli M) := by
    intro M
    simp only [calibD, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Matrix.mul_smul, LC.pauli_twirl (normWeight C), ← avg_bits_eq,
    avg_normWeight hC, one_smul, Matrix.mul_one]

/-- **Calibration of `calibD`** (`eq:calibration`, `[H7]` (3)):
`N⁻¹ ∑_L av(D(C, L) L) = 1` for every `C ≻ 0` and every `k`. -/
theorem calibD_calib {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    (4 ^ k : ℂ)⁻¹ * ∑ M : LC.PIdx k, avg (calibD C (LC.pauli M) * LC.pauli M) = 1 := by
  have h := congrArg avg (sum_calibD_mul_pauli hC)
  rw [avg_smul, avg_sum, avg_normWeight hC] at h
  exact h

theorem calibU_isHermitian {C Q : CMatrix (TC.Dat k)} (hC : C.IsHermitian) (hQ : Q.IsHermitian) :
    (calibU C Q).IsHermitian := by
  show ((calibScalar C : ℂ) • (C * Q * C))ᴴ = (calibScalar C : ℂ) • (C * Q * C)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC.eq, hQ.eq,
    Matrix.mul_assoc, Complex.star_def, Complex.conj_ofReal]

theorem calibD_isHermitian {C Q : CMatrix (TC.Dat k)} (hC : C.IsHermitian) (hQ : Q.IsHermitian) :
    (calibD C Q).IsHermitian := by
  show (normWeight C * Q * normWeight C)ᴴ = normWeight C * Q * normWeight C
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (normWeight_isHermitian hC).eq, hQ.eq,
    Matrix.mul_assoc]

theorem norm_calibU_le {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) (Q : CMatrix (TC.Dat k)) :
    ‖calibU C Q‖ ≤ calibScalar C * ‖C‖ ^ 2 * ‖Q‖ := by
  rw [calibU, norm_smul, Complex.norm_real, Real.norm_of_nonneg (calibScalar_nonneg hC)]
  calc calibScalar C * ‖C * Q * C‖
      ≤ calibScalar C * (‖C * Q‖ * ‖C‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (calibScalar_nonneg hC)
    _ ≤ calibScalar C * (‖C‖ * ‖Q‖ * ‖C‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (calibScalar_nonneg hC)
    _ = calibScalar C * ‖C‖ ^ 2 * ‖Q‖ := by ring

theorem norm_calibD_le (C Q : CMatrix (TC.Dat k)) :
    ‖calibD C Q‖ ≤ ‖normWeight C‖ ^ 2 * ‖Q‖ := by
  calc ‖normWeight C * Q * normWeight C‖
      ≤ ‖normWeight C * Q‖ * ‖normWeight C‖ := norm_mul_le _ _
    _ ≤ ‖normWeight C‖ * ‖Q‖ * ‖normWeight C‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖normWeight C‖ ^ 2 * ‖Q‖ := by ring

end MatrixCalib

/-! ### Sampled weights on `LAppRecord` (`[H7]` (4)–(5)) -/

section Sampled

variable {k : ℕ} (des : Design (TC.Dat k)) {L : ℕ} (pat : Fin L → Bool) (a : ℝ)

/-- **The scalar normalizer `c_i`** of slot `i` (`eq:maps`; plan `c i`):
`c_i = κ / ((av C_i^u)² - av((C_i^u)²)/N)` with `C_i^u = Cu des pat a i r`. -/
def ci (i : Fin L) (r : SampleSeq L des) : ℝ :=
  calibScalar (Cu des pat a i r)

/-- **The trace-normalized weight `R_s = C_s^v / av C_s^v`** of slot `s` (`eq:maps`; plan `Rs`,
renamed to avoid clashing with `LAppWeightsDef.Rs`). -/
def Rv (s : Fin L) (r : SampleSeq L des) : CMatrix (TC.Dat k) :=
  normWeight (Cv des pat a s r)

/-- **The calibrated map `𝒰_i(Q) = c_i C_i^u Q C_i^u`** of slot `i` (`eq:maps`; plan `Ui`). -/
def Ui (i : Fin L) (r : SampleSeq L des) (Q : CMatrix (TC.Dat k)) : CMatrix (TC.Dat k) :=
  calibU (Cu des pat a i r) Q

/-- **The calibrated map `D_s(Q) = R_s Q R_s`** of slot `s` (`eq:maps`; plan `Ds`). -/
def Ds (s : Fin L) (r : SampleSeq L des) (Q : CMatrix (TC.Dat k)) : CMatrix (TC.Dat k) :=
  calibD (Cv des pat a s r) Q

/-- Every sampled weight `C_i` is positive definite (either `(1 + a S_i)⁻¹` with `1 + a S_i ⪰ I/2`,
or reset to `I`). -/
theorem Ci_posDef (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    (Ci des pat a ℓ t r).PosDef := by
  by_cases h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r
  · rw [Ci_of_le des pat a ℓ t r h]
    exact (posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (by simpa using h)).inv
  · rw [Ci_of_not_le des pat a ℓ t r h]
    exact Matrix.PosDef.one

theorem Cu_posDef (i : Fin L) (r : SampleSeq L des) : (Cu des pat a i r).PosDef :=
  Ci_posDef des pat a (uList (pat i)) i r

theorem Cv_posDef (s : Fin L) (r : SampleSeq L des) : (Cv des pat a s r).PosDef :=
  Ci_posDef des pat a .v s r

/-- Every sampled weight satisfies `C_i ⪯ 2 I` (from the reset threshold `I/2`). -/
theorem Ci_le_two (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    Ci des pat a ℓ t r ≤ ((2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  by_cases h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r
  · rw [Ci_of_le des pat a ℓ t r h]
    have h' := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (by simpa using h)
    simpa using h'
  · rw [Ci_of_not_le des pat a ℓ t r h]
    have h12 : (0 : CMatrix (TC.Dat k)) ≤ ((2 : ℝ) : ℂ) • 1 - 1 := by
      have e : ((2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) - 1 = 1 := by
        simp only [Complex.ofReal_ofNat, two_smul, add_sub_cancel_right]
      rw [e]
      exact Matrix.PosSemidef.one.nonneg
    exact sub_nonneg.1 h12

/-- **`norm_Ci_le`** (`[H7]` (5)): `‖C_i‖ ≤ 2` unconditionally (from the reset rule). -/
theorem norm_Ci_le (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    ‖Ci des pat a ℓ t r‖ ≤ 2 := by
  by_cases h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r
  · rw [Ci_of_le des pat a ℓ t r h]
    have h' := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (by simpa using h)
    simpa using h'
  · rw [Ci_of_not_le des pat a ℓ t r h]
    exact TC.norm_one_le.trans (by norm_num)

theorem norm_Cu_le (i : Fin L) (r : SampleSeq L des) : ‖Cu des pat a i r‖ ≤ 2 :=
  norm_Ci_le des pat a (uList (pat i)) i r

theorem ci_dependsBefore (i : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (ci des pat a i) := by
  intro r r' h
  simp only [ci, Cu_dependsBefore des pat a i r r' h]

theorem Rv_dependsBefore (s : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) s (Rv des pat a s) := by
  intro r r' h
  simp only [Rv, Cv_dependsBefore des pat a s r r' h]

theorem Ui_dependsBefore (i : Fin L) (Q : CMatrix (TC.Dat k)) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (fun r => Ui des pat a i r Q) := by
  intro r r' h
  simp only [Ui, Cu_dependsBefore des pat a i r r' h]

theorem Ds_dependsBefore (s : Fin L) (Q : CMatrix (TC.Dat k)) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) s (fun r => Ds des pat a s r Q) := by
  intro r r' h
  simp only [Ds, Cv_dependsBefore des pat a s r r' h]

/-- Each estimate has trace `1`, so `av S_i ≤ L / n`. -/
theorem avg_Si_le (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    (avg (Si des pat ℓ t r)).re ≤ (L : ℝ) / (2 : ℝ) ^ k := by
  rw [avg_bits_eq, trace_Si, show (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcard : (Finset.univ.filter fun j : Fin L =>
      (j : ℕ) < t ∧ inList pat ℓ j = true ∧ (r j).isSome = true).card ≤ L := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (s := (Finset.univ : Finset (Fin L)))
        (fun j : Fin L => (j : ℕ) < t ∧ inList pat ℓ j = true ∧ (r j).isSome = true)
  exact_mod_cast hcard

/-- **`avg_Ci_ge`** (`[H7]` (4), trace Jensen): when `0 ≤ a`, `0 ≤ λ` and `a L ≤ 2 λ n` (for
example `a = λ / T₀` with `L ≤ 2 m`), `av C_i ≥ (1 + 2λ)⁻¹`. -/
theorem avg_Ci_ge {lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (ℓ : SampleList) (t : ℕ)
    (r : SampleSeq L des) :
    (1 + 2 * lam)⁻¹ ≤ (avg (Ci des pat a ℓ t r)).re := by
  by_cases h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r
  · rw [Ci_of_le des pat a ℓ t r h]
    have hPD : (1 + (a : ℂ) • Si des pat ℓ t r).PosDef :=
      posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (by simpa using h)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have havg_le : (avg (1 + (a : ℂ) • Si des pat ℓ t r)).re ≤ 1 + 2 * lam := by
      rw [avg_add, avg_one, avg_smul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
      have hSi := avg_Si_le des pat ℓ t r
      have hmul : a * (avg (Si des pat ℓ t r)).re ≤ a * ((L : ℝ) / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hSi ha
      have hfrac : a * ((L : ℝ) / (2 : ℝ) ^ k) ≤ 2 * lam := by
        rw [← mul_div_assoc, div_le_iff₀ h2pos]
        exact hbd
      linarith
    exact inv_le_re_avg_inv hPD havg_le
  · rw [Ci_of_not_le des pat a ℓ t r h, avg_one, Complex.one_re]
    exact inv_le_one_of_one_le₀ (by linarith)

/-- `avg_Ci_ge` specialized to `TC.HighParams` (`a = λ / (b n)` and `L ≤ 2 m = 2 b N`). -/
theorem avg_Ci_ge_high {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    (1 + 2 * cs.lam)⁻¹ ≤ (avg (Ci des pat HP.a ℓ t r)).re := by
  refine avg_Ci_ge des pat HP.a HP.a_pos.le cs.lam_pos.le ?_ ℓ t r
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
    calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hL' HP.a_pos.le
  refine hmul.trans_eq ?_
  rw [TC.HighParams.a, TC.HighParams.T₀, h4]
  field_simp [HP.b_pos.ne', h2.ne']

theorem ci_nonneg (i : Fin L) (r : SampleSeq L des) : 0 ≤ ci des pat a i r :=
  calibScalar_nonneg (Cu_posDef des pat a i r).posSemidef

/-- **`c_le`** (`[H7]` (5)): for `0 ≤ λ ≤ 1/8` and `a L ≤ 2 λ n`, `c_i ≤ 3` (valid for all `k`,
including `k = 0, 1`). -/
theorem c_le {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (i : Fin L) (r : SampleSeq L des) :
    ci des pat a i r ≤ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ci, calibScalar]
  · have havg := avg_Ci_ge des pat a ha hlam0 hbd (uList (pat i)) i r
    have h1 := calibScalar_le (Cu_posDef des pat a i r) (by positivity) havg
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
      linarith
    have hsq : (1 + 2 * lam) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith
    calc ci des pat a i r
        ≤ (1 + ((2 : ℝ) ^ k)⁻¹) / ((1 + 2 * lam)⁻¹) ^ 2 := h1
      _ = (1 + ((2 : ℝ) ^ k)⁻¹) * (1 + 2 * lam) ^ 2 := by rw [inv_pow, div_inv_eq_mul]
      _ ≤ (1 + 1 / 2) * (5 / 4 : ℝ) ^ 2 := by
          gcongr
      _ ≤ 3 := by norm_num

/-- Sharper `c_i ≤ 2` for `k ≥ 2` (`(1 + 1/4)(5/4)² = 125/64 ≤ 2`). -/
theorem c_le_two {lam : ℝ} (hk : 2 ≤ k) (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (i : Fin L) (r : SampleSeq L des) :
    ci des pat a i r ≤ 2 := by
  have havg := avg_Ci_ge des pat a ha hlam0 hbd (uList (pat i)) i r
  have h1 := calibScalar_le (Cu_posDef des pat a i r) (by positivity) havg
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h2
    linarith
  have hsq : (1 + 2 * lam) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith
  calc ci des pat a i r
      ≤ (1 + ((2 : ℝ) ^ k)⁻¹) / ((1 + 2 * lam)⁻¹) ^ 2 := h1
    _ = (1 + ((2 : ℝ) ^ k)⁻¹) * (1 + 2 * lam) ^ 2 := by rw [inv_pow, div_inv_eq_mul]
    _ ≤ (1 + 1 / 4) * (5 / 4 : ℝ) ^ 2 := by
        gcongr
    _ ≤ 2 := by norm_num

/-- Boundedness of `R_s = C_s^v / av C_s^v`: `‖R_s‖ ≤ 2 (1 + 2λ)`. -/
theorem norm_Rv_le {lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (s : Fin L) (r : SampleSeq L des) :
    ‖Rv des pat a s r‖ ≤ 2 * (1 + 2 * lam) := by
  have havg := avg_Ci_ge des pat a ha hlam hbd .v s r
  have hpos : (0 : ℝ) < (1 + 2 * lam)⁻¹ := by positivity
  calc ‖Rv des pat a s r‖
      ≤ ‖Cv des pat a s r‖ / (avg (Cv des pat a s r)).re :=
        norm_normWeight_le (Cv_posDef des pat a s r)
    _ ≤ 2 / (avg (Cv des pat a s r)).re :=
        div_le_div_of_nonneg_right (norm_Ci_le des pat a .v s r)
          (re_avg_pos (Cv_posDef des pat a s r)).le
    _ ≤ 2 / (1 + 2 * lam)⁻¹ :=
        div_le_div_of_nonneg_left (by norm_num) hpos havg
    _ = 2 * (1 + 2 * lam) := by rw [div_inv_eq_mul]

/-- Boundedness of `𝒰_i` (`app:record`: "both maps are bounded"): `‖𝒰_i(Q)‖ ≤ 12 ‖Q‖`. -/
theorem norm_Ui_le {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (i : Fin L) (r : SampleSeq L des)
    (Q : CMatrix (TC.Dat k)) :
    ‖Ui des pat a i r Q‖ ≤ 12 * ‖Q‖ := by
  have h1 := norm_calibU_le (Cu_posDef des pat a i r).posSemidef Q
  have h2 : ‖Cu des pat a i r‖ ^ 2 ≤ 4 := by
    have := norm_Cu_le des pat a i r
    nlinarith [norm_nonneg (Cu des pat a i r)]
  have h3 := c_le des pat a ha hlam0 hlam hbd i r
  have h4 := ci_nonneg des pat a i r
  have h5 : ci des pat a i r * ‖Cu des pat a i r‖ ^ 2 ≤ 12 := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg Q))

/-- Boundedness of `D_s` (`app:record`): `‖D_s(Q)‖ ≤ (25/4) ‖Q‖` for `0 ≤ λ ≤ 1/8`. -/
theorem norm_Ds_le {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (s : Fin L) (r : SampleSeq L des)
    (Q : CMatrix (TC.Dat k)) :
    ‖Ds des pat a s r Q‖ ≤ (25 / 4 : ℝ) * ‖Q‖ := by
  have h1 := norm_calibD_le (Cv des pat a s r) Q
  have h2 : ‖Rv des pat a s r‖ ≤ 5 / 2 := (norm_Rv_le des pat a ha hlam0 hbd s r).trans (by linarith)
  have h3 : ‖Rv des pat a s r‖ ^ 2 ≤ 25 / 4 := by nlinarith [norm_nonneg (Rv des pat a s r)]
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg Q))

/-- **`calib_U`** (`eq:calibration`, `[H7]` (2)):
`N⁻¹ ∑_{H ≠ I} av(𝒰_i(Hᵀ) Hᵀ) = 1 - 1/N = κ`. -/
theorem calib_U (i : Fin L) (r : SampleSeq L des) :
    (4 ^ k : ℂ)⁻¹ * ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        avg (Ui des pat a i r (LC.pauli H)ᵀ * (LC.pauli H)ᵀ) =
      1 - (4 ^ k : ℂ)⁻¹ :=
  calibU_calib (Cu_posDef des pat a i r)

/-- **`calib_D`** (`eq:calibration`, `[H7]` (3)):
`N⁻¹ ∑_L av(D_s(L) L) = 1`. -/
theorem calib_D (s : Fin L) (r : SampleSeq L des) :
    (4 ^ k : ℂ)⁻¹ * ∑ M : LC.PIdx k,
        avg (Ds des pat a s r (LC.pauli M) * LC.pauli M) = 1 :=
  calibD_calib (Cv_posDef des pat a s r)

end Sampled

end

end Indefinite.LApp
