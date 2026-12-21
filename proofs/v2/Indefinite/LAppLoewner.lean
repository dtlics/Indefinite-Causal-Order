import Indefinite.LCResolvent

/-!
# Loewner-order toolkit of the appendices: trace Jensen, `±`-bounds, `eq:rowsign`, E16

Tier C module `LAppLoewner`, namespace `Indefinite.LApp`. It imports `Indefinite.LCResolvent`
(and through it `TCFunCalc`, `TCOpNorm`: functional calculus, Loewner order, L2 operator norm)
and no other Tier C module. Consumers also get the resolvent lemmas of `LCResolvent` from here
(`LC.resolventWeight`, `LC.resolvent_step`, `LC.resolvent_sum_le`, `LC.one_sub_le_inv`,
`LC.inv_le_of_scalar_le`, `LC.mul_mul_le_one_of_le_one`, ...).

**Paper.**
* Appendix E (`sampling.tex`), after `eq:maps`: "Each estimate has trace one, so
  `av C_i ≥ (1+2λ)⁻¹` by Jensen's inequality. Since `‖C_i‖ ≤ 2`, both maps are bounded"
  (`inv_avg_le_avg_inv`, `inv_le_re_avg_inv`, `norm_inv_le_of_scalar_le`). The coherent sums:
  "if `±J_i ⪯ A_i` and `∑_i A_i ≲ L I` in this sense, then for `w = ∑_i J_i z_i` ...
  `eq:rowsign`: `‖w‖⁴ ≤ ∑_i ⟨A_i⟩_w ∑_i ⟨A_i⟩_{z_i}`, `‖w‖² ≲ L ∑_i ⟨A_i⟩_{z_i}`. The first
  inequality follows by factoring through `A_i^{1/2}`" (`rowsign`, `rowsign_le`); `eq:sumchi`
  applies it "with `J_s^+` as the positive bound".
* Appendix D (`weights.tex`), `app:derivlow`: with `W_s = D_s - av_Y D_s`, `A_s = D_s + av_Y D_s`,
  "`±W_s ⪯ A_s`, `∑_s A_s ≲_λ I` and `av_Y(A_s + W_s²) ≲_λ I/N`. In particular
  `‖L_H(t)‖ = O_λ(1)`" for `L_H(t) = ∑_{s<t} H^T_{O_s} W_s` (`norm_sum_mul_le_of_pm`,
  `sq_le_smul_of_pm`). `app:symbols`, after `eq:transfer`: "The inverse factor is therefore a
  positive contraction. The two positive factors commute because their product is Hermitian,
  giving both inequalities" (`mul_le_smul_one_of_commute`). After `eq:invcompression`: "the
  squared modulus of `H^{-1/2}(HW - WA)A^{-1}`" (`posDef_of_scalar_le`, `cfc_invSqrtFn_mul_self`).
  The weights `eq:weightsB`, `eq:weightsE` are contractions `D_R`, `E_{O_t}` around resolvent
  weights (`conjTranspose_mul_mul_le_smul_one`).
* Appendix F (`unequal.tex`, "When the longer list supports sampling"): the averages of `C_t^u`
  over `u_t` commute with `C_t^u`. The plan replaces Schur–Weyl duality by the permutation span
  (FL23), which needs the inverse factor of `[L14]` to be a polynomial in `S^{T_R}` (E16:
  `inv_mem_adjoin`, `nonsing_inv_mem_subalgebra`, `commute_nonsing_inv`).

**Plan.** lower-bound appendix outline §5.1 `LAppLoewner` (`inv_avg_le_avg_inv`,
`abs_inner_le_of_pm`, `rowsign`, `inv_mem_adjoin`; its [L13] lemmas went to `LCResolvent`),
claims [H7] (4), (5), (7), (10), [H13] (6), [H15] (3)–(4), [H18] (1), [L14] (2), (7), [L17],
[L23] (2)–(3), [H28] (2), external results E16, E17, flag FL23; Tier C outline §5.6
(row `LAppLoewner`: "without the [L13] lemmas"), resolution R9 (`LAppLoewner` keeps Jensen, the
`±`-lemmas, `rowsign` and E16) and X14.

## Names (plan → Lean)

| plan | here |
|---|---|
| `avg A = A.trace / card ι` | `avg` (complex valued; real part API `re_avg_*`, `ofReal_re_avg`) |
| `inv_avg_le_avg_inv (hA : 0 < A)` | `inv_avg_le_avg_inv (hA : A.PosDef)`; consumer forms `inv_le_re_avg_inv`, `inv_le_avg_inv` |
| `abs_inner_le_of_pm` | `abs_inner_le_of_pm`; sums: `norm_sum_inner_le_of_pm`, operators: `norm_sum_mul_le_of_pm` |
| `rowsign (w := ∑ i, J i *ᵥ z i)` | `rowsign … (hw : w = ∑ i ∈ s, J i *ᵥ z i)`; second inequality `rowsign_le` |
| `inv_mem_adjoin (h : IsUnit (1 + θ • S))` | `inv_mem_adjoin` (no hypothesis); `nonsing_inv_mem_adjoin`, `nonsing_inv_mem_subalgebra`, `commute_nonsing_inv` |

## Conventions

* As in `TCOpNormA` and `LAppGaussRes`: vectors are `x : ι → ℂ`, `⟪x, y⟫ = star x ⬝ᵥ y`, the
  expectation `⟨A⟩_x = (star x ⬝ᵥ (A *ᵥ x)).re`, and squared Euclidean norms are sums
  `∑ j, ‖x j‖ ^ 2`. `‖·‖` on matrices is the L2 operator norm (`Matrix.Norms.L2Operator`).
* Loewner order `open scoped MatrixOrder`; real scalars act as `((c : ℝ) : ℂ) • _`.
* A two-sided bound `±J ⪯ A` is written `-A ≤ J ∧ J ≤ A`; it forces `A ⪰ 0` and `J` Hermitian
  (`posSemidef_of_pm`, `isHermitian_of_pm`).
* `avg` is owned by this module: modules that do not import `LAppLoewner` must not declare
  `Indefinite.LApp.avg`.

## Main statements

* the normalized trace `avg` with `avg_zero`, `avg_add`, `avg_sub`, `avg_neg`, `avg_smul`,
  `avg_sum`, `avg_mul_comm`, `avg_one`, `avg_smul_one`, `ofReal_re_avg`, `re_avg_nonneg`,
  `re_avg_mono`, `avg_nonneg`, `avg_mono`, `re_avg_pos`; **trace Jensen** (E17, [H7] (4))
  `inv_avg_le_avg_inv` (`(av A)⁻¹ ≤ av A⁻¹`) and `inv_le_re_avg_inv`, `inv_le_avg_inv`
  (`av A ≤ c ⇒ c⁻¹ ≤ av A⁻¹`, real-part and `ComplexOrder` forms);
* **`±`-lemmas** ([H15] (3), [L23] (2)–(3)): `norm_dotProduct_mulVec_sq_le` (Cauchy–Schwarz for a
  positive semidefinite form), `abs_inner_le_of_pm`, `norm_sum_inner_le_of_pm`,
  `norm_sum_mul_le_of_pm` (`‖∑ U_i J_i‖ ≤ c` for unitaries `U_i` commuting with `A_i` and
  `∑ A_i ⪯ c`), `sq_le_smul_of_pm` (`J² ⪯ c A` for `A ⪯ c`), `sq_le_norm_smul_of_pm`,
  `norm_le_of_pm`;
* **`eq:rowsign`** ([H15] (3)–(4)): `rowsign` (`‖w‖⁴ ≤ ∑_i ⟨A_i⟩_w ∑_i ⟨A_i⟩_{z_i}`) and
  `rowsign_le` (`‖w‖² ≤ L ∑_i ⟨A_i⟩_{z_i}` when `∑_i A_i ⪯ L`);
* **E16** (Cayley–Hamilton): `nonsing_inv_mem_adjoin` (`M⁻¹ ∈ ℂ[M]`), `nonsing_inv_mem_subalgebra`,
  `inv_mem_adjoin` (`(1 + cS)⁻¹ ∈ ℂ[S]`), `commute_nonsing_inv`;
* products and inverses ([L14] (7), [L17], [H7] (5), [H28], Def B.4): `mul_le_smul_one_of_commute`,
  `posDef_of_scalar_le`, `norm_inv_le_of_scalar_le`, `cfc_invSqrtFn_mul_self`,
  `conjTranspose_mul_mul_le_smul_one`.

Mathlib tools used next to these (not restated): `Matrix.inv_sub_inv` (the resolvent identity of
[H28] (2)), `Commute.mul_nonneg` and `commute_iff_mul_nonneg` (commuting positive factors),
`IsSelfAdjoint.commute_iff` (Hermitian factors with Hermitian product commute; [L14] (7)),
`Matrix.add_mul_mul_inv_eq_sub` (Woodbury), `Matrix.PosSemidef.re_dotProduct_nonneg`.

## Consumers

* `LAppInvCompression` ([L17]): `posDef_of_scalar_le` (`H ⪰ 1/2`), `cfc_invSqrtFn_mul_self`
  (`H^{-1/2} H^{-1/2} = H⁻¹`), with `LC.inv_le_of_scalar_le` (`H⁻¹ ⪯ 2`) and
  `TC.conjTranspose_mul_mul_le`.
* `LAppTransfer` ([L14] (2), (7)): `commute_nonsing_inv` (`[Ω_G, K] = 0` from `[Ω_G, S] = 0`),
  `mul_le_smul_one_of_commute` with `Commute.mul_nonneg`, `IsSelfAdjoint.commute_iff`
  (`0 ⪯ K^{T_Y} ⪯ (1+θ)I`).
* `LAppPermSpan` and `LAppCalibration` ([H7] (7), FL23): `inv_mem_adjoin`,
  `nonsing_inv_mem_subalgebra`; [H7] (4): `avg`, `inv_le_avg_inv`, `inv_le_re_avg_inv`; [H7] (5):
  `norm_inv_le_of_scalar_le` (`‖C_i‖ ≤ 2`); [H7] (10), [H13] (6): `sq_le_smul_of_pm`
  (`J² ⪯ ‖J^+‖ J^+`).
* `LAppWeightsDef` (Def B.4: `Bt_le_one`, `sum_Bt_le`, `sum_Est_le`):
  `conjTranspose_mul_mul_le_smul_one` with `LC.resolvent_sum_le`, `LC.mul_mul_le_one_of_le_one`.
* `LAppNormLow` ([L23] (2)–(3), `LH_norm_le`): `norm_sum_mul_le_of_pm` with `U_s = H^T_{O_s}`,
  `J_s = W_s`; `sq_le_smul_of_pm` (`W_s² ⪯ c A_s`, for `av_Y W_s²`).
* `LAppCoherent`, `LAppSumChi` ([H15] (3)–(4), [H18] (1)): `rowsign`, `rowsign_le`,
  `norm_sum_inner_le_of_pm`.
* `LAppSampleChange` ([H28]) and `LAppGoodSamples` ([H9] (4)–(5)): `norm_inv_le_of_scalar_le`
  (`‖R‖ ≤ 4/3` from `I + aS ⪰ (3/4)I`), `re_avg_mono`, and Mathlib's `Matrix.inv_sub_inv`.

## Route

1. `inv_avg_le_avg_inv`: for empty `ι` both sides are `0` (`Fintype.card ι = 0`). Otherwise let
   `λ = hA.isHermitian.eigenvalues` (`λ_i > 0`: `Matrix.PosDef.eigenvalues_pos`); then
   `A.trace = ∑ λ_i` (`Matrix.IsHermitian.trace_eq_sum_eigenvalues`) and `A⁻¹.trace = ∑ λ_i⁻¹`
   (`TC.inv_eq_cfc`, `TC.trace_cfc`); the scalar AM–HM inequality
   `n² ≤ (∑ λ_i)(∑ λ_i⁻¹)` (`Real.sum_mul_le_sqrt_mul_sqrt` with `√λ_i · √λ_i⁻¹ = 1`); both sides
   are real (`Complex.le_def`, `Complex.ofReal_inv`).
2. `norm_dotProduct_mulVec_sq_le`: `B = √B √B` (`TC.cfc_sqrt_mul_self`, `√B` Hermitian), so
   `⟪x, B y⟫ = ⟪√B x, √B y⟫`; Cauchy–Schwarz in `EuclideanSpace ℂ ι` (`norm_inner_le_norm`).
   Alternatively `Matrix.toInnerProductSpace B hB` (`Mathlib/Analysis/Matrix/PosDef.lean`).
3. `abs_inner_le_of_pm`: `A + J ⪰ 0`, `A - J ⪰ 0` and `2⟪x, J y⟫ = ⟪x, (A+J) y⟫ - ⟪x, (A-J) y⟫`;
   step 2 for both forms, then `√(a₊b₊) + √(a₋b₋) ≤ √(a₊ + a₋) √(b₊ + b₋)`
   (`Real.sum_sqrt_mul_sqrt_le` over two terms) with `a₊ + a₋ = 2⟨A⟩_x`, `b₊ + b₋ = 2⟨A⟩_y`.
4. `norm_sum_inner_le_of_pm`: `norm_sum_le`, step 3 termwise, `Real.sum_sqrt_mul_sqrt_le` (the
   terms are `≥ 0`: `posSemidef_of_pm`, `Matrix.PosSemidef.re_dotProduct_nonneg`).
5. `rowsign`: `∑ j, ‖w j‖² = Re ⟪w, w⟫ = Re ∑_i ⟪w, J_i z_i⟫ ≤ ‖∑_i ⟪w, J_i z_i⟫‖` (`hw`,
   `dotProduct_sum`, `Complex.re_le_norm`); step 4 with `x i = w`, `y i = z i`; square both
   (nonnegative) sides (`Real.sq_sqrt`, `Real.sqrt_mul_self`).
6. `rowsign_le`: `∑_i ⟨A_i⟩_w = ⟨∑_i A_i⟩_w ≤ L ∑ j, ‖w j‖²` (`Matrix.sum_mulVec`,
   `dotProduct_sum`, `TC.re_dotProduct_mulVec_le_of_le`); `b = ∑_i ⟨A_i⟩_{z_i} ≥ 0`; step 5 gives
   `‖w‖⁴ ≤ L ‖w‖² b`; divide by `‖w‖²` when it is positive (`0 ≤ L b` otherwise).
7. `norm_sum_mul_le_of_pm`: `⟪y, (∑ U_i J_i) x⟫ = ∑_i ⟪U_iᴴ y, J_i x⟫`; step 4 with
   `x i = U_iᴴ y`, `y i = x`; `⟨A_i⟩_{U_iᴴ y} = ⟨U_i A_i U_iᴴ⟩_y = ⟨A_i⟩_y` (commutation and
   `U_i U_iᴴ = 1`); `∑_i ⟨A_i⟩_y ≤ c ‖y‖²` (`TC.re_dotProduct_mulVec_le_of_le`); take `y = L x`
   and conclude with `TC.norm_le_of_sum_norm_sq_le`.
8. `sq_le_smul_of_pm`: `J` is Hermitian, so `⟨J²⟩_x = ‖J x‖²`; step 3 with `(J x, x)` and
   `⟨A⟩_{Jx} ≤ c ‖J x‖²` gives `‖J x‖² ≤ √c ‖J x‖ √⟨A⟩_x`, hence `‖J x‖² ≤ c ⟨A⟩_x`; conclude
   with `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg` for the Hermitian `c A - J²` (its
   quadratic form is real, so `Complex.le_def` reduces to real parts).
9. `nonsing_inv_mem_adjoin`: if `¬IsUnit M.det` then `M⁻¹ = 0`
   (`Matrix.nonsing_inv_apply_not_isUnit`). Otherwise, with `p = M.charpoly`, Cayley–Hamilton
   `aeval M p = 0` (`Matrix.aeval_self_charpoly`), `X * divX p + C (p.coeff 0) = p`
   (`Polynomial.X_mul_divX_add`) and `p.coeff 0 = (-1)^n det M ≠ 0`
   (`Matrix.det_eq_sign_charpoly_coeff`) give `M * aeval M (divX p) = -(p.coeff 0) • 1`, so
   `M⁻¹ = -(p.coeff 0)⁻¹ • aeval M (divX p)` (`Matrix.inv_eq_right_inv`), which lies in
   `Algebra.adjoin ℂ {M}` (`Algebra.adjoin_singleton_eq_range_aeval`).

## Deviations from the plan's pseudocode

* `inv_avg_le_avg_inv` assumes `A.PosDef`: under `0 < A` (nonzero positive semidefinite) the
  statement is false for singular `A`, since Mathlib's `A⁻¹` is `0` there. The inequality is in
  `ComplexOrder` (both sides are real); `inv_le_re_avg_inv` is the real-part form used by [H7].
* `rowsign` takes `w` with the hypothesis `hw : w = ∑ i ∈ s, J i *ᵥ z i` (an `optParam` would
  quantify over all `w`), sums over any `Finset` (the unsampled ordinary positions of
  `eq:sumchi`), and writes `‖w‖⁴` as `(∑ j, ‖w j‖ ^ 2) ^ 2`.
* `inv_mem_adjoin` has no `IsUnit` hypothesis (a singular matrix has inverse `0`) and a complex
  coefficient `c`.
* `rowsign_le` assumes `0 ≤ L`, `sq_le_smul_of_pm` assumes `0 ≤ c`, `mul_le_smul_one_of_commute`
  assumes `0 ≤ a`: these hold in every use and avoid degenerate cases (empty index types).
* New names (not in the plan's list): everything except `avg`, `inv_avg_le_avg_inv`,
  `abs_inner_le_of_pm`, `rowsign`, `inv_mem_adjoin`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Indefinite.LApp

noncomputable section

/-! ### The normalized trace and the trace Jensen inequality (E17, [H7] (4)) -/

section Avg

variable {ι : Type*} [Fintype ι]

/-- **The normalized trace** `av A = Tr A / dim` (plan notation `avg A = A.trace / card ι`; it is
`0` for an empty index type). Complex valued and linear; real for Hermitian `A`
(`ofReal_re_avg`). -/
def avg (A : Matrix ι ι ℂ) : ℂ :=
  A.trace / Fintype.card ι

theorem avg_zero : avg (0 : Matrix ι ι ℂ) = 0 := by
  simp [avg]

theorem avg_add (A B : Matrix ι ι ℂ) : avg (A + B) = avg A + avg B := by
  simp only [avg, Matrix.trace_add, add_div]

theorem avg_sub (A B : Matrix ι ι ℂ) : avg (A - B) = avg A - avg B := by
  simp only [avg, Matrix.trace_sub, sub_div]

theorem avg_neg (A : Matrix ι ι ℂ) : avg (-A) = -avg A := by
  simp only [avg, Matrix.trace_neg, neg_div]

theorem avg_smul (c : ℂ) (A : Matrix ι ι ℂ) : avg (c • A) = c * avg A := by
  simp only [avg, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem avg_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    avg (∑ i ∈ s, A i) = ∑ i ∈ s, avg (A i) := by
  simp only [avg, Matrix.trace_sum, Finset.sum_div]

theorem avg_mul_comm (A B : Matrix ι ι ℂ) : avg (A * B) = avg (B * A) := by
  rw [avg, avg, Matrix.trace_mul_comm]

theorem avg_one [DecidableEq ι] [Nonempty ι] : avg (1 : Matrix ι ι ℂ) = 1 := by
  rw [avg, Matrix.trace_one]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem avg_smul_one [DecidableEq ι] [Nonempty ι] (c : ℂ) :
    avg (c • (1 : Matrix ι ι ℂ)) = c := by
  rw [avg_smul, avg_one, mul_one]

/-- The normalized trace of a Hermitian matrix is real. -/
theorem ofReal_re_avg {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ((avg A).re : ℂ) = avg A := by
  have h : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose, hA.eq]
  rw [← Complex.conj_eq_iff_re, avg, map_div₀, map_natCast, starRingEnd_apply, h]

theorem re_avg_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ (avg A).re := by
  rw [avg, Complex.div_natCast_re]
  exact div_nonneg (Complex.le_def.1 hA.trace_nonneg).1 (Nat.cast_nonneg _)

/-- The normalized trace is monotone in the Loewner order (real parts). -/
theorem re_avg_mono {A B : Matrix ι ι ℂ} (h : A ≤ B) : (avg A).re ≤ (avg B).re := by
  have h0 := re_avg_nonneg (Matrix.le_iff.1 h)
  rw [avg_sub, Complex.sub_re] at h0
  linarith

theorem avg_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ avg A := by
  rw [← ofReal_re_avg hA.isHermitian]
  exact Complex.zero_le_real.2 (re_avg_nonneg hA)

/-- The normalized trace is monotone in the Loewner order (`ComplexOrder` form). -/
theorem avg_mono {A B : Matrix ι ι ℂ} (h : A ≤ B) : avg A ≤ avg B := by
  rw [← sub_nonneg, ← avg_sub]
  exact avg_nonneg (Matrix.le_iff.1 h)

theorem re_avg_pos [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < (avg A).re := by
  rw [avg, Complex.div_natCast_re]
  exact div_pos (Complex.lt_def.1 hA.trace_pos).1 (Nat.cast_pos.2 Fintype.card_pos)

/-- **Trace Jensen** (E17, [H7] (4); plan: `inv_avg_le_avg_inv`): `(av A)⁻¹ ≤ av A⁻¹` for
positive definite `A` (convexity of `x ↦ 1/x` on the eigenvalues). Both sides are real, so the
inequality in `ComplexOrder` is the real AM–HM inequality. For an empty index type both sides
are `0`. -/
theorem inv_avg_le_avg_inv [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (avg A)⁻¹ ≤ avg A⁻¹ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simp [avg, h0]
  · haveI : Nonempty ι := Fintype.card_pos_iff.1 h0
    have hH := hA.isHermitian
    have hev : ∀ i, 0 < hH.eigenvalues i := fun i => hA.eigenvalues_pos i
    have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 h0
    have htr : A.trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) := by
      have h := TC.trace_cfc hH (fun x : ℝ => x)
      rwa [TC.cfc_id_eq hH] at h
    have htr' : A⁻¹.trace = ∑ i, (((hH.eigenvalues i)⁻¹ : ℝ) : ℂ) := by
      rw [TC.inv_eq_cfc hH hA.isUnit, TC.trace_cfc hH]
    have h1 : avg A = (((∑ i, hH.eigenvalues i) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
      rw [avg, htr, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    have h2 : avg A⁻¹ = (((∑ i, (hH.eigenvalues i)⁻¹) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
      rw [avg, htr', Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [h1, h2, ← Complex.ofReal_inv, Complex.real_le_real]
    have hS : 0 < ∑ i, hH.eigenvalues i := Finset.sum_pos (fun i _ => hev i) Finset.univ_nonempty
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (hH.eigenvalues i)) (fun i => Real.sqrt ((hH.eigenvalues i)⁻¹))
    have e1 : ∀ i, Real.sqrt (hH.eigenvalues i) * Real.sqrt ((hH.eigenvalues i)⁻¹) = 1 :=
      fun i => by rw [← Real.sqrt_mul (hev i).le, mul_inv_cancel₀ (hev i).ne', Real.sqrt_one]
    have e2 : ∀ i, Real.sqrt (hH.eigenvalues i) ^ 2 = hH.eigenvalues i :=
      fun i => Real.sq_sqrt (hev i).le
    have e3 : ∀ i, Real.sqrt ((hH.eigenvalues i)⁻¹) ^ 2 = (hH.eigenvalues i)⁻¹ :=
      fun i => Real.sq_sqrt (inv_nonneg.2 (hev i).le)
    simp only [e1, e2, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hCS
    rw [inv_div, div_le_div_iff₀ hS hn]
    nlinarith [hCS]

/-- **Jensen, consumer form** ([H7] (4): `av(I + aS_i) ≤ 1 + 2λ` gives
`av C_i ≥ (1 + 2λ)⁻¹` for `C_i = (I + aS_i)⁻¹`): `av A ≤ c` gives `c⁻¹ ≤ av A⁻¹`. -/
theorem inv_le_re_avg_inv [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {c : ℝ} (hc : (avg A).re ≤ c) : c⁻¹ ≤ (avg A⁻¹).re := by
  have h0 := re_avg_pos hA
  have hJ := (Complex.le_def.1 (inv_avg_le_avg_inv hA)).1
  rw [← ofReal_re_avg hA.isHermitian, ← Complex.ofReal_inv, Complex.ofReal_re] at hJ
  exact (inv_anti₀ h0 hc).trans hJ

/-- **Jensen, consumer form in `ComplexOrder`**: `av A ≤ c` gives `c⁻¹ ≤ av A⁻¹`. -/
theorem inv_le_avg_inv [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {c : ℝ} (hc : (avg A).re ≤ c) : ((c⁻¹ : ℝ) : ℂ) ≤ avg A⁻¹ := by
  rw [← ofReal_re_avg hA.inv.isHermitian]
  exact Complex.real_le_real.2 (inv_le_re_avg_inv hA hc)

end Avg

/-! ### The `±`-lemmas ([H15] (3), [L23] (2)–(3), [H7] (10), [H13] (6)) -/

section PM

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A two-sided bound `±J ⪯ A` forces `A ⪰ 0` (`2A = (A + J) + (A - J)`). -/
theorem posSemidef_of_pm {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) : A.PosSemidef := by
  have h := ((Matrix.le_iff.1 hJ.1).add (Matrix.le_iff.1 hJ.2)).smul
    (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  have e : J - -A + (A - J) = (2 : ℂ) • A := by
    rw [two_smul]
    abel
  rwa [e, smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] at h

omit [Fintype ι] in
/-- A two-sided bound `±J ⪯ A` forces `J` to be Hermitian. -/
theorem isHermitian_of_pm {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) : J.IsHermitian := by
  have h := (posSemidef_of_pm hJ).isHermitian.sub (Matrix.le_iff.1 hJ.2).isHermitian
  rwa [sub_sub_cancel] at h

/-! #### Private helpers (vectors, quadratic forms, scalar inequalities) -/

/-- `Re ⟪w, w⟫ = ∑ |wᵢ|²`. -/
private theorem re_star_dotProduct_self (w : ι → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Cauchy–Schwarz for complex vectors: `|⟪u, v⟫|² ≤ ‖u‖² ‖v‖²`. -/
private theorem norm_star_dotProduct_sq_le (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    simp only [dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
  calc ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The quadratic form of a positive semidefinite matrix has nonnegative real part. -/
private theorem re_quad_nonneg {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (B *ᵥ x)).re :=
  (Complex.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg x)).1

/-- The quadratic form of a Hermitian matrix is real, so it is `≥ 0` once its real part is. -/
private theorem nonneg_of_re_nonneg {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : ι → ℂ)
    (h : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := by
  refine Complex.nonneg_iff.2 ⟨h, ?_⟩
  have h' := hM.im_star_dotProduct_mulVec_self x
  rw [RCLike.im_to_complex] at h'
  exact h'.symm

/-- Quadratic forms are additive: `⟨∑ᵢ Aᵢ⟩_w = ∑ᵢ ⟨Aᵢ⟩_w`. -/
private theorem re_quad_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (w : ι → ℂ) :
    (star w ⬝ᵥ ((∑ i ∈ s, A i) *ᵥ w)).re = ∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

omit [Fintype ι] in
/-- `±J ⪯ A` splits as `J = P - M`, `A = P + M` with `P = (A + J)/2 ⪰ 0`, `M = (A - J)/2 ⪰ 0`. -/
private theorem pm_decomp {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) :
    ∃ P M : Matrix ι ι ℂ, P.PosSemidef ∧ M.PosSemidef ∧ J = P - M ∧ A = P + M := by
  have h2 : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (by norm_num)
  refine ⟨((2⁻¹ : ℝ) : ℂ) • (J - -A), ((2⁻¹ : ℝ) : ℂ) • (A - J),
    (Matrix.le_iff.1 hJ.1).smul h2, (Matrix.le_iff.1 hJ.2).smul h2, ?_, ?_⟩
  · have e : J - -A - (A - J) = (2 : ℂ) • J := by
      rw [two_smul]
      abel
    rw [← smul_sub, e, smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  · have e : J - -A + (A - J) = (2 : ℂ) • A := by
      rw [two_smul]
      abel
    rw [← smul_add, e, smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- Two-term Cauchy–Schwarz: `√a √c + √b √d ≤ √(a + b) √(c + d)`. -/
private theorem sqrt_mul_sqrt_add_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d ≤
      Real.sqrt (a + b) * Real.sqrt (c + d) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ^ 2 = a :=
    ⟨Real.sqrt a, Real.sqrt_nonneg a, Real.sq_sqrt ha⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = b :=
    ⟨Real.sqrt b, Real.sqrt_nonneg b, Real.sq_sqrt hb⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = c :=
    ⟨Real.sqrt c, Real.sqrt_nonneg c, Real.sq_sqrt hc⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = d :=
    ⟨Real.sqrt d, Real.sqrt_nonneg d, Real.sq_sqrt hd⟩
  rw [Real.sqrt_sq hp, Real.sqrt_sq hq, Real.sqrt_sq hr, Real.sqrt_sq ht,
    ← Real.sqrt_mul (add_nonneg (sq_nonneg p) (sq_nonneg q))]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (p * t - q * r)]

/-- `N ≤ √X √Y` gives `N² ≤ X Y`. -/
private theorem sq_le_mul_of_le_sqrt_mul_sqrt {N X Y : ℝ} (hN : 0 ≤ N) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (h : N ≤ Real.sqrt X * Real.sqrt Y) : N ^ 2 ≤ X * Y :=
  calc N ^ 2 ≤ (Real.sqrt X * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ hN h 2
    _ = X * Y := by rw [mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]

/-- `N² ≤ X Y` and `X ≤ L N` give `N ≤ L Y` (divide by `N` when it is positive). -/
private theorem le_of_sq_le_mul {N X Y L : ℝ} (hN : 0 ≤ N) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (h : N ^ 2 ≤ X * Y) (hXN : X ≤ L * N) : N ≤ L * Y := by
  rcases hN.lt_or_eq with hN' | hN'
  · have h1 : X * Y ≤ L * N * Y := mul_le_mul_of_nonneg_right hXN hY
    have h3 : N * N ≤ N * (L * Y) := by nlinarith
    exact le_of_mul_le_mul_left h3 hN'
  · rw [← hN']
    exact mul_nonneg hL hY

/-- `N ≤ √X √Y` and `X ≤ L N` give `N ≤ L Y`. -/
private theorem le_mul_of_le_sqrt_mul_sqrt {N X Y L : ℝ} (hN : 0 ≤ N) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (h : N ≤ Real.sqrt X * Real.sqrt Y) (hXN : X ≤ L * N) :
    N ≤ L * Y :=
  le_of_sq_le_mul hN hY hL (sq_le_mul_of_le_sqrt_mul_sqrt hN hX hY h) hXN

/-- **Cauchy–Schwarz for a positive semidefinite form**:
`|⟪x, B y⟫|² ≤ ⟨B⟩_x ⟨B⟩_y`. -/
theorem norm_dotProduct_mulVec_sq_le {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (x y : ι → ℂ) :
    ‖star x ⬝ᵥ (B *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (B *ᵥ x)).re * (star y ⬝ᵥ (B *ᵥ y)).re := by
  classical
  obtain ⟨R, hRR, hRh⟩ : ∃ R : Matrix ι ι ℂ, R * R = B ∧ Rᴴ = R :=
    ⟨cfc Real.sqrt B, TC.cfc_sqrt_mul_self hB, TC.cfc_conjTranspose _ _⟩
  have key : ∀ u v : ι → ℂ, star u ⬝ᵥ (B *ᵥ v) = star (R *ᵥ u) ⬝ᵥ (R *ᵥ v) := by
    intro u v
    rw [← hRR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hRh]
  have hq : ∀ u : ι → ℂ, (star u ⬝ᵥ (B *ᵥ u)).re = ∑ i, ‖(R *ᵥ u) i‖ ^ 2 := by
    intro u
    rw [TC.sum_norm_sq_mulVec_eq, hRh, hRR]
  rw [key x y, hq x, hq y]
  exact norm_star_dotProduct_sq_le _ _

/-- `|⟪x, B y⟫| ≤ ⟨B⟩_x^{1/2} ⟨B⟩_y^{1/2}` for `B ⪰ 0`. -/
private theorem norm_dotProduct_mulVec_le {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    (x y : ι → ℂ) :
    ‖star x ⬝ᵥ (B *ᵥ y)‖ ≤
      Real.sqrt ((star x ⬝ᵥ (B *ᵥ x)).re) * Real.sqrt ((star y ⬝ᵥ (B *ᵥ y)).re) := by
  rw [← Real.sqrt_mul (re_quad_nonneg hB x)]
  exact Real.le_sqrt_of_sq_le (norm_dotProduct_mulVec_sq_le hB x y)

/-- **The `±`-lemma** ([H15] (3); plan: `abs_inner_le_of_pm`): if `±J ⪯ A` then
`|⟪x, J y⟫| ≤ ⟨A⟩_x^{1/2} ⟨A⟩_y^{1/2}` (Cauchy–Schwarz for the positive forms `A ± J`; the
paper factors through `A^{1/2}`). -/
theorem abs_inner_le_of_pm {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) (x y : ι → ℂ) :
    ‖star x ⬝ᵥ (J *ᵥ y)‖ ≤
      Real.sqrt ((star x ⬝ᵥ (A *ᵥ x)).re) * Real.sqrt ((star y ⬝ᵥ (A *ᵥ y)).re) := by
  obtain ⟨P, M, hP, hM, hJPM, hAPM⟩ := pm_decomp hJ
  rw [hJPM, hAPM]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    Complex.add_re]
  calc ‖star x ⬝ᵥ (P *ᵥ y) - star x ⬝ᵥ (M *ᵥ y)‖
      ≤ ‖star x ⬝ᵥ (P *ᵥ y)‖ + ‖star x ⬝ᵥ (M *ᵥ y)‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((star x ⬝ᵥ (P *ᵥ x)).re) * Real.sqrt ((star y ⬝ᵥ (P *ᵥ y)).re) +
        Real.sqrt ((star x ⬝ᵥ (M *ᵥ x)).re) * Real.sqrt ((star y ⬝ᵥ (M *ᵥ y)).re) :=
        add_le_add (norm_dotProduct_mulVec_le hP x y) (norm_dotProduct_mulVec_le hM x y)
    _ ≤ _ := sqrt_mul_sqrt_add_le (re_quad_nonneg hP x) (re_quad_nonneg hM x)
        (re_quad_nonneg hP y) (re_quad_nonneg hM y)

/-- **Summed `±`-lemma** ([H15] (3), [L23] (3)): if `±J_i ⪯ A_i` for `i ∈ s`, then
`|∑_i ⟪x_i, J_i y_i⟫| ≤ (∑_i ⟨A_i⟩_{x_i})^{1/2} (∑_i ⟨A_i⟩_{y_i})^{1/2}`
(`abs_inner_le_of_pm` termwise and Cauchy–Schwarz over `i`). -/
theorem norm_sum_inner_le_of_pm {κ : Type*} (s : Finset κ) {A J : κ → Matrix ι ι ℂ}
    (hJ : ∀ i ∈ s, -A i ≤ J i ∧ J i ≤ A i) (x y : κ → ι → ℂ) :
    ‖∑ i ∈ s, star (x i) ⬝ᵥ (J i *ᵥ y i)‖ ≤
      Real.sqrt (∑ i ∈ s, (star (x i) ⬝ᵥ (A i *ᵥ x i)).re) *
        Real.sqrt (∑ i ∈ s, (star (y i) ⬝ᵥ (A i *ᵥ y i)).re) := by
  have ha : ∀ i ∈ s, 0 ≤ (star (x i) ⬝ᵥ (A i *ᵥ x i)).re := fun i hi =>
    re_quad_nonneg (posSemidef_of_pm (hJ i hi)) (x i)
  have hb : ∀ i ∈ s, 0 ≤ (star (y i) ⬝ᵥ (A i *ᵥ y i)).re := fun i hi =>
    re_quad_nonneg (posSemidef_of_pm (hJ i hi)) (y i)
  calc ‖∑ i ∈ s, star (x i) ⬝ᵥ (J i *ᵥ y i)‖
      ≤ ∑ i ∈ s, ‖star (x i) ⬝ᵥ (J i *ᵥ y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, Real.sqrt ((star (x i) ⬝ᵥ (A i *ᵥ x i)).re) *
          Real.sqrt ((star (y i) ⬝ᵥ (A i *ᵥ y i)).re) :=
        Finset.sum_le_sum fun i hi => abs_inner_le_of_pm (hJ i hi) (x i) (y i)
    _ ≤ Real.sqrt (∑ i ∈ s, Real.sqrt ((star (x i) ⬝ᵥ (A i *ᵥ x i)).re) ^ 2) *
          Real.sqrt (∑ i ∈ s, Real.sqrt ((star (y i) ⬝ᵥ (A i *ᵥ y i)).re) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ = Real.sqrt (∑ i ∈ s, (star (x i) ⬝ᵥ (A i *ᵥ x i)).re) *
          Real.sqrt (∑ i ∈ s, (star (y i) ⬝ᵥ (A i *ᵥ y i)).re) := by
        rw [Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi),
          Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)]

/-- **`‖L_H(t)‖ = O_λ(1)`** ([L23] (3), `weights.tex` `app:derivlow`): if `±J_i ⪯ A_i`, each
`U_i` is unitary and commutes with `A_i`, and `∑_i A_i ⪯ c` with `c ≥ 0`, then
`‖∑_i U_i J_i‖ ≤ c`. (In the paper `U_s = H^T_{O_s}`, `J_s = W_s`.) -/
theorem norm_sum_mul_le_of_pm [DecidableEq ι] {κ : Type*} (s : Finset κ)
    {A J U : κ → Matrix ι ι ℂ} (hJ : ∀ i ∈ s, -A i ≤ J i ∧ J i ≤ A i)
    (hU : ∀ i ∈ s, U i ∈ unitary (Matrix ι ι ℂ)) (hUA : ∀ i ∈ s, Commute (U i) (A i))
    {c : ℝ} (hc : 0 ≤ c) (hA : ∑ i ∈ s, A i ≤ (c : ℂ) • (1 : Matrix ι ι ℂ)) :
    ‖∑ i ∈ s, U i * J i‖ ≤ c := by
  refine TC.norm_le_of_sum_norm_sq_le hc fun v => ?_
  have hv0 : ∀ u : ι → ℂ, 0 ≤ ∑ i ∈ s, (star u ⬝ᵥ (A i *ᵥ u)).re := fun u =>
    Finset.sum_nonneg fun i hi => re_quad_nonneg (posSemidef_of_pm (hJ i hi)) u
  have hle : ∀ u : ι → ℂ, ∑ i ∈ s, (star u ⬝ᵥ (A i *ᵥ u)).re ≤ c * ∑ j, ‖u j‖ ^ 2 := by
    intro u
    have h := TC.re_dotProduct_mulVec_le_of_le hA u
    rwa [re_quad_sum] at h
  -- the quadratic forms of `A i` are invariant under `U i`
  have hinv : ∀ u : ι → ℂ, ∀ i ∈ s,
      (star ((U i)ᴴ *ᵥ u) ⬝ᵥ (A i *ᵥ ((U i)ᴴ *ᵥ u))).re = (star u ⬝ᵥ (A i *ᵥ u)).re := by
    intro u i hi
    have hUU : U i * (U i)ᴴ = 1 := Unitary.mul_star_self_of_mem (hU i hi)
    have hc' : U i * A i * (U i)ᴴ = A i := by
      rw [(hUA i hi).eq, Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc']
  -- `⟪u, K v⟫ = ∑_i ⟪U_iᴴ u, J_i v⟫`
  have hsplit : ∀ u : ι → ℂ, star u ⬝ᵥ ((∑ i ∈ s, U i * J i) *ᵥ v) =
      ∑ i ∈ s, star ((U i)ᴴ *ᵥ u) ⬝ᵥ (J i *ᵥ v) := by
    intro u
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose]
  generalize hw : (∑ i ∈ s, U i * J i) *ᵥ v = w
  have e := hsplit w
  rw [hw] at e
  have hN : ∑ j, ‖w j‖ ^ 2 ≤ Real.sqrt (∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re) *
      Real.sqrt (∑ i ∈ s, (star v ⬝ᵥ (A i *ᵥ v)).re) := by
    calc ∑ j, ‖w j‖ ^ 2 = (star w ⬝ᵥ w).re := (re_star_dotProduct_self w).symm
      _ = (∑ i ∈ s, star ((U i)ᴴ *ᵥ w) ⬝ᵥ (J i *ᵥ v)).re := by rw [e]
      _ ≤ ‖∑ i ∈ s, star ((U i)ᴴ *ᵥ w) ⬝ᵥ (J i *ᵥ v)‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (∑ i ∈ s, (star ((U i)ᴴ *ᵥ w) ⬝ᵥ (A i *ᵥ ((U i)ᴴ *ᵥ w))).re) *
          Real.sqrt (∑ i ∈ s, (star v ⬝ᵥ (A i *ᵥ v)).re) :=
          norm_sum_inner_le_of_pm s hJ (fun i => (U i)ᴴ *ᵥ w) (fun _ => v)
      _ = Real.sqrt (∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re) *
          Real.sqrt (∑ i ∈ s, (star v ⬝ᵥ (A i *ᵥ v)).re) := by
          rw [Finset.sum_congr rfl (hinv w)]
  have h1 := le_mul_of_le_sqrt_mul_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg ‖w j‖)
    (hv0 w) (hv0 v) hc hN (hle w)
  calc ∑ j, ‖w j‖ ^ 2 ≤ c * ∑ i ∈ s, (star v ⬝ᵥ (A i *ᵥ v)).re := h1
    _ ≤ c * (c * ∑ j, ‖v j‖ ^ 2) := mul_le_mul_of_nonneg_left (hle v) hc
    _ = c ^ 2 * ∑ j, ‖v j‖ ^ 2 := by ring

/-- **Square of a `±`-bounded operator** ([H7] (10), [H13] (6), [L23] (2)): if `±J ⪯ A` and
`A ⪯ c` with `c ≥ 0`, then `J² ⪯ c A` (for instance `J_t(R)² ⪯ ‖J_t^+‖ J_t^+` and
`W_s² ⪯ ‖A_s‖ A_s`). -/
theorem sq_le_smul_of_pm [DecidableEq ι] {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) {c : ℝ}
    (hc : 0 ≤ c) (hA : A ≤ (c : ℂ) • (1 : Matrix ι ι ℂ)) : J ^ 2 ≤ (c : ℂ) • A := by
  have hJh := isHermitian_of_pm hJ
  have hA0 := posSemidef_of_pm hJ
  have hJ2 : J ^ 2 = Jᴴ * J := by rw [sq, hJh.eq]
  have hJ2h : (J ^ 2).IsHermitian := by
    rw [hJ2]
    exact Matrix.isHermitian_conjTranspose_mul_self J
  have hH : ((c : ℂ) • A - J ^ 2).IsHermitian :=
    (hA0.smul (Complex.zero_le_real.2 hc)).isHermitian.sub hJ2h
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => nonneg_of_re_nonneg hH x ?_
  have hN : ∑ i, ‖(J *ᵥ x) i‖ ^ 2 ≤
      Real.sqrt ((star (J *ᵥ x) ⬝ᵥ (A *ᵥ (J *ᵥ x))).re) *
        Real.sqrt ((star x ⬝ᵥ (A *ᵥ x)).re) :=
    calc ∑ i, ‖(J *ᵥ x) i‖ ^ 2 = (star (J *ᵥ x) ⬝ᵥ (J *ᵥ x)).re :=
          (re_star_dotProduct_self _).symm
      _ ≤ ‖star (J *ᵥ x) ⬝ᵥ (J *ᵥ x)‖ := Complex.re_le_norm _
      _ ≤ _ := abs_inner_le_of_pm hJ (J *ᵥ x) x
  have key := le_mul_of_le_sqrt_mul_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖(J *ᵥ x) i‖)
    (re_quad_nonneg hA0 _) (re_quad_nonneg hA0 x) hc hN
    (TC.re_dotProduct_mulVec_le_of_le hA (J *ᵥ x))
  have e : (star x ⬝ᵥ (((c : ℂ) • A - J ^ 2) *ᵥ x)).re =
      c * (star x ⬝ᵥ (A *ᵥ x)).re - ∑ i, ‖(J *ᵥ x) i‖ ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul, TC.sum_norm_sq_mulVec_eq, hJ2]
  rw [e]
  linarith

/-- `J² ⪯ ‖A‖ A` whenever `±J ⪯ A`. -/
theorem sq_le_norm_smul_of_pm [DecidableEq ι] {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) :
    J ^ 2 ≤ ((‖A‖ : ℝ) : ℂ) • A :=
  sq_le_smul_of_pm hJ (norm_nonneg A)
    (TC.isHermitian_le_norm_smul_one (posSemidef_of_pm hJ).isHermitian)

/-- A `±`-bounded operator is bounded by the bound of `A`: `±J ⪯ A ⪯ c` gives `‖J‖ ≤ c`. -/
theorem norm_le_of_pm [DecidableEq ι] {A J : Matrix ι ι ℂ} (hJ : -A ≤ J ∧ J ≤ A) {c : ℝ}
    (hc : 0 ≤ c) (hA : A ≤ (c : ℂ) • (1 : Matrix ι ι ℂ)) : ‖J‖ ≤ c :=
  TC.norm_le_of_le_le (isHermitian_of_pm hJ) hc ((neg_le_neg hA).trans hJ.1) (hJ.2.trans hA)

end PM

/-! ### `eq:rowsign` ([H15] (3)–(4), [H18] (1)) -/

section Rowsign

variable {ι : Type*} [Fintype ι]

/-- **`eq:rowsign`, first inequality** (plan: `rowsign`): if `±J_i ⪯ A_i` for `i ∈ s` and
`w = ∑_{i∈s} J_i z_i`, then `‖w‖⁴ ≤ (∑_i ⟨A_i⟩_w)(∑_i ⟨A_i⟩_{z_i})`. -/
theorem rowsign {κ : Type*} (s : Finset κ) {A J : κ → Matrix ι ι ℂ}
    (hJ : ∀ i ∈ s, -A i ≤ J i ∧ J i ≤ A i) (z : κ → ι → ℂ) {w : ι → ℂ}
    (hw : w = ∑ i ∈ s, J i *ᵥ z i) :
    (∑ j, ‖w j‖ ^ 2) ^ 2 ≤
      (∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re) * ∑ i ∈ s, (star (z i) ⬝ᵥ (A i *ᵥ z i)).re := by
  have hX : 0 ≤ ∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re :=
    Finset.sum_nonneg fun i hi => re_quad_nonneg (posSemidef_of_pm (hJ i hi)) w
  have hY : 0 ≤ ∑ i ∈ s, (star (z i) ⬝ᵥ (A i *ᵥ z i)).re :=
    Finset.sum_nonneg fun i hi => re_quad_nonneg (posSemidef_of_pm (hJ i hi)) (z i)
  have e : star w ⬝ᵥ w = ∑ i ∈ s, star w ⬝ᵥ (J i *ᵥ z i) :=
    calc star w ⬝ᵥ w = star w ⬝ᵥ ∑ i ∈ s, J i *ᵥ z i := congrArg (fun u => star w ⬝ᵥ u) hw
      _ = ∑ i ∈ s, star w ⬝ᵥ (J i *ᵥ z i) := dotProduct_sum _ _ _
  have hN : ∑ j, ‖w j‖ ^ 2 ≤ Real.sqrt (∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re) *
      Real.sqrt (∑ i ∈ s, (star (z i) ⬝ᵥ (A i *ᵥ z i)).re) :=
    calc ∑ j, ‖w j‖ ^ 2 = (star w ⬝ᵥ w).re := (re_star_dotProduct_self w).symm
      _ = (∑ i ∈ s, star w ⬝ᵥ (J i *ᵥ z i)).re := by rw [e]
      _ ≤ ‖∑ i ∈ s, star w ⬝ᵥ (J i *ᵥ z i)‖ := Complex.re_le_norm _
      _ ≤ _ := norm_sum_inner_le_of_pm s hJ (fun _ => w) z
  exact sq_le_mul_of_le_sqrt_mul_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg ‖w j‖) hX hY hN

/-- **`eq:rowsign`, second inequality** (deterministic form): if moreover `∑_i A_i ⪯ L` with
`L ≥ 0`, then `‖w‖² ≤ L ∑_i ⟨A_i⟩_{z_i}`. (The paper's version holds up to negligible errors
when `∑_i A_i ≲ L` only in the sense of `[H13]`; `LAppCoherent` adds the exceptional set.) -/
theorem rowsign_le [DecidableEq ι] {κ : Type*} (s : Finset κ) {A J : κ → Matrix ι ι ℂ}
    (hJ : ∀ i ∈ s, -A i ≤ J i ∧ J i ≤ A i) {L : ℝ} (hL : 0 ≤ L)
    (hA : ∑ i ∈ s, A i ≤ (L : ℂ) • (1 : Matrix ι ι ℂ)) (z : κ → ι → ℂ) {w : ι → ℂ}
    (hw : w = ∑ i ∈ s, J i *ᵥ z i) :
    ∑ j, ‖w j‖ ^ 2 ≤ L * ∑ i ∈ s, (star (z i) ⬝ᵥ (A i *ᵥ z i)).re := by
  have hY : 0 ≤ ∑ i ∈ s, (star (z i) ⬝ᵥ (A i *ᵥ z i)).re :=
    Finset.sum_nonneg fun i hi => re_quad_nonneg (posSemidef_of_pm (hJ i hi)) (z i)
  have hX : ∑ i ∈ s, (star w ⬝ᵥ (A i *ᵥ w)).re ≤ L * ∑ j, ‖w j‖ ^ 2 := by
    have h := TC.re_dotProduct_mulVec_le_of_le hA w
    rwa [re_quad_sum] at h
  exact le_of_sq_le_mul (Finset.sum_nonneg fun j _ => sq_nonneg ‖w j‖) hY hL
    (rowsign s hJ z hw) hX

end Rowsign

/-! ### E16: inverses lie in the generated subalgebra (Cayley–Hamilton; [L14] (2), [H7] (7)) -/

section Adjoin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **E16** (Cayley–Hamilton): the inverse of a square matrix is a polynomial in the matrix,
`M⁻¹ ∈ ℂ[M]`. (For a singular `M` Mathlib's inverse is `0`.) -/
theorem nonsing_inv_mem_adjoin (M : Matrix ι ι ℂ) : M⁻¹ ∈ Algebra.adjoin ℂ {M} := by
  by_cases hM : IsUnit M.det
  · have hp0 : M.charpoly.coeff 0 ≠ 0 := by
      intro h
      have h' := M.det_eq_sign_charpoly_coeff
      rw [h, mul_zero] at h'
      exact hM.ne_zero h'
    have hsplit : M * Polynomial.aeval M M.charpoly.divX +
        algebraMap ℂ (Matrix ι ι ℂ) (M.charpoly.coeff 0) = 0 := by
      have h := congrArg (Polynomial.aeval M) (Polynomial.X_mul_divX_add M.charpoly)
      rwa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Matrix.aeval_self_charpoly] at h
    have hinv : M * (-(M.charpoly.coeff 0)⁻¹ • Polynomial.aeval M M.charpoly.divX) = 1 := by
      rw [Matrix.mul_smul, eq_neg_of_add_eq_zero_left hsplit, Algebra.algebraMap_eq_smul_one,
        neg_smul_neg, smul_smul, inv_mul_cancel₀ hp0, one_smul]
    rw [Matrix.inv_eq_right_inv hinv]
    exact Subalgebra.smul_mem _ (Polynomial.aeval_mem_adjoin_singleton ℂ M) _
  · rw [Matrix.nonsing_inv_apply_not_isUnit M hM]
    exact zero_mem _

/-- Every subalgebra of matrices is closed under the inverse (for the permutation algebra of
FL23: the inverse factor of `[L14]` stays in `ℂ[S_t]`). -/
theorem nonsing_inv_mem_subalgebra (B : Subalgebra ℂ (Matrix ι ι ℂ)) {M : Matrix ι ι ℂ}
    (hM : M ∈ B) : M⁻¹ ∈ B :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 hM) (nonsing_inv_mem_adjoin M)

/-- **E16** (plan: `inv_mem_adjoin`; [L14] (2): `K = p(S)`): `(1 + cS)⁻¹ ∈ ℂ[S]`. No
invertibility hypothesis is needed. -/
theorem inv_mem_adjoin (S : Matrix ι ι ℂ) (c : ℂ) : (1 + c • S)⁻¹ ∈ Algebra.adjoin ℂ {S} :=
  nonsing_inv_mem_subalgebra _
    (add_mem (one_mem _) (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ S) c))

/-- Whatever commutes with `M` commutes with `M⁻¹` ([L14] (2): `[Ω_G, S] = 0` gives
`[Ω_G, K] = 0`). -/
theorem commute_nonsing_inv {X M : Matrix ι ι ℂ} (h : Commute X M) : Commute X M⁻¹ :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (nonsing_inv_mem_adjoin M) h

end Adjoin

/-! ### Commuting products, inverse bounds, contractions ([L14] (7), [L17], [H7] (5), [H28]) -/

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **[L14] (7)** (`weights.tex` after `eq:transfer`): if `X ⪯ a` with `a ≥ 0`, `0 ⪯ Y ⪯ b` and
`X`, `Y` commute, then `XY ⪯ ab`. (Positivity `0 ⪯ XY` for `X ⪰ 0` is Mathlib's
`Commute.mul_nonneg`; two Hermitian factors with a Hermitian product commute by
`IsSelfAdjoint.commute_iff`.) -/
theorem mul_le_smul_one_of_commute {X Y : Matrix ι ι ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hX : X ≤ (a : ℂ) • (1 : Matrix ι ι ℂ)) (hY0 : 0 ≤ Y) (hY : Y ≤ (b : ℂ) • (1 : Matrix ι ι ℂ))
    (h : Commute X Y) : X * Y ≤ ((a * b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have e : ((a * b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - X * Y =
      (a : ℂ) • ((b : ℂ) • (1 : Matrix ι ι ℂ) - Y) + ((a : ℂ) • (1 : Matrix ι ι ℂ) - X) * Y := by
    rw [Complex.ofReal_mul, smul_sub, smul_smul, sub_mul, Matrix.smul_mul, Matrix.one_mul]
    abel
  have h1 : 0 ≤ (a : ℂ) • ((b : ℂ) • (1 : Matrix ι ι ℂ) - Y) :=
    ((Matrix.le_iff.1 hY).smul (Complex.zero_le_real.2 ha)).nonneg
  have h2 : 0 ≤ ((a : ℂ) • (1 : Matrix ι ι ℂ) - X) * Y :=
    Commute.mul_nonneg (sub_nonneg.2 hX) hY0
      (((Commute.one_left Y).smul_left (a : ℂ)).sub_left h)
  rw [← sub_nonneg, e]
  exact add_nonneg h1 h2

omit [Fintype ι] in
/-- A scalar lower bound `c · 1 ⪯ M` with `c > 0` makes `M` positive definite. -/
theorem posDef_of_scalar_le {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : (c : ℂ) • (1 : Matrix ι ι ℂ) ≤ M) : M.PosDef := by
  have h1 : ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.2 hc)
  have h2 := h1.add_posSemidef (Matrix.le_iff.1 h)
  rwa [add_sub_cancel] at h2

/-- **Norm of an inverse** ([H7] (5): `‖C_i‖ ≤ 2` from `I + aS_i ⪰ I/2`; [H28]: `‖R‖ ≤ 4/3`):
`c · 1 ⪯ M` with `c > 0` gives `‖M⁻¹‖ ≤ c⁻¹`. -/
theorem norm_inv_le_of_scalar_le {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : (c : ℂ) • (1 : Matrix ι ι ℂ) ≤ M) : ‖M⁻¹‖ ≤ c⁻¹ := by
  calc ‖M⁻¹‖ ≤ ‖((c⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)‖ :=
        TC.norm_le_norm_of_nonneg_of_le (posDef_of_scalar_le hc h).inv.posSemidef.nonneg
          (LC.inv_le_of_scalar_le hc h)
    _ ≤ ‖((c⁻¹ : ℝ) : ℂ)‖ := TC.norm_smul_one_le _
    _ = c⁻¹ := Complex.norm_of_nonneg (inv_nonneg.2 hc.le)

/-- `H^{-1/2} H^{-1/2} = H⁻¹` for positive definite `H` ([L17]: the squared modulus of
`H^{-1/2}(HW - WA)A⁻¹`), with `H^{-1/2} = cfc TC.invSqrtFn H`. -/
theorem cfc_invSqrtFn_mul_self {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    cfc TC.invSqrtFn A * cfc TC.invSqrtFn A = A⁻¹ := by
  rw [TC.cfc_mul_cfc, TC.inv_eq_cfc hA.isHermitian hA.isUnit]
  refine cfc_congr fun x hx => ?_
  have hx0 := TC.spectrum_pos_of_posDef hA x hx
  simp only [TC.invSqrtFn]
  rw [← mul_inv, Real.mul_self_sqrt hx0.le]

/-- **Congruence by a contraction** (Def B.4: `B_t = D_Rᴴ K_t L_t K_t D_R`,
`E_{st} = E_{O_t}ᴴ R_s P_{st} R_s E_{O_t}`): `X ⪯ c` with `c ≥ 0` and `Dᴴ D ⪯ 1` give
`Dᴴ X D ⪯ c`. -/
theorem conjTranspose_mul_mul_le_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix ι ι ℂ} {D : Matrix ι m ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hX : X ≤ (c : ℂ) • (1 : Matrix ι ι ℂ)) (hD : Dᴴ * D ≤ 1) :
    Dᴴ * X * D ≤ (c : ℂ) • (1 : Matrix m m ℂ) := by
  calc Dᴴ * X * D ≤ Dᴴ * ((c : ℂ) • (1 : Matrix ι ι ℂ)) * D := TC.conjTranspose_mul_mul_le hX D
    _ = (c : ℂ) • (Dᴴ * D) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ ≤ (c : ℂ) • (1 : Matrix m m ℂ) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.1 hD).smul (Complex.zero_le_real.2 hc)

end Products

end

end Indefinite.LApp
