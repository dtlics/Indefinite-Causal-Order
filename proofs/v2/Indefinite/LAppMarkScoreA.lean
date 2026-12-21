import Indefinite.LCSlope
import Indefinite.LAppMarkCount
import Indefinite.LAppBellWords
import Indefinite.LAppCalibration

/-!
# Weighted mark score, part A: good-sample weights and mark-sector bounds (`LAppMarkScoreA`)

First, self-contained part of the Tier C module `LAppMarkScore` (claim `[H17]` of the high range,
Lemma 10), split at a lemma boundary.  `Indefinite.LAppMarkScore` imports and
re-exports this file; consumers (`LAppMarkW`, `LAppLemma10`) import `Indefinite.LAppMarkScore`
only.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:mark` ("Transfer from a mark to
an ordinary call") and subsection `app:counts` (good-sample estimates):
* On good samples `I + a S_i ⪰ (3/4) I` for small `λ`, `‖C_i‖ ≤ 1 + O(λ)` and
  `av((I - C_i)²) = O(λ)` by the trace bound;
* For each sample, stacking the Bell bras on `(R, u_s)` and `(F, v_s)` over the `K` marks gives a
  stack of squared norm at most `1 + K / N`;
* Inserting `I - √c_s C_s^u` before each extraction gives diagonal Gram blocks `O(λ)` (plus
  `O(1/N)` from the calibration scalar) and off-diagonal Gram blocks `O(1/N)`, so the difference
  stack has squared norm `O(λ + K / N)`; subtracting the identity terms costs `O(K / N)`.

**Plan.**  Tier C outline Part 5.8 (row `LAppMarkScore`: imports `LCSlope`,
`LAppMarkCount`, `LAppBellWords`, `LAppCalibration`); lower-bound appendix outline claim `[H17]`
steps (1)–(2), (4), and §5.4 entry `LAppMarkScore` (`stack_gram`).

## Contents

* **Good-sample weight perturbation (`[H17]` (2)):**
  * `markDiff des pat a s r = 1 - √(c_s) C_s^u` (Hermitian; `‖markDiff‖ ≤ 5` unconditionally);
  * `on_good_of_lower`: a Loewner lower bound `-c_neg I ⪯ a S_i` (`c_neg ≤ 1/4`) with the
    unconditional trace bound `a L ≤ 2 λ n` gives `(3/4) I ⪯ 1 + a S_i`, `‖C_i‖ ≤ 1 + (4/3) c_neg`,
    and `av((1 - C_i)²) ≤ 2 λ + 2 c_neg`;
  * `avg_markDiff_sq_le_of_bounds`: from `av C ≥ (1 + 2λ)⁻¹`, `‖C‖ ≤ 1 + η` (`η ≤ 1`) and
    `av((1 - C)²) ≤ ν`, gives `av((1 - √c C)(1 - √c C)ᴴ) ≤ 96 λ + 48 η + 6 ν + 48 / 4^k`
    (valid for all `k`, including `k = 0`);
  * `avg_markDiff_sq_le_of_lower` (combining the two for `TC.HighParams`) and
    `avg_markDiff_sq_le_uncond` (the unconditional bound `≤ 25` used on bad samples).
* **Mark-set projectors and `outRegs` Bell stacks (`[H17]` (1)):**
  * `markSlotsA P` (`A`-slots of `P`), `markSet κ` (slots holding a mark of `A`), `markSetProj P M`
    (diagonal projector on `OmegaOut` onto `{ω | markSet ω.2.2 = M}`), `outRegs_op1_ref_one`;
  * **`stack_gram`** and `stack_gram_weighted` (instantiating `LAppBellWords.stack_gram_le` and
    `LAppBellWords.stack_gram_le_weighted` on `LC.outRegs P S`).
* **Single-sample fixed-mark-set quadratic bounds (`[H17]` (1), (2), (4)):**
  * `markUnweightedSum P S` and `weightedMarkSum P S des a r`;
  * **`mark_diff_on_sector_le`**: on a fixed sample `r` and mark-set sector `M ⊆ markSlotsA P`,
    `|⟨z', (markUnweightedSum - weightedMarkSum) z⟩| ≤
    (2 √((1 + |M|/N)(α + 25 |M|/N)) + α + 38 |M|/N) ‖z‖²`;
  * **`weighted_mark_on_sector_le`**: unconditionally on `(r, M)`,
    `|⟨z', weightedMarkSum z⟩| ≤ (12 + 24 |M|/N) ‖z‖²` (for the control-1 remainder in
    `LAppMarkScore`).

## Proof routes

* `re_avg_mul_conjTranspose_le_norm_sq`: `A * Aᴴ ≤ ((‖A‖ ^ 2 : ℝ) : ℂ) • 1` (since
  `‖Aᴴ *ᵥ x‖ ≤ ‖Aᴴ‖ ‖x‖ = ‖A‖ ‖x‖` by `Matrix.l2_opNorm_conjTranspose`), then `re_avg_mono` and
  `avg_smul_one`.
* `on_good_of_lower`: `(3/4) • 1 ≤ 1 + a • Si` follows directly from `-(c_neg • 1) ≤ a • Si` and
  `c_neg ≤ 1/4`, so `Ci = (1 + a • Si)⁻¹` (`Ci_of_le`, since `1/2 ≤ 3/4`).  For `‖Ci‖` use
  `norm_inv_le_of_scalar_le` with `1 - c_neg > 0` and `(1 - c_neg)⁻¹ ≤ 1 + (4/3) c_neg` (since
  `(1 - x)(1 + 4x/3) = 1 + x(1 - 4x)/3 ≥ 1` on `[0, 1/4]`).  For `av((1 - Ci)²)`, diagonalize the
  Hermitian `a • Si` via `Matrix.IsHermitian.spectral_theorem` / `TC.trace_cfc`: each eigenvalue
  `μ ≥ -c_neg ≥ -1/4` obeys `(1 - (1 + μ)⁻¹)² = (μ / (1 + μ))² ≤ μ + 2 c_neg` (for `μ ≥ 0`,
  `μ² ≤ μ (1 + μ)²`; for `-c_neg ≤ μ < 0`, `1 + μ ≥ 3/4` and `-μ ≤ 1/4` give
  `μ²/(1 + μ)² ≤ (4/9)(-μ) ≤ -μ ≤ μ + 2 c_neg`), then average and use `avg_Si_le`.
* `avg_markDiff_sq_le_of_bounds`: for `k = 0`, `calibScalar C = 0` so LHS is `1 ≤ 48 / 4^0`.  For
  `1 ≤ k`, `calibScalar_le` with `u = (1 + 2λ)⁻¹ ≥ 4/5` gives `0 ≤ c ≤ (3/2) / (16/25) ≤ 3`, so
  `|c - 1| ≤ 2` and `(c - 1)² ≤ 2 |c - 1|`; `calibDenom_ge` gives `calibDenom C ≥ (1/2)(4/5)² ≥ 1/4`;
  `calibScalar_sub_one_eq` with `1 - 2λ ≤ (avg C).re ≤ 1 + η` and `(avg (C^2)).re ≤ ‖C‖² ≤ 4` gives
  `|c - 1| ≤ 4 (6λ + 3η + 3/4^k)`; finish with `avg_one_sub_sqrt_calibScalar_mul_sq_le`.
* `mark_diff_on_sector_le`: on the sector `M`, terms `s ∉ M` vanish because `markSignAt s *ᵥ z = 0`.
  For `s ∈ M`, `markSignAt s` commutes with `bellAt`, `op1 (.slotIn s)` and `Ji`, satisfies
  `markSignAt s * op1 (.slotIn s) 1 = markSignAt s`, and `(markSignAt s)² *ᵥ z' = z'`.  Rewrite
  `Ji` with `sampleJ_eq_of_present` (`outRegs_op1_ref_one`) and factor the Bell terms as
  `X_sᴴ X_s - Y_sᴴ Y_s = Z_sᴴ X_s + X_sᴴ Z_s - Z_sᴴ Z_s` with `X_s = bellExtract … 1`,
  `Y_s = bellExtract … (√c_s C_s)`, `Z_s = bellExtract … (markDiff s) = X_s - Y_s`.  Apply
  Cauchy–Schwarz over `s ∈ M` together with `stack_gram` (`1 + |M|/N`) and `stack_gram_weighted`
  (`α + 25 |M|/N`, using `norm_markDiff_le`).  Bound the identity difference
  `N⁻¹ σ_s (c_s C_s² - 1)_{u_s} Φ_{F v_s}` termwise by `(3 · 4 + 1) / N = 13 / N` via `c_le`,
  `norm_Cu_le`, `norm_op1_le`, `norm_bellAt_le_one`.
* `weighted_mark_on_sector_le`: same sector reduction on `M`, using `stack_gram_weighted` directly
  for `Y_s = bellExtract … (√c_s C_s)` with `α = 12` (`re_avg_mul_conjTranspose_le_norm_sq` and
  `‖√c_s C_s‖ ≤ 2√3`) and `β = 2√3` (`β² = 12`), plus the identity term `≤ 12 |M| / N`.

Private helpers go in the namespace `Indefinite.LApp.LAppMarkScoreAAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Good-sample weight perturbation (`[H17]` (2)) -/

section GoodWeight

namespace LAppMarkScoreAAux

private theorem star_dotProduct_self_eq {α : Type*} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- For any square matrix `A` on `TC.Dat k`, `av(A Aᴴ) ≤ ‖A‖²`. -/
theorem re_avg_mul_conjTranspose_le_norm_sq {k : ℕ} (A : CMatrix (TC.Dat k)) :
    (avg (A * Aᴴ)).re ≤ ‖A‖ ^ 2 := by
  have htr : (A * Aᴴ).trace.re = ∑ j : TC.Dat k, ∑ i : TC.Dat k, ‖A i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ i : TC.Dat k, ((A * Aᴴ) i i).re
        = ∑ i : TC.Dat k, ∑ j : TC.Dat k, ‖A i j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      _ = ∑ j : TC.Dat k, ∑ i : TC.Dat k, ‖A i j‖ ^ 2 := Finset.sum_comm
  have hcol : ∀ j : TC.Dat k, ∑ i : TC.Dat k, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro j
    let ej : EuclideanSpace ℂ (TC.Dat k) := EuclideanSpace.single j 1
    have hnorm_ej : ‖ej‖ = 1 := by simp [ej]
    have hlin : (Matrix.toEuclideanLin A ej).ofLp = fun i => A i j := by
      ext i
      simp [ej, Matrix.toLpLin_apply]
    have hle : ‖Matrix.toEuclideanLin A ej‖ ≤ ‖A‖ := by
      have h := (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm ej
      rw [hnorm_ej, mul_one] at h
      exact h.trans_eq (Matrix.l2_opNorm_def A).symm
    have hsq : ‖Matrix.toEuclideanLin A ej‖ ^ 2 = ∑ i : TC.Dat k, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [congrFun hlin i]
    rw [← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum : (A * Aᴴ).trace.re ≤ (2 : ℝ) ^ k * ‖A‖ ^ 2 := by
    rw [htr]
    calc ∑ j : TC.Dat k, ∑ i : TC.Dat k, ‖A i j‖ ^ 2
        ≤ ∑ _j : TC.Dat k, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (Fintype.card (TC.Dat k) : ℝ) * ‖A‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ k * ‖A‖ ^ 2 := by rw [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
  rw [avg_bits_eq, show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
    div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).2 (by linarith)

end LAppMarkScoreAAux

variable {k L : ℕ}

/-- **The mark-weight perturbation** `D_s(r) = I - √c_s C_s^u` (`app:mark`, `[H17]` (2)) inserted
before each Bell extraction `(R, u_s), (F, v_s)` when replacing `Φ_{R u_s} - I/N` by `J_s(R)`. -/
def markDiff (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (s : Fin L)
    (r : SampleSeq L des) : CMatrix (TC.Dat k) :=
  1 - (Real.sqrt (ci des pat a s r) : ℂ) • Cu des pat a s r

theorem markDiff_isHermitian (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (s : Fin L)
    (r : SampleSeq L des) : (markDiff des pat a s r).IsHermitian := by
  show (1 - (Real.sqrt (ci des pat a s r) : ℂ) • Cu des pat a s r)ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    (Cu_posDef des pat a s r).isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  rfl

/-- Unconditional operator-norm bound `‖I - √c_s C_s^u‖ ≤ 5` (valid on every sample, good or bad,
when `0 ≤ λ ≤ 1/8` and `a L ≤ 2 λ n`). -/
theorem norm_markDiff_le (des : Design (TC.Dat k)) (pat : Fin L → Bool) {a lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (s : Fin L) (r : SampleSeq L des) :
    ‖markDiff des pat a s r‖ ≤ 5 := by
  have hc3 : ci des pat a s r ≤ 3 := c_le des pat a ha hlam0 hlam hbd s r
  have hsqrt : Real.sqrt (ci des pat a s r) ≤ 2 := by
    calc Real.sqrt (ci des pat a s r) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by norm_num
  have hCu : ‖Cu des pat a s r‖ ≤ 2 := norm_Cu_le des pat a s r
  have h1 : ‖(1 : CMatrix (TC.Dat k))‖ ≤ 1 := TC.norm_one_le
  have h2 : ‖(Real.sqrt (ci des pat a s r) : ℂ) • Cu des pat a s r‖ ≤ 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg (ci des pat a s r), norm_nonneg (Cu des pat a s r)]
  calc ‖markDiff des pat a s r‖
      ≤ ‖(1 : CMatrix (TC.Dat k))‖ +
          ‖(Real.sqrt (ci des pat a s r) : ℂ) • Cu des pat a s r‖ := norm_sub_le _ _
    _ ≤ 5 := by linarith

/-- Unconditional diagonal Gram bound `av((I - √c_s C_s^u)(I - √c_s C_s^u)ᴴ) ≤ 25` (used on bad
samples). -/
theorem avg_markDiff_sq_le_uncond (des : Design (TC.Dat k)) (pat : Fin L → Bool) {a lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (s : Fin L) (r : SampleSeq L des) :
    (avg (markDiff des pat a s r * (markDiff des pat a s r)ᴴ)).re ≤ 25 := by
  have h1 := LAppMarkScoreAAux.re_avg_mul_conjTranspose_le_norm_sq (markDiff des pat a s r)
  have h2 := norm_markDiff_le des pat ha hlam0 hlam hbd s r
  nlinarith [norm_nonneg (markDiff des pat a s r)]

/-- **Good-sample consequences of a Loewner lower bound** (`app:counts`, `[H9]` (4)–(5)): whenever
`-c_neg I ⪯ a S_i` with `0 ≤ c_neg ≤ 1/4` and `a L ≤ 2 λ n`, no reset occurs (`1 + a S_i ⪰ (3/4) I`),
`‖C_i‖ ≤ 1 + (4/3) c_neg`, and `av((I - C_i)²) ≤ 2 λ + 2 c_neg`. -/
theorem on_good_of_lower (des : Design (TC.Dat k)) (pat : Fin L → Bool) {a lam c_neg : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hc0 : 0 ≤ c_neg) (hc4 : c_neg ≤ 1 / 4)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (ℓ : SampleList) (t : ℕ)
    (r : SampleSeq L des)
    (hS : -((c_neg : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ (a : ℂ) • Si des pat ℓ t r) :
    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r ∧
      ‖Ci des pat a ℓ t r‖ ≤ 1 + (4 / 3 : ℝ) * c_neg ∧
      (avg ((1 - Ci des pat a ℓ t r) ^ 2)).re ≤ 2 * lam + 2 * c_neg := by
  set A : CMatrix (TC.Dat k) := (a : ℂ) • Si des pat ℓ t r
  have h1c : ((1 - c_neg : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + A := by
    rw [Matrix.le_iff]
    have heq : 1 + A - ((1 - c_neg : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) =
        A - -((c_neg : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, neg_smul]
      abel
    rw [heq]
    exact Matrix.le_iff.1 hS
  have h34 : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + A := by
    refine le_trans ?_ h1c
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
  have hhalf : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + A := by
    refine le_trans ?_ h34
    rw [Matrix.le_iff, ← sub_smul, show ((3 / 4 : ℝ) : ℂ) - 2⁻¹ = ((1 / 4 : ℝ) : ℂ) by push_cast; norm_num]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num))
  have hCi : Ci des pat a ℓ t r = (1 + A)⁻¹ := Ci_of_le des pat a ℓ t r hhalf
  have hnorm : ‖Ci des pat a ℓ t r‖ ≤ 1 + (4 / 3 : ℝ) * c_neg := by
    rw [hCi]
    have h1 := norm_inv_le_of_scalar_le (by linarith : 0 < 1 - c_neg) h1c
    refine h1.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - c_neg)]
    nlinarith
  have havg_sq : (avg ((1 - Ci des pat a ℓ t r) ^ 2)).re ≤ 2 * lam + 2 * c_neg := by
    have hA : A.IsHermitian := by
      show ((a : ℂ) • Si des pat ℓ t r)ᴴ = (a : ℂ) • Si des pat ℓ t r
      rw [Matrix.conjTranspose_smul, (Si_isHermitian des pat ℓ t r).eq, Complex.star_def,
        Complex.conj_ofReal]
    let U : CMatrix (TC.Dat k) := (hA.eigenvectorUnitary : CMatrix (TC.Dat k))
    let μ : TC.Dat k → ℝ := hA.eigenvalues
    have hUUh : U * Uᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hUhU : Uᴴ * U = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hspec : A = U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hA.spectral_theorem
    have hμ_ge : ∀ i : TC.Dat k, -c_neg ≤ μ i := by
      intro i
      let vi : TC.Dat k → ℂ := (hA.eigenvectorBasis i).ofLp
      have hvi_norm : ∑ j : TC.Dat k, ‖vi j‖ ^ 2 = 1 := by
        have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
        have h2 := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)
        rw [h1, one_pow] at h2
        exact h2.symm
      have hmul : A *ᵥ vi = ((μ i : ℝ) : ℂ) • vi := by
        have h := hA.mulVec_eigenvectorBasis i
        simpa [vi, μ, RCLike.ofReal_real_eq_id, Complex.real_smul] using h
      have hpsd : (A - -((c_neg : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))).PosSemidef :=
        Matrix.le_iff.1 hS
      have hnn := hpsd.re_dotProduct_nonneg vi
      have hval : (star vi ⬝ᵥ ((A - -((c_neg : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) *ᵥ vi)).re =
          μ i + c_neg := by
        rw [Matrix.sub_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec,
          sub_eq_add_neg, neg_smul, neg_neg, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← add_mul, ← Complex.ofReal_add,
          LAppMarkScoreAAux.star_dotProduct_self_eq, hvi_norm, Complex.ofReal_one, mul_one,
          Complex.ofReal_re]
      rw [RCLike.re_to_complex, hval] at hnn
      linarith
    have h1A_eq : 1 + A = U * Matrix.diagonal (fun i => ((1 + μ i : ℝ) : ℂ)) * Uᴴ := by
      have h1_eq : (1 : CMatrix (TC.Dat k)) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
        simp [hUUh]
      have hd : Matrix.diagonal (fun _ : TC.Dat k => (1 : ℂ)) +
          Matrix.diagonal (fun i : TC.Dat k => ((μ i : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : TC.Dat k => ((1 + μ i : ℝ) : ℂ)) := by
        ext p q; by_cases hpq : p = q <;> simp [hpq]
      conv_lhs => rw [h1_eq, hspec]
      rw [← Matrix.add_mul, ← Matrix.mul_add, hd]
    have hinv_eq : (1 + A)⁻¹ = U * Matrix.diagonal (fun i => (((1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1A_eq]
      calc U * Matrix.diagonal (fun i => ((1 + μ i : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (((1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => ((1 + μ i : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (((1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((1 + μ i : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (((1 + μ i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
              rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (1 : CMatrix (TC.Dat k)) * Uᴴ := by
              have hd : Matrix.diagonal (fun i => ((1 + μ i : ℝ) : ℂ)) *
                  Matrix.diagonal (fun i => (((1 + μ i)⁻¹ : ℝ) : ℂ)) = 1 := by
                rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
                congr 1; funext i
                rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hμ_ge i]),
                  Complex.ofReal_one]
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUh]
    have hdiff_eq : 1 - Ci des pat a ℓ t r =
        U * Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      have h1_eq : (1 : CMatrix (TC.Dat k)) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
        simp [hUUh]
      have hd : Matrix.diagonal (fun _ : TC.Dat k => (1 : ℂ)) -
          Matrix.diagonal (fun i : TC.Dat k => (((1 + μ i)⁻¹ : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : TC.Dat k => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) := by
        ext p q; by_cases hpq : p = q <;> simp [hpq]
      rw [hCi, hinv_eq]
      conv_lhs => rw [h1_eq]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
    have hsq_eq : (1 - Ci des pat a ℓ t r) ^ 2 =
        U * Matrix.diagonal (fun i => (((1 - (1 + μ i)⁻¹) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [sq, hdiff_eq]
      have hd : Matrix.diagonal (fun i : TC.Dat k => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i : TC.Dat k => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : TC.Dat k => (((1 - (1 + μ i)⁻¹) ^ 2 : ℝ) : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; rw [← Complex.ofReal_mul, sq]
      calc U * Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((1 - (1 + μ i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
              rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (((1 - (1 + μ i)⁻¹) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [hd]
    have htr_sq : ((1 - Ci des pat a ℓ t r) ^ 2).trace.re =
        ∑ i : TC.Dat k, (1 - (1 + μ i)⁻¹) ^ 2 := by
      rw [hsq_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul,
        Matrix.trace_diagonal, Complex.re_sum]
      simp only [Complex.ofReal_re]
    have htr_A : A.trace.re = ∑ i : TC.Dat k, μ i := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul,
        Matrix.trace_diagonal, Complex.re_sum]
      simp only [Complex.ofReal_re]
    have hscalar : ∀ x : ℝ, -c_neg ≤ x → (1 - (1 + x)⁻¹) ^ 2 ≤ x + 2 * c_neg := by
      intro x hx
      have hpos : 0 < 1 + x := by linarith
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
      rw [heq, div_pow, div_le_iff₀ (pow_pos hpos 2)]
      by_cases hx0 : 0 ≤ x
      · nlinarith [sq_nonneg x]
      · push Not at hx0
        have h1 : (3 / 4 : ℝ) ≤ 1 + x := by linarith
        have h2 : (9 / 16 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith
        have h3 : -x ≤ 1 / 4 := by linarith
        nlinarith [sq_nonneg x]
    have hsum_le : ((1 - Ci des pat a ℓ t r) ^ 2).trace.re ≤
        A.trace.re + (2 : ℝ) ^ k * (2 * c_neg) := by
      rw [htr_sq, htr_A]
      calc ∑ i : TC.Dat k, (1 - (1 + μ i)⁻¹) ^ 2
          ≤ ∑ i : TC.Dat k, (μ i + 2 * c_neg) := Finset.sum_le_sum fun i _ => hscalar (μ i) (hμ_ge i)
        _ = (∑ i : TC.Dat k, μ i) + (Fintype.card (TC.Dat k) : ℝ) * (2 * c_neg) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (∑ i : TC.Dat k, μ i) + (2 : ℝ) ^ k * (2 * c_neg) := by
              rw [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
    have havg_A : (avg A).re ≤ 2 * lam := by
      rw [show A = (a : ℂ) • Si des pat ℓ t r from rfl, avg_smul, Complex.re_ofReal_mul]
      have hSi := avg_Si_le des pat ℓ t r
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc a * (avg (Si des pat ℓ t r)).re
          ≤ a * ((L : ℝ) / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hSi ha
        _ = a * (L : ℝ) / (2 : ℝ) ^ k := by ring
        _ ≤ (2 * lam * (2 : ℝ) ^ k) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hbd h2pos.le
        _ = 2 * lam := by field_simp [h2pos.ne']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hrew : ∀ M : CMatrix (TC.Dat k), (avg M).re = M.trace.re / (2 : ℝ) ^ k := fun M => by
      rw [avg_bits_eq, show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, ← div_eq_inv_mul]
    calc (avg ((1 - Ci des pat a ℓ t r) ^ 2)).re
        = ((1 - Ci des pat a ℓ t r) ^ 2).trace.re / (2 : ℝ) ^ k := hrew _
      _ ≤ (A.trace.re + (2 : ℝ) ^ k * (2 * c_neg)) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hsum_le h2pos.le
      _ = (avg A).re + 2 * c_neg := by rw [hrew A]; field_simp [h2pos.ne']
      _ ≤ 2 * lam + 2 * c_neg := by linarith
  exact ⟨h34, hnorm, havg_sq⟩

/-- **Diagonal Gram block of `I - √c C`** (`[H17]` (2), matrix level): for any `C ≻ 0` satisfying
the good-sample bounds `(1 + 2λ)⁻¹ ≤ av C`, `‖C‖ ≤ 1 + η` (`0 ≤ η ≤ 1`), and `av((1 - C)²) ≤ ν`
with `0 ≤ λ ≤ 1/8`, `av((1 - √c C)(1 - √c C)ᴴ) ≤ 96 λ + 48 η + 6 ν + 48 / 4^k`.  Holds for every
`k : ℕ`, including `k = 0`. -/
theorem avg_markDiff_sq_le_of_bounds {C : CMatrix (TC.Dat k)} (hC : C.PosDef)
    {lam η ν : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hν0 : 0 ≤ ν) (havg : (1 + 2 * lam)⁻¹ ≤ (avg C).re) (hnorm : ‖C‖ ≤ 1 + η)
    (hsq : (avg ((1 - C) ^ 2)).re ≤ ν) :
    (avg ((1 - (Real.sqrt (calibScalar C) : ℂ) • C) *
        (1 - (Real.sqrt (calibScalar C) : ℂ) • C)ᴴ)).re ≤
      96 * lam + 48 * η + 6 * ν + 48 / (4 : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [calibScalar, pow_zero, inv_one, sub_self, zero_div, Real.sqrt_zero,
      Complex.ofReal_zero, zero_smul, sub_zero, Matrix.conjTranspose_one, Matrix.mul_one,
      avg_one, Complex.one_re, div_one]
    linarith
  · have hk1 : 1 ≤ k := hk
    set c := calibScalar C
    set u := (1 + 2 * lam)⁻¹
    have hu_pos : 0 < u := by positivity
    have hu_ge : (4 / 5 : ℝ) ≤ u := by
      have h1 : 1 + 2 * lam ≤ 5 / 4 := by linarith
      calc (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ := by norm_num
        _ ≤ (1 + 2 * lam)⁻¹ := inv_anti₀ (by linarith) h1
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have h2inv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
      calc ((2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2ge
        _ = 1 / 2 := by norm_num
    have hc0 : 0 ≤ c := calibScalar_nonneg hC.posSemidef
    have hc3 : c ≤ 3 := by
      have h1 := calibScalar_le hC hu_pos havg
      have h2 : (1 + ((2 : ℝ) ^ k)⁻¹) / u ^ 2 ≤ (3 / 2 : ℝ) / (16 / 25 : ℝ) := by
        refine div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by nlinarith)
      linarith
    have hc_sq : (c - 1) ^ 2 ≤ 2 * |c - 1| := by
      have habs : |c - 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      calc (c - 1) ^ 2 = |c - 1| * |c - 1| := by rw [← sq, sq_abs]
        _ ≤ 2 * |c - 1| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    have hden_ge : (1 / 4 : ℝ) ≤ calibDenom C := by
      have h1 := calibDenom_ge hC.posSemidef
      have h2 : (1 - ((2 : ℝ) ^ k)⁻¹) * u ^ 2 ≤ (1 - ((2 : ℝ) ^ k)⁻¹) * (avg C).re ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le havg 2) (by linarith)
      nlinarith
    have havg_le : (avg C).re ≤ 1 + η := by
      have hdiag : ∀ i : TC.Dat k, (C i i).re ≤ 1 + η := by
        intro i
        let ei : EuclideanSpace ℂ (TC.Dat k) := EuclideanSpace.single i 1
        have hlin : (Matrix.toEuclideanLin C ei).ofLp = fun j => C j i := by
          ext j
          simp [ei, Matrix.toLpLin_apply]
        have hnorm_ei : ‖ei‖ = 1 := by simp [ei]
        have h1 : ‖C i i‖ ≤ ‖Matrix.toEuclideanLin C ei‖ := by
          have h2 : ‖(Matrix.toEuclideanLin C ei).ofLp i‖ ≤ ‖Matrix.toEuclideanLin C ei‖ :=
            PiLp.norm_apply_le _ i
          rwa [congrFun hlin i] at h2
        have h2 : ‖Matrix.toEuclideanLin C ei‖ ≤ ‖C‖ := by
          have h := (Matrix.toEuclideanLin C).toContinuousLinearMap.le_opNorm ei
          rw [hnorm_ei, mul_one] at h
          exact h.trans_eq (Matrix.l2_opNorm_def C).symm
        exact (Complex.re_le_norm (C i i)).trans ((h1.trans h2).trans hnorm)
      have htr : C.trace.re = ∑ i : TC.Dat k, (C i i).re := by
        rw [Matrix.trace, Complex.re_sum]
        rfl
      have htr_le : C.trace.re ≤ (2 : ℝ) ^ k * (1 + η) := by
        rw [htr]
        calc ∑ i : TC.Dat k, (C i i).re
            ≤ ∑ _i : TC.Dat k, (1 + η) := Finset.sum_le_sum fun i _ => hdiag i
          _ = (Fintype.card (TC.Dat k) : ℝ) * (1 + η) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (2 : ℝ) ^ k * (1 + η) := by rw [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
      rw [avg_bits_eq, show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, ← div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).2 (by linarith)
    have havg_ge_lin : 1 - 2 * lam ≤ (avg C).re := by
      have : 1 - 2 * lam ≤ u := by
        dsimp only [u]
        rw [← one_div, le_div_iff₀ (by linarith)]
        nlinarith
      exact this.trans havg
    have h1_sub_avg : |1 - (avg C).re ^ 2| ≤ 4 * lam + 3 * η := by
      have havg_nn : 0 ≤ (avg C).re := by linarith
      refine abs_le.2 ⟨?_, ?_⟩
      · have hup : (avg C).re ^ 2 ≤ (1 + η) ^ 2 := pow_le_pow_left₀ havg_nn havg_le 2
        nlinarith
      · have hlo : (1 - 2 * lam) ^ 2 ≤ (avg C).re ^ 2 := pow_le_pow_left₀ (by linarith) havg_ge_lin 2
        nlinarith
    have hC2_le : (avg (C ^ 2)).re ≤ 4 := by
      have h1 : C ^ 2 = C * Cᴴ := by rw [sq, hC.isHermitian.eq]
      rw [h1]
      have h2 := LAppMarkScoreAAux.re_avg_mul_conjTranspose_le_norm_sq C
      nlinarith [norm_nonneg C]
    have hC2_nn : 0 ≤ (avg (C ^ 2)).re := by
      have h1 : C ^ 2 = Cᴴ * C := by rw [sq, hC.isHermitian.eq]
      rw [h1]
      exact re_avg_nonneg (Matrix.posSemidef_conjTranspose_mul_self C)
    have hC2_sub : |(avg (C ^ 2)).re - 1| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hsub_le : |c - 1| ≤ 16 * lam + 12 * η + 12 / (4 : ℝ) ^ k := by
      rw [show c = calibScalar C from rfl, calibScalar_sub_one_eq hk1 hC, abs_div,
        abs_of_pos (calibDenom_pos hk1 hC)]
      have hnum : |1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k| ≤
          4 * lam + 3 * η + 3 / (4 : ℝ) ^ k := by
        calc |1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k|
            ≤ |1 - (avg C).re ^ 2| + |((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k| := abs_add_le _ _
          _ = |1 - (avg C).re ^ 2| + |(avg (C ^ 2)).re - 1| / (4 : ℝ) ^ k := by
                rw [abs_div, abs_of_pos h4pos]
          _ ≤ 4 * lam + 3 * η + 3 / (4 : ℝ) ^ k :=
                add_le_add h1_sub_avg (div_le_div_of_nonneg_right hC2_sub h4pos.le)
      calc |1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k| / calibDenom C
          ≤ (4 * lam + 3 * η + 3 / (4 : ℝ) ^ k) / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
        _ = 16 * lam + 12 * η + 12 / (4 : ℝ) ^ k := by ring
    have hmain := avg_one_sub_sqrt_calibScalar_mul_sq_le hC.posSemidef
    have hc_eq : calibScalar C = c := rfl
    rw [hc_eq] at hmain
    have hdiff_nn : 0 ≤ (avg ((1 - C) ^ 2)).re := by
      have hH : (1 - C).IsHermitian := Matrix.isHermitian_one.sub hC.isHermitian
      rw [show (1 - C) ^ 2 = (1 - C)ᴴ * (1 - C) by rw [sq, hH.eq]]
      exact re_avg_nonneg (Matrix.posSemidef_conjTranspose_mul_self (1 - C))
    have hc_nu : 2 * c * (avg ((1 - C) ^ 2)).re ≤ 6 * ν := by
      have h1 : c * (avg ((1 - C) ^ 2)).re ≤ 3 * ν :=
        mul_le_mul hc3 hsq hdiff_nn (by norm_num)
      calc 2 * c * (avg ((1 - C) ^ 2)).re
          = 2 * (c * (avg ((1 - C) ^ 2)).re) := mul_assoc _ _ _
        _ ≤ 2 * (3 * ν) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 6 * ν := by ring
    have hcsq_le : 2 * (c - 1) ^ 2 ≤ 64 * lam + 48 * η + 48 / (4 : ℝ) ^ k := by
      calc 2 * (c - 1) ^ 2
          ≤ 2 * (2 * |c - 1|) := mul_le_mul_of_nonneg_left hc_sq (by norm_num)
        _ = 4 * |c - 1| := by ring
        _ ≤ 4 * (16 * lam + 12 * η + 12 / (4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hsub_le (by norm_num)
        _ = 64 * lam + 48 * η + 48 / (4 : ℝ) ^ k := by ring
    calc (avg ((1 - (Real.sqrt c : ℂ) • C) * (1 - (Real.sqrt c : ℂ) • C)ᴴ)).re
        ≤ 2 * (c - 1) ^ 2 + 2 * c * (avg ((1 - C) ^ 2)).re := hmain
      _ ≤ (64 * lam + 48 * η + 48 / (4 : ℝ) ^ k) + 6 * ν := add_le_add hcsq_le hc_nu
      _ ≤ 96 * lam + 48 * η + 6 * ν + 48 / (4 : ℝ) ^ k := by linarith

/-- **Diagonal Gram block of `markDiff` under a lower bound on `S_s`** (`TC.HighParams` form,
connecting `LAppGoodSamples` directly to `replace_by_J`): when `L ≤ 2 m`, `λ ≤ 1/8`, `λ K_g ≤ 1/4`,
and `-K_g T₀ I ⪯ S_s^{uA}` at an `A`-slot `s`,
`av((I - √c_s C_s^u)(I - √c_s C_s^u)ᴴ) ≤ 108 λ (1 + K_g) + 48 / 4^k`. -/
theorem avg_markDiff_sq_le_of_lower {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (hL : L ≤ 2 * HP.m) (hlam8 : cs.lam ≤ 1 / 8)
    {K_g : ℝ} (hKg0 : 0 ≤ K_g) (hlamKg : cs.lam * K_g ≤ 1 / 4)
    {s : Fin L} (hs : pat s = false) (r : SampleSeq L des)
    (hS : -((K_g * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des pat .uA s r) :
    (avg (markDiff des pat HP.a s r * (markDiff des pat HP.a s r)ᴴ)).re ≤
      108 * cs.lam * (1 + K_g) + 48 / (4 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hbd : HP.a * (L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  have hSa : -((cs.lam * K_g : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      (HP.a : ℂ) • Si des pat .uA s r := by
    have hmul : HP.a * (K_g * HP.T₀) = cs.lam * K_g := by
      rw [TC.HighParams.a]
      field_simp [HP.T₀_pos.ne']
    have h1 := Matrix.PosSemidef.smul (Matrix.le_iff.1 hS) (Complex.zero_le_real.2 HP.a_pos.le)
    rw [Matrix.le_iff]
    have heq : (HP.a : ℂ) • (Si des pat .uA s r -
        -((K_g * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) =
        (HP.a : ℂ) • Si des pat .uA s r -
        -((cs.lam * K_g : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
      simp only [smul_sub, neg_smul, smul_neg, smul_smul, ← Complex.ofReal_mul, hmul]
    rwa [heq] at h1
  have ⟨_, hnorm, hsq⟩ := on_good_of_lower des pat HP.a_pos.le cs.lam_pos.le
    (mul_nonneg cs.lam_pos.le hKg0) hlamKg hbd .uA s r hSa
  have hu : Cu des pat HP.a s r = Ci des pat HP.a .uA s r := by
    simp [Cu, uList, hs]
  have havg : (1 + 2 * cs.lam)⁻¹ ≤ (avg (Cu des pat HP.a s r)).re := by
    rw [hu]
    exact avg_Ci_ge_high des pat HP hL .uA s r
  have hη0 : 0 ≤ (4 / 3 : ℝ) * (cs.lam * K_g) := by
    nlinarith [cs.lam_pos]
  have hη1 : (4 / 3 : ℝ) * (cs.lam * K_g) ≤ 1 := by linarith
  have hν0 : 0 ≤ 2 * cs.lam + 2 * (cs.lam * K_g) := by nlinarith [cs.lam_pos]
  have hmain := avg_markDiff_sq_le_of_bounds (Cu_posDef des pat HP.a s r) cs.lam_pos.le hlam8
    hη0 hη1 hν0 havg (by rwa [hu]) (by rwa [hu])
  have hcoeff : 96 * cs.lam + 48 * ((4 / 3 : ℝ) * (cs.lam * K_g)) +
      6 * (2 * cs.lam + 2 * (cs.lam * K_g)) + 48 / (4 : ℝ) ^ k ≤
      108 * cs.lam * (1 + K_g) + 48 / (4 : ℝ) ^ k := by
    nlinarith [cs.lam_pos]
  exact hmain.trans hcoeff

end GoodWeight

/-! ### Mark-set projectors and `outRegs` Bell stacks (`[H17]` (1)) -/

section MarkSets

variable {k D : ℕ}

/-- The `A`-slots of a protocol (`P.pattern s = false`), matching `LC.slotsA P` of `LCWeightsA`. -/
def markSlotsA (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) : Finset (Fin P.L) :=
  Finset.univ.filter fun s : Fin P.L => P.pattern s = false

theorem card_markSlotsA (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    (markSlotsA P).card = P.countA :=
  rfl

/-- The set of slots whose environment register holds a mark of box `A`. -/
def markSet {L : ℕ} (κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => isMarkRegA (κ j) = true

theorem card_markSet {L : ℕ} (κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (markSet κ).card = markNumA κ :=
  rfl

theorem isMarkRegA_eq_isMarkReg (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    isMarkRegA c = LC.isMarkReg c := by
  rcases c with _ | (l | l) <;> rfl

theorem markNumA_eq_markNum {L : ℕ} (κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    markNumA κ = LC.markNum κ := by
  unfold markNumA LC.markNum
  congr 1

/-- The diagonal projector on `OmegaOut` onto configurations whose set of marked slots is `M`. -/
def markSetProj (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (M : Finset (Fin P.L)) :
    CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.diagonal fun ω => if markSet ω.2.2 = M then 1 else 0

theorem markSetProj_isHermitian (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : Finset (Fin P.L)) : (markSetProj (k := k) P M).IsHermitian := by
  show (markSetProj P M)ᴴ = markSetProj P M
  rw [markSetProj, Matrix.diagonal_conjTranspose]
  congr 1; funext ω; simp only [Pi.star_apply]; split_ifs <;> simp

theorem markSetProj_mul_self (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : Finset (Fin P.L)) :
    markSetProj (k := k) P M * markSetProj P M = markSetProj P M := by
  rw [markSetProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext ω; split_ifs <;> simp

theorem markSetProj_mul_of_ne (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {M M' : Finset (Fin P.L)} (h : M ≠ M') :
    markSetProj (k := k) P M * markSetProj P M' = 0 := by
  rw [markSetProj, markSetProj, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; funext ω
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  · simp
  · simp
  · simp

theorem sum_markSetProj (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    ∑ M : Finset (Fin P.L), markSetProj (k := k) P M = 1 := by
  ext ω ω'
  simp only [Matrix.sum_apply, markSetProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : ω = ω'
  · subst h
    simp
  · simp [h]

/-- The reference data register `R` is everywhere present in `LC.outRegs P S`. -/
theorem outRegs_op1_ref_one (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) :
    (LC.outRegs P S).op1 .ref 1 = 1 := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_ref,
    LC.refDataLens, TC.Lens.op_snd, TC.Lens.op_fst, TC.Lens.op_whole]
  simp

/-- **`stack_gram`** (plan name; `[H17]` (1)): on `LC.outRegs P S`, the stack of Bell projectors
`(R, u_s), (F, v_s)` over a set `M` of marked slots has norm at most `1 + |M| / 4^k`. -/
theorem stack_gram (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (M : Finset (Fin P.L)) :
    ‖∑ s ∈ M, (LC.outRegs P S).bellAt .ref (.slotIn s) *
        (LC.outRegs P S).bellAt .out (.slotOut s)‖ ≤
      1 + (M.card : ℝ) / (4 : ℝ) ^ k :=
  stack_gram_le (LC.outRegs P S) M TC.Addr.slotIn TC.Addr.slotOut
    (fun s _ => by simp)
    (fun s _ t _ hst => by simp [hst])

/-- Weighted stack bound on `LC.outRegs P S` (`[H17]` (1)): for weights `D s` on `u_s` with
`av(D_s D_sᴴ) ≤ α` and `‖D_s‖ ≤ β`, the weighted Bell-extraction stack over `M` has squared norm at
most `α + |M| β² / 4^k`. -/
theorem stack_gram_weighted (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (M : Finset (Fin P.L)) (D : Fin P.L → CMatrix (TC.Dat k)) {α β : ℝ}
    (hα : 0 ≤ α) (hDα : ∀ s ∈ M, (avg (D s * (D s)ᴴ)).re ≤ α) (hDβ : ∀ s ∈ M, ‖D s‖ ≤ β) :
    ‖∑ s ∈ M, (bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) (D s))ᴴ *
        bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) (D s)‖ ≤
      α + (M.card : ℝ) * β ^ 2 / (4 : ℝ) ^ k := by
  refine stack_gram_le_weighted (LC.outRegs P S) M TC.Addr.slotIn TC.Addr.slotOut D
    (fun s _ => by simp) (fun s _ t _ hst => by simp [hst]) hα ?_ hDβ
  intro s hs
  have h := hDα s hs
  rwa [avg_bits_eq] at h

end MarkSets

/-! ### Single-sample mark-sector comparison (`[H17]` (1), (2), (4)) -/

section SectorBounds

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- The unweighted mark sum of `LCSlope.slopeOp` restricted to `A`-slots (before `Π_⊥ Σ`):
`∑_{s at A} Π^mark_s x_s (Φ_{R u_s} - I/N) Φ_{F v_s}`. -/
def markUnweightedSum : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  ∑ s ∈ markSlotsA P,
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
      ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
      (LC.outRegs P S).bellAt .out (.slotOut s)

/-- The weighted mark sum for a fixed sample record `r` (before `Π^C_0 Π_⊥` and sample compression
`𝒲`; matches the summand of `LCWeights.WeightData.MW`):
`∑_{s at A} Π^mark_s x_s J_s(R)(r) Φ_{F v_s}`. -/
def weightedMarkSum (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  ∑ s ∈ markSlotsA P,
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
      Ji (LC.outRegs P S) des P.pattern a s r .ref *
      (LC.outRegs P S).bellAt .out (.slotOut s)

namespace LAppMarkScoreAAux

private theorem markSignAt_eq_diagonal {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L) :
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) =
      Matrix.diagonal fun ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        match ω.2.2 s with
        | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ)
        | _ => 0 := by
  ext ω ω'
  rw [LC.lift_apply, LC.markSignAt, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h1 : ω.1 = ω'.1
  · by_cases h2 : ω.2.1 = ω'.2.1
    · by_cases h3 : ω.2.2 = ω'.2.2
      · have hω : ω = ω' := Prod.ext h1 (Prod.ext h2 h3)
        rw [if_pos h1, if_pos (Prod.ext h2 h3), if_pos hω, h3]
        rfl
      · have hω : ω ≠ ω' := fun heq => h3 (by rw [heq])
        have hp : (ω.2.1, ω.2.2) ≠ (ω'.2.1, ω'.2.2) := fun heq => h3 (congrArg Prod.snd heq)
        simp [h1, hp, hω]
    · have hω : ω ≠ ω' := fun heq => h2 (by rw [heq])
      have hp : (ω.2.1, ω.2.2) ≠ (ω'.2.1, ω'.2.2) := fun heq => h2 (congrArg Prod.fst heq)
      simp [h1, hp, hω]
  · have hω : ω ≠ ω' := fun heq => h1 (by rw [heq])
    simp [h1, hω]

private theorem outRegs_op1_ref_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 .ref A x y =
      if x.1 = y.1 ∧ x.2.2 = y.2.2 then
        ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2)))) x.2.1 y.2.1
      else 0 := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_ref,
    LC.refDataLens, TC.Lens.op_snd, TC.Lens.op_fst, TC.Lens.op_whole,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.2 = y.2.2 <;> simp [h1, h2, Matrix.one_apply]

private theorem outRegs_op1_out_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 .out A x y =
      if x.2 = y.2 then (LC.outDataLens (Junk := P.Junk) S).op A x.1 y.1 else 0 := by
  rw [LC.outRegs, TC.Regs.cfg_op1_out, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : x.2 = y.2 <;> simp [h]

private theorem outRegs_op1_slotIn_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 (.slotIn s) A x y =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).op A x.2.2 y.2.2
      else 0 := by
  have hne : (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotIn,
    TC.slotInLens, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.1 = y.2.1 <;> simp [h1, h2, Matrix.one_apply]

private theorem outRegs_op1_slotOut_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 (.slotOut s) A x y =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).op A x.2.2 y.2.2
      else 0 := by
  have hne : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotOut,
    TC.slotOutLens, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.1 = y.2.1 <;> simp [h1, h2, Matrix.one_apply]

private theorem markSignAt_apply_eq_of_get_inField {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).op1 (.slotIn s) A) := by
  rw [Commute, SemiconjBy, markSignAt_eq_diagonal]
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, outRegs_op1_slotIn_apply]
  by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
  · rw [if_pos h1, TC.Lens.op_apply]
    cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω.2.2 ω'.2.2 with
    | none => simp
    | some p =>
      simp only [TC.Lens.link, TC.Lens.pi] at hl
      cases hx : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) <;>
        cases hy : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) <;>
        simp only [hx, hy] at hl
      · exact absurd hl (by simp)
      · exact absurd hl (by simp)
      · exact absurd hl (by simp)
      · split_ifs at hl with hset
        have hys := congrFun hset s; simp only [Function.update_self] at hys; rw [← hys]
        cases hxj : ω.2.2 s with
        | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField] at hx
        | some xx => cases xx with
          | inl ll =>
            cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField] at hx ⊢
            exact mul_comm _ _
          | inr ll =>
            cases ll <;> simp [TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
  · simp [h1]

private theorem markSignAt_commute_op1_slotOut {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).op1 (.slotOut s) A) := by
  rw [Commute, SemiconjBy, markSignAt_eq_diagonal]
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, outRegs_op1_slotOut_apply]
  by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
  · rw [if_pos h1, TC.Lens.op_apply]
    cases hl : (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω.2.2 ω'.2.2 with
    | none => simp
    | some p =>
      simp only [TC.Lens.link, TC.Lens.pi] at hl
      cases hx : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) <;>
        cases hy : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) <;>
        simp only [hx, hy] at hl
      · exact absurd hl (by simp)
      · exact absurd hl (by simp)
      · exact absurd hl (by simp)
      · split_ifs at hl with hset
        have hys := congrFun hset s; simp only [Function.update_self] at hys; rw [← hys]
        cases hxj : ω.2.2 s with
        | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField] at hx
        | some xx => cases xx with
          | inl ll =>
            cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hx ⊢
            exact mul_comm _ _
          | inr ll =>
            cases ll <;> simp [TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
  · simp [h1]

private theorem markSignAt_commute_op1_ref {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).op1 .ref A) := by
  rw [Commute, SemiconjBy, markSignAt_eq_diagonal]
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, outRegs_op1_ref_apply]
  by_cases h : ω.1 = ω'.1 ∧ ω.2.2 = ω'.2.2
  · rw [h.2]; exact mul_comm _ _
  · simp [h]

private theorem markSignAt_commute_op1_out {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).op1 .out A) := by
  rw [Commute, SemiconjBy, markSignAt_eq_diagonal]
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, outRegs_op1_out_apply]
  by_cases h : ω.2 = ω'.2
  · rw [h]; exact mul_comm _ _
  · simp [h]

private theorem markSignAt_commute_bellExtract {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (Dmat : CMatrix (TC.Dat k)) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      (bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) Dmat) := by
  have h1 : Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun Q _ => ?_) _
    exact (markSignAt_commute_op1_ref P S s _).mul_right (markSignAt_apply_eq_of_get_inField P S s _)
  have h2 : Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun Q _ => ?_) _
    exact (markSignAt_commute_op1_out P S s _).mul_right (markSignAt_commute_op1_slotOut P S s _)
  exact (h1.mul_right h2).mul_right (markSignAt_apply_eq_of_get_inField P S s Dmat)

private theorem markSignAt_mul_op1_slotIn_one {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (s : Fin P.L) :
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) * (LC.outRegs P S).op1 (.slotIn s) 1 =
      LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) := by
  rw [markSignAt_eq_diagonal]
  ext ω ω'
  rw [Matrix.diagonal_mul, outRegs_op1_slotIn_apply, Matrix.diagonal_apply]
  cases h : ω.2.2 s with
  | none => simp
  | some x =>
    cases x with
    | inl l =>
      cases l with
      | mark f u v =>
        by_cases hω : ω = ω'
        · subst hω
          have hget : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).get ω.2.2 = some u := by
            simp [TC.Lens.pi, h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
          have hset : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).set ω.2.2 u = ω.2.2 := funext fun j => by
            by_cases hj : j = s
            · subst hj; simp [TC.Lens.pi, h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
            · simp [TC.Lens.pi, Function.update_of_ne hj]
          simp [TC.Lens.op_apply, TC.Lens.link_of_get hget hget, hset]
        · rw [if_neg hω]
          by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
          · rw [if_pos h1, TC.Lens.op_apply]
            cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω.2.2 ω'.2.2 with
            | none => simp
            | some p =>
              simp only [TC.Lens.link, TC.Lens.pi] at hl
              have hget1 : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) = some u := by
                simp [h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
              cases hget2 : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) with
              | none => simp [hget1, hget2] at hl
              | some u' =>
                simp only [hget1, hget2] at hl
                have hset : Function.update ω.2.2 s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).set (ω.2.2 s) u') = ω'.2.2 := by
                  by_contra hne'; simp [hne'] at hl
                have hu : u ≠ u' := fun heq => by
                  subst heq
                  have hself : Function.update ω.2.2 s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).set (ω.2.2 s) u) = ω.2.2 := funext fun j => by
                    by_cases hj : j = s
                    · subst hj; simp [h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
                    · simp [Function.update_of_ne hj]
                  exact hω (Prod.ext h1.1 (Prod.ext h1.2 (hself.symm.trans hset)))
                simp only [hset, ↓reduceIte, Option.some.injEq] at hl
                simp only [Option.elim_some, ← hl, Matrix.one_apply_ne hu, mul_zero]
          · simp [h1]
      | _ => simp
    | inr _ => simp

private theorem markSignAt_mulVec_eq_zero_of_not_mem {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {M : Finset (Fin P.L)}
    {s : Fin P.L} (hs : s ∉ M)
    {z : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hz : ∀ ω, markSet ω.2.2 ≠ M → z ω = 0) :
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *ᵥ z = 0 := by
  rw [markSignAt_eq_diagonal]
  funext ω
  rw [Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases hω : markSet ω.2.2 = M
  · have hnm : isMarkRegA (ω.2.2 s) = false := by
      have : s ∉ markSet ω.2.2 := by rwa [hω]
      simp only [markSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at this
      exact this
    cases hc : ω.2.2 s with
    | none => simp
    | some x =>
      cases x with
      | inl l =>
        cases l with
        | mark _ _ _ => simp [hc, isMarkRegA, LC.Lab2.isMark] at hnm
        | _ => simp
      | inr _ => simp
  · rw [hz ω hω, mul_zero]

private theorem bellExtract_preserves_sector {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {M : Finset (Fin P.L)} (s : Fin P.L) (Dmat : CMatrix (TC.Dat k))
    {u : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hu : ∀ ω, markSet ω.2.2 ≠ M → u ω = 0) :
    ∀ ω, markSet ω.2.2 ≠ M →
      (bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) Dmat *ᵥ u) ω = 0 := by
  have hcard : ∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)),
      a = .ref ∨ a = .out ∨ a = .slotIn s ∨ a = .slotOut s →
      ∀ x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
      (LC.outRegs P S).op1 a A x y ≠ 0 → markSet x.2.2 = markSet y.2.2 := by
    intro a A ha x y hxy
    rcases ha with rfl | rfl | rfl | rfl
    · rw [outRegs_op1_ref_apply] at hxy
      by_cases h : x.1 = y.1 ∧ x.2.2 = y.2.2
      · rw [h.2]
      · simp [h] at hxy
    · rw [outRegs_op1_out_apply] at hxy
      by_cases h : x.2 = y.2
      · rw [h]
      · simp [h] at hxy
    · rw [outRegs_op1_slotIn_apply] at hxy
      by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
      · rw [if_pos h, TC.Lens.op_apply] at hxy
        cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link x.2.2 y.2.2 with
        | none => simp [hl] at hxy
        | some p =>
          unfold markSet; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [TC.Lens.link, TC.Lens.pi] at hl
          cases hx : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (x.2.2 s) <;>
            cases hy : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (y.2.2 s) <;>
            simp only [hx, hy] at hl
          · exact absurd hl (by simp)
          · exact absurd hl (by simp)
          · exact absurd hl (by simp)
          · split_ifs at hl with hset
            by_cases hjs : j = s
            · subst hjs
              have hys := congrFun hset j; simp only [Function.update_self] at hys; rw [← hys]
              cases hxj : x.2.2 j with
              | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField] at hx
              | some xx => cases xx with
                | inl ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, isMarkRegA, LC.Lab2.isMark] at hx ⊢
                | inr ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, isMarkRegA] at hx ⊢
            · have := congrFun hset j; simp only [Function.update_of_ne hjs] at this; rw [this]
      · simp [h] at hxy
    · rw [outRegs_op1_slotOut_apply] at hxy
      by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
      · rw [if_pos h, TC.Lens.op_apply] at hxy
        cases hl : (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link x.2.2 y.2.2 with
        | none => simp [hl] at hxy
        | some p =>
          unfold markSet; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [TC.Lens.link, TC.Lens.pi] at hl
          cases hx : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (x.2.2 s) <;>
            cases hy : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (y.2.2 s) <;>
            simp only [hx, hy] at hl
          · exact absurd hl (by simp)
          · exact absurd hl (by simp)
          · exact absurd hl (by simp)
          · split_ifs at hl with hset
            by_cases hjs : j = s
            · subst hjs
              have hys := congrFun hset j; simp only [Function.update_self] at hys; rw [← hys]
              cases hxj : x.2.2 j with
              | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField] at hx
              | some xx => cases xx with
                | inl ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, isMarkRegA, LC.Lab2.isMark] at hx ⊢
                | inr ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, isMarkRegA] at hx ⊢
            · have := congrFun hset j; simp only [Function.update_of_ne hjs] at this; rw [this]
      · simp [h] at hxy
  have hmul_keep : ∀ (P₁ P₂ : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
      (∀ x y, P₁ x y ≠ 0 → markSet x.2.2 = markSet y.2.2) →
      (∀ x y, P₂ x y ≠ 0 → markSet x.2.2 = markSet y.2.2) →
      ∀ x y, (P₁ * P₂) x y ≠ 0 → markSet x.2.2 = markSet y.2.2 := by
    intro P₁ P₂ h1 h2 x y hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (h1 x m (left_ne_zero_of_mul hm)).trans (h2 m y (right_ne_zero_of_mul hm))
  have hbell_keep : ∀ (a b : TC.Addr P.L), a ≠ b →
      (a = .ref ∨ a = .out ∨ a = .slotIn s ∨ a = .slotOut s) →
      (b = .ref ∨ b = .out ∨ b = .slotIn s ∨ b = .slotOut s) →
      ∀ x y, (LC.outRegs P S).bellAt a b x y ≠ 0 → markSet x.2.2 = markSet y.2.2 := by
    intro a b hab ha hb x y hne
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli hab, Matrix.smul_apply, Matrix.sum_apply] at hne
    obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hne)
    exact hmul_keep _ _ (hcard a _ ha) (hcard b _ hb) x y hQ
  have hkeep : ∀ ω₁ ω₂ : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
      bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) Dmat ω₁ ω₂ ≠ 0 →
        markSet ω₁.2.2 = markSet ω₂.2.2 :=
    hmul_keep _ _ (hmul_keep _ _ (hbell_keep .ref (.slotIn s) (by simp) (by simp) (by simp))
      (hbell_keep .out (.slotOut s) (by simp) (by simp) (by simp)))
      (hcard (.slotIn s) _ (by simp))
  intro ω hω
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun ω₂ _ => ?_
  by_cases h0 : bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) Dmat ω ω₂ = 0
  · rw [h0, zero_mul]
  · rw [hu ω₂ (by rwa [← hkeep ω ω₂ h0]), mul_zero]

private theorem normSq_markSignAt_mulVec_eq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {M : Finset (Fin P.L)}
    {s : Fin P.L} (hs : s ∈ M)
    {z : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hz : ∀ ω, markSet ω.2.2 ≠ M → z ω = 0) :
    ∑ ω, ‖(LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *ᵥ z) ω‖ ^ 2 = ∑ ω, ‖z ω‖ ^ 2 := by
  rw [markSignAt_eq_diagonal]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.mulVec_diagonal]
  by_cases hω : markSet ω.2.2 = M
  · have hm : isMarkRegA (ω.2.2 s) = true := by
      have : s ∈ markSet ω.2.2 := by rwa [hω]
      exact (Finset.mem_filter.1 this).2
    cases hc : ω.2.2 s with
    | none => simp [hc, isMarkRegA] at hm
    | some x =>
      cases x with
      | inl l =>
        cases l with
        | mark f _ _ =>
          have hnorm : ‖(LC.flowSign f : ℂ)‖ = 1 := by
            rw [Complex.norm_real]; fin_cases f <;> simp [LC.flowSign]
          rw [norm_mul, hnorm, one_mul]
        | _ => simp [hc, isMarkRegA, LC.Lab2.isMark] at hm
      | inr _ => simp [hc, isMarkRegA] at hm
  · simp [hz ω hω]

private theorem markSignAt_preserves_sector {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {M : Finset (Fin P.L)}
    (s : Fin P.L) {z : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hz : ∀ ω, markSet ω.2.2 ≠ M → z ω = 0) :
    ∀ ω, markSet ω.2.2 ≠ M → (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *ᵥ z) ω = 0 := by
  intro ω hω
  rw [markSignAt_eq_diagonal, Matrix.mulVec_diagonal, hz ω hω, mul_zero]

private theorem norm_markSignAt_le_one {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L) :
    ‖LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)‖ ≤ 1 := by
  rw [markSignAt_eq_diagonal, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanLin
      (Matrix.diagonal fun ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        match ω.2.2 s with | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0) v‖ ^ 2 ≤
      ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ω _ => ?_
    change ‖(Matrix.diagonal _ *ᵥ v.ofLp) ω‖ ^ 2 ≤ ‖v.ofLp ω‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    have hc : ‖match ω.2.2 s with | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0‖ ^ 2 ≤ 1 := by
      cases ω.2.2 s with
      | none => simp
      | some x =>
        cases x with
        | inl l =>
          cases l with
          | mark f _ _ => rw [Complex.norm_real]; fin_cases f <;> simp [LC.flowSign]
          | _ => simp
        | inr _ => simp
    nlinarith [sq_nonneg ‖v.ofLp ω‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem sum_normSq_le_opNorm_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (v : α → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  let vp : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have h : ‖Matrix.toEuclideanLin A vp‖ ≤ ‖A‖ * ‖vp‖ := by
    have h1 := (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm vp
    exact h1.trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_def A).symm.le (norm_nonneg vp))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa [vp, Matrix.toLpLin_apply] using hsq

private theorem norm_sum_inner_mul_le {ι α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset ι) (u v : ι → α → ℂ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
    (hu : ∑ s ∈ M, ∑ i, ‖u s i‖ ^ 2 ≤ B₁) (hv : ∑ s ∈ M, ∑ i, ‖v s i‖ ^ 2 ≤ B₂) :
    ‖∑ s ∈ M, star (u s) ⬝ᵥ v s‖ ≤ Real.sqrt (B₁ * B₂) := by
  have hterm : ∀ s ∈ M, ‖star (u s) ⬝ᵥ v s‖ ≤
      Real.sqrt (∑ i, ‖u s i‖ ^ 2) * Real.sqrt (∑ i, ‖v s i‖ ^ 2) := by
    intro s _
    have h1 : ‖star (u s) ⬝ᵥ v s‖ ≤ ∑ i, ‖u s i‖ * ‖v s i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simp
    have h2 : (∑ i, ‖u s i‖ * ‖v s i‖) ^ 2 ≤ (∑ i, ‖u s i‖ ^ 2) * (∑ i, ‖v s i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u s i‖) (fun i => ‖v s i‖)
    calc ‖star (u s) ⬝ᵥ v s‖
        ≤ ∑ i, ‖u s i‖ * ‖v s i‖ := h1
      _ = Real.sqrt ((∑ i, ‖u s i‖ * ‖v s i‖) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity)).symm
      _ ≤ Real.sqrt ((∑ i, ‖u s i‖ ^ 2) * (∑ i, ‖v s i‖ ^ 2)) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (∑ i, ‖u s i‖ ^ 2) * Real.sqrt (∑ i, ‖v s i‖ ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  calc ‖∑ s ∈ M, star (u s) ⬝ᵥ v s‖
      ≤ ∑ s ∈ M, ‖star (u s) ⬝ᵥ v s‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ M, Real.sqrt (∑ i, ‖u s i‖ ^ 2) * Real.sqrt (∑ i, ‖v s i‖ ^ 2) :=
          Finset.sum_le_sum hterm
    _ ≤ Real.sqrt (∑ s ∈ M, (Real.sqrt (∑ i, ‖u s i‖ ^ 2)) ^ 2) *
          Real.sqrt (∑ s ∈ M, (Real.sqrt (∑ i, ‖v s i‖ ^ 2)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt M _ _
    _ = Real.sqrt (∑ s ∈ M, ∑ i, ‖u s i‖ ^ 2) *
          Real.sqrt (∑ s ∈ M, ∑ i, ‖v s i‖ ^ 2) := by
          simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ Real.sqrt B₁ * Real.sqrt B₂ :=
          mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (B₁ * B₂) := (Real.sqrt_mul hB₁ B₂).symm

private theorem sum_normSq_mulVec_stack_le {ι α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset ι) (X : ι → CMatrix α) (v : α → ℂ) {R : ℝ}
    (hR : ‖∑ s ∈ M, (X s)ᴴ * X s‖ ≤ R) :
    ∑ s ∈ M, ∑ i, ‖(X s *ᵥ v) i‖ ^ 2 ≤ R * ∑ i, ‖v i‖ ^ 2 := by
  have heq : ∑ s ∈ M, ∑ i, ‖(X s *ᵥ v) i‖ ^ 2 =
      (star v ⬝ᵥ ((∑ s ∈ M, (X s)ᴴ * X s) *ᵥ v)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      star_dotProduct_self_eq, Complex.ofReal_re]
  rw [heq]
  set T := ∑ s ∈ M, (X s)ᴴ * X s
  have h1 : (star v ⬝ᵥ (T *ᵥ v)).re ≤ ‖star v ⬝ᵥ (T *ᵥ v)‖ := Complex.re_le_norm _
  have h2 : ‖star v ⬝ᵥ (T *ᵥ v)‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(T *ᵥ v) i‖ ^ 2) := by
    have := norm_sum_inner_mul_le ({()} : Finset Unit) (fun _ => v) (fun _ => T *ᵥ v)
      (B₁ := ∑ i, ‖v i‖ ^ 2) (B₂ := ∑ i, ‖(T *ᵥ v) i‖ ^ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by simp) (by simp)
    simpa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
  have h3 : Real.sqrt (∑ i, ‖(T *ᵥ v) i‖ ^ 2) ≤ ‖T‖ * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    calc Real.sqrt (∑ i, ‖(T *ᵥ v) i‖ ^ 2)
        ≤ Real.sqrt (‖T‖ ^ 2 * ∑ i, ‖v i‖ ^ 2) := Real.sqrt_le_sqrt (sum_normSq_le_opNorm_mul T v)
      _ = ‖T‖ * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc (star v ⬝ᵥ (T *ᵥ v)).re
      ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * (‖T‖ * Real.sqrt (∑ i, ‖v i‖ ^ 2)) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)))
    _ = ‖T‖ * ∑ i, ‖v i‖ ^ 2 := by
          rw [mul_left_comm, ← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ R * ∑ i, ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem bellExtract_conjTranspose_mul_self {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) {Dmat : CMatrix (TC.Dat k)} (hD : Dmat.IsHermitian) :
    (bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) Dmat)ᴴ *
        bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) Dmat =
      (LC.outRegs P S).op1 (.slotIn s) Dmat * (LC.outRegs P S).bellAt .ref (.slotIn s) *
        (LC.outRegs P S).op1 (.slotIn s) Dmat * (LC.outRegs P S).bellAt .out (.slotOut s) := by
  set ℛ := LC.outRegs P S
  have hc1 : Commute (ℛ.bellAt .out (.slotOut s)) (ℛ.bellAt .ref (.slotIn s)) :=
    (ℛ.op2_commute_of_disjoint (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _ _).symm
  have hc2 : Commute (ℛ.bellAt .out (.slotOut s)) (ℛ.op1 (.slotIn s) Dmat) :=
    (ℛ.op1_op2_commute (by simp) (by simp) (by simp) _ _).symm
  rw [conjTranspose_bellExtract ℛ (by simp) (by simp), bellExtract, hD.eq]
  calc ℛ.op1 (.slotIn s) Dmat * ℛ.bellAt .out (.slotOut s) * ℛ.bellAt .ref (.slotIn s) *
        (ℛ.bellAt .ref (.slotIn s) * ℛ.bellAt .out (.slotOut s) * ℛ.op1 (.slotIn s) Dmat)
      = ℛ.op1 (.slotIn s) Dmat * ℛ.bellAt .out (.slotOut s) *
        (ℛ.bellAt .ref (.slotIn s) * ℛ.bellAt .ref (.slotIn s)) *
        ℛ.bellAt .out (.slotOut s) * ℛ.op1 (.slotIn s) Dmat := by simp only [Matrix.mul_assoc]
    _ = ℛ.op1 (.slotIn s) Dmat * (ℛ.bellAt .out (.slotOut s) * ℛ.bellAt .ref (.slotIn s)) *
        ℛ.bellAt .out (.slotOut s) * ℛ.op1 (.slotIn s) Dmat := by
          rw [ℛ.bellAt_mul_self (by simp)]; simp only [Matrix.mul_assoc]
    _ = ℛ.op1 (.slotIn s) Dmat * ℛ.bellAt .ref (.slotIn s) *
        (ℛ.bellAt .out (.slotOut s) * ℛ.bellAt .out (.slotOut s)) * ℛ.op1 (.slotIn s) Dmat := by
          rw [hc1.eq]; simp only [Matrix.mul_assoc]
    _ = ℛ.op1 (.slotIn s) Dmat * ℛ.bellAt .ref (.slotIn s) *
        (ℛ.bellAt .out (.slotOut s) * ℛ.op1 (.slotIn s) Dmat) := by
          rw [ℛ.bellAt_mul_self (by simp)]; simp only [Matrix.mul_assoc]
    _ = ℛ.op1 (.slotIn s) Dmat * ℛ.bellAt .ref (.slotIn s) *
        ℛ.op1 (.slotIn s) Dmat * ℛ.bellAt .out (.slotOut s) := by
          rw [hc2.eq]; simp only [Matrix.mul_assoc]

private theorem norm_dotProduct_mulVec_le_of_sq {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) {u v : α → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∑ i, ‖u i‖ ^ 2 ≤ B) (hv : ∑ i, ‖v i‖ ^ 2 ≤ B) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ ‖A‖ * B := by
  have h1 := norm_sum_inner_mul_le ({()} : Finset Unit) (fun _ => u) (fun _ => A *ᵥ v)
    (B₁ := B) (B₂ := ‖A‖ ^ 2 * B) hB (mul_nonneg (sq_nonneg _) hB)
    (by simpa using hu)
    (by simpa using (sum_normSq_le_opNorm_mul A v).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
  have h2 : Real.sqrt (B * (‖A‖ ^ 2 * B)) = ‖A‖ * B := by
    rw [show B * (‖A‖ ^ 2 * B) = (‖A‖ * B) ^ 2 by ring, Real.sqrt_sq (mul_nonneg (norm_nonneg _) hB)]
  simpa [h2] using h1

private theorem markUnweighted_sub_weighted_eq_on_sector {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des)
    (s : Fin P.L) :
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
        (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
          (LC.outRegs P S).bellAt .out (.slotOut s)) -
      LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
        (Ji (LC.outRegs P S) des P.pattern a s r .ref *
          (LC.outRegs P S).bellAt .out (.slotOut s)) =
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
        ((bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s)
            (markDiff des P.pattern a s r))ᴴ *
          bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) 1) +
      LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
        ((bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) 1)ᴴ *
          bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s)
            (markDiff des P.pattern a s r)) -
      LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
        ((bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s)
            (markDiff des P.pattern a s r))ᴴ *
          bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s)
            (markDiff des P.pattern a s r)) +
      (4 ^ k : ℂ)⁻¹ •
        (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
          ((LC.outRegs P S).op1 (.slotIn s)
              ((ci des P.pattern a s r : ℂ) •
                (Cu des P.pattern a s r * Cu des P.pattern a s r) - 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s))) := by
  let σ := LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)
  let C := Cu des P.pattern a s r
  let c := ci des P.pattern a s r
  let sqc := Real.sqrt c
  let X := bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) 1
  let Y := bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) ((sqc : ℂ) • C)
  let Z := bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s)
    (markDiff des P.pattern a s r)
  change σ * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
        (LC.outRegs P S).bellAt .out (.slotOut s)) -
      σ * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
        (LC.outRegs P S).bellAt .out (.slotOut s)) =
    σ * (Zᴴ * X) + σ * (Xᴴ * Z) - σ * (Zᴴ * Z) +
      (4 ^ k : ℂ)⁻¹ • (σ * ((LC.outRegs P S).op1 (.slotIn s) ((c : ℂ) • (C * C) - 1) *
        (LC.outRegs P S).bellAt .out (.slotOut s)))
  have hc0 : 0 ≤ c := ci_nonneg des P.pattern a s r
  have hsqc_mul : (sqc : ℂ) * (sqc : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc0]
  have hZ_eq : Z = X - Y := by
    change bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) (1 - (sqc : ℂ) • C) = _
    simp only [X, Y, bellExtract, TC.Regs.op1_sub, Matrix.mul_sub]
  have hXhX : Xᴴ * X = (LC.outRegs P S).bellAt .ref (.slotIn s) *
      (LC.outRegs P S).bellAt .out (.slotOut s) := by
    have h := bellExtract_conjTranspose_mul_self P S s (Dmat := 1) Matrix.isHermitian_one
    have h1 : (LC.outRegs P S).op1 (.slotIn s) 1 * (LC.outRegs P S).bellAt .ref (.slotIn s) =
        (LC.outRegs P S).bellAt .ref (.slotIn s) := by
      rw [TC.Regs.bellAt, (LC.outRegs P S).op1_mul_op2_right (by simp), Matrix.one_kronecker_one,
        Matrix.one_mul]
    have h2 : (LC.outRegs P S).bellAt .ref (.slotIn s) * (LC.outRegs P S).op1 (.slotIn s) 1 =
        (LC.outRegs P S).bellAt .ref (.slotIn s) := by
      rw [TC.Regs.bellAt, (LC.outRegs P S).op2_mul_op1_right (by simp), Matrix.one_kronecker_one,
        Matrix.mul_one]
    rw [h1, h2] at h
    exact h
  have hYhY : Yᴴ * Y = (c : ℂ) • ((LC.outRegs P S).op1 (.slotIn s) C *
      (LC.outRegs P S).bellAt .ref (.slotIn s) * (LC.outRegs P S).op1 (.slotIn s) C) *
      (LC.outRegs P S).bellAt .out (.slotOut s) := by
    have hH : ((sqc : ℂ) • C).IsHermitian := by
      show ((sqc : ℂ) • C)ᴴ = (sqc : ℂ) • C
      rw [Matrix.conjTranspose_smul, (Cu_posDef des P.pattern a s r).isHermitian.eq,
        Complex.star_def, Complex.conj_ofReal]
    have h := bellExtract_conjTranspose_mul_self P S s hH
    change (bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) ((sqc : ℂ) • C))ᴴ *
        bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) ((sqc : ℂ) • C) = _
    rw [h]
    simp only [(LC.outRegs P S).op1_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqc_mul]
  have hdiff_bell : Xᴴ * X - Yᴴ * Y = Zᴴ * X + Xᴴ * Z - Zᴴ * Z := by
    have hY_eq : Y = X - Z := by rw [hZ_eq]; abel
    rw [hY_eq, Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub]
    abel
  have hJi : Ji (LC.outRegs P S) des P.pattern a s r .ref =
      (c : ℂ) • ((LC.outRegs P S).op1 (.slotIn s) C * (LC.outRegs P S).bellAt .ref (.slotIn s) *
        (LC.outRegs P S).op1 (.slotIn s) C) -
        (4 ^ k : ℂ)⁻¹ • (LC.outRegs P S).op1 (.slotIn s) ((c : ℂ) • (C * C)) := by
    rw [Ji, sampleJ_eq_of_present (LC.outRegs P S) (by simp) (outRegs_op1_ref_one P S) C]
    simp only [c, ci, C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← TC.Regs.op1_mul, smul_sub, TC.Regs.op1_smul]
    rw [smul_comm]
  have hpres : σ * (LC.outRegs P S).op1 (.slotIn s) 1 = σ := markSignAt_mul_op1_slotIn_one P S s
  have hsub_id : σ * ((LC.outRegs P S).op1 (.slotIn s) ((c : ℂ) • (C * C)) *
        (LC.outRegs P S).bellAt .out (.slotOut s)) -
      σ * ((LC.outRegs P S).bellAt .out (.slotOut s)) =
      σ * ((LC.outRegs P S).op1 (.slotIn s) ((c : ℂ) • (C * C) - 1) *
        (LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [TC.Regs.op1_sub, Matrix.sub_mul, Matrix.mul_sub]
    congr 1
    rw [← Matrix.mul_assoc, hpres]
  have hYhY' : (c : ℂ) • ((LC.outRegs P S).op1 (.slotIn s) C *
      (LC.outRegs P S).bellAt .ref (.slotIn s) * (LC.outRegs P S).op1 (.slotIn s) C *
      (LC.outRegs P S).bellAt .out (.slotOut s)) = Yᴴ * Y := by
    rw [hYhY, Matrix.smul_mul]
  rw [hJi]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [← hXhX]
  rw [show (c : ℂ) • (σ * ((LC.outRegs P S).op1 (.slotIn s) C *
      (LC.outRegs P S).bellAt .ref (.slotIn s) * (LC.outRegs P S).op1 (.slotIn s) C *
      (LC.outRegs P S).bellAt .out (.slotOut s))) = σ * (Yᴴ * Y) by rw [← Matrix.mul_smul, hYhY']]
  have hstep' : σ * (Xᴴ * X) - (4 ^ k : ℂ)⁻¹ • (σ * (LC.outRegs P S).bellAt .out (.slotOut s)) -
      (σ * (Yᴴ * Y) - (4 ^ k : ℂ)⁻¹ • (σ * ((LC.outRegs P S).op1 (.slotIn s) ((c : ℂ) • (C * C)) *
        (LC.outRegs P S).bellAt .out (.slotOut s)))) =
      σ * (Xᴴ * X - Yᴴ * Y) +
        (4 ^ k : ℂ)⁻¹ • (σ * ((LC.outRegs P S).op1 (.slotIn s) ((c : ℂ) • (C * C)) *
            (LC.outRegs P S).bellAt .out (.slotOut s)) -
          σ * (LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [Matrix.mul_sub, smul_sub]; abel
  rw [hstep', hdiff_bell, hsub_id, Matrix.mul_sub, Matrix.mul_add]

end LAppMarkScoreAAux

/-- **Single-sample, fixed-mark-set difference bound** (`[H17]` (1), (2), (4)): for a fixed sample
`r`, a mark set `M ⊆ markSlotsA P`, any `α ≥ 0` bounding `av((I - √c_s C_s^u)(I - √c_s C_s^u)ᴴ)` on
`M`, and vectors `z, z'` supported on the mark-set sector `M` with `‖z'‖² ≤ ‖z‖²`, replacing
`Φ_{R u_s} - I/N` by `J_s(R)(r)` changes `⟨z', · z⟩` by at most
`(2 √((1 + |M|/N)(α + 25 |M|/N)) + α + 38 |M|/N) ‖z‖²`. -/
theorem mark_diff_on_sector_le (des : Design (TC.Dat k)) {a lam α : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (hα0 : 0 ≤ α)
    (r : SampleSeq P.L des) (M : Finset (Fin P.L)) (hM : M ⊆ markSlotsA P)
    (hα : ∀ s ∈ M,
      (avg (markDiff des P.pattern a s r * (markDiff des P.pattern a s r)ᴴ)).re ≤ α)
    (z z' : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hz : ∀ ω, markSet ω.2.2 ≠ M → z ω = 0)
    (hz' : ∀ ω, markSet ω.2.2 ≠ M → z' ω = 0)
    (hnorm : ∑ ω, ‖z' ω‖ ^ 2 ≤ ∑ ω, ‖z ω‖ ^ 2) :
    ‖star z' ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des a r) *ᵥ z)‖ ≤
      (2 * Real.sqrt ((1 + (M.card : ℝ) / (4 : ℝ) ^ k) *
            (α + 25 * (M.card : ℝ) / (4 : ℝ) ^ k)) +
          (α + 38 * (M.card : ℝ) / (4 : ℝ) ^ k)) *
        ∑ ω, ‖z ω‖ ^ 2 := by
  let σ : Fin P.L → CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    fun s => LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)
  let X : Fin P.L → CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    fun s => bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s) 1
  let Z : Fin P.L → CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    fun s => bellExtract (LC.outRegs P S) .ref .out (.slotIn s) (.slotOut s)
      (markDiff des P.pattern a s r)
  let E : Fin P.L → CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    fun s => (LC.outRegs P S).op1 (.slotIn s) ((ci des P.pattern a s r : ℂ) •
      (Cu des P.pattern a s r * Cu des P.pattern a s r) - 1) *
        (LC.outRegs P S).bellAt .out (.slotOut s)
  have hsum_eq : (markUnweightedSum P S - weightedMarkSum P S des a r) *ᵥ z =
      (∑ s ∈ M, σ s * (Z s)ᴴ * X s) *ᵥ z +
      (∑ s ∈ M, σ s * (X s)ᴴ * Z s) *ᵥ z -
      (∑ s ∈ M, σ s * (Z s)ᴴ * Z s) *ᵥ z +
      (4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * E s) *ᵥ z) := by
    have h1 : (markUnweightedSum P S - weightedMarkSum P S des a r) *ᵥ z =
        ∑ s ∈ M, (σ s * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s)) -
          σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
            (LC.outRegs P S).bellAt .out (.slotOut s))) *ᵥ z := by
      rw [markUnweightedSum, weightedMarkSum, ← Finset.sum_sub_distrib, Matrix.sum_mulVec]
      have hcongr : ∑ s ∈ markSlotsA P,
            (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
              ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
              (LC.outRegs P S).bellAt .out (.slotOut s) -
             LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
              Ji (LC.outRegs P S) des P.pattern a s r .ref *
              (LC.outRegs P S).bellAt .out (.slotOut s)) *ᵥ z =
          ∑ s ∈ markSlotsA P,
            (σ s * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
                (LC.outRegs P S).bellAt .out (.slotOut s)) -
              σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
                (LC.outRegs P S).bellAt .out (.slotOut s))) *ᵥ z :=
        Finset.sum_congr rfl fun s _ => by simp only [σ, Matrix.mul_assoc]
      rw [hcongr]
      symm
      refine Finset.sum_subset hM fun s _ hs => ?_
      have h0 : σ s *ᵥ z = 0 := LAppMarkScoreAAux.markSignAt_mulVec_eq_zero_of_not_mem P hs hz
      have hcB : Commute (σ s) ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
        rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
        exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
          (LAppMarkScoreAAux.markSignAt_commute_op1_ref P S s _).mul_right
            (LAppMarkScoreAAux.markSignAt_apply_eq_of_get_inField P S s _)) _
      have hcF : Commute (σ s) ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
        rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
        exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
          (LAppMarkScoreAAux.markSignAt_commute_op1_out P S s _).mul_right
            (LAppMarkScoreAAux.markSignAt_commute_op1_slotOut P S s _)) _
      have hcJ : Commute (σ s) (Ji (LC.outRegs P S) des P.pattern a s r .ref) := by
        rw [Ji, sampleJ_eq_of_present (LC.outRegs P S) (by simp) (outRegs_op1_ref_one P S)]
        have hcC := LAppMarkScoreAAux.markSignAt_apply_eq_of_get_inField P S s (Cu des P.pattern a s r)
        exact Commute.smul_right
          ((hcC.mul_right (hcB.sub_right (Commute.smul_right (Commute.one_right _) _))).mul_right hcC) _
      have hc_all := ((hcB.sub_right (Commute.smul_right (Commute.one_right _) (4 ^ k : ℂ)⁻¹)).mul_right hcF).sub_right
        (hcJ.mul_right hcF)
      rw [← Matrix.mul_sub, hc_all.eq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [h1]
    have hcongr : ∀ s ∈ M,
        (σ s * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s)) -
          σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
            (LC.outRegs P S).bellAt .out (.slotOut s))) *ᵥ z =
        (σ s * (Z s)ᴴ * X s) *ᵥ z + (σ s * (X s)ᴴ * Z s) *ᵥ z -
          (σ s * (Z s)ᴴ * Z s) *ᵥ z + (4 ^ k : ℂ)⁻¹ • ((σ s * E s) *ᵥ z) := fun s _ => by
      have h := LAppMarkScoreAAux.markUnweighted_sub_weighted_eq_on_sector P S des a r s
      rw [h]
      simp only [σ, X, Z, E, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Matrix.sum_mulVec]
  set fz := ∑ ω, ‖z ω‖ ^ 2
  have hfz : 0 ≤ fz := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set RX := 1 + (M.card : ℝ) / (4 : ℝ) ^ k
  set RZ := α + 25 * (M.card : ℝ) / (4 : ℝ) ^ k
  have hRX0 : 0 ≤ RX := by positivity
  have hRZ0 : 0 ≤ RZ := by positivity
  have hstackX : ‖∑ s ∈ M, (X s)ᴴ * X s‖ ≤ RX := by
    have h := stack_gram P S M
    have heq : ∑ s ∈ M, (X s)ᴴ * X s =
        ∑ s ∈ M, (LC.outRegs P S).bellAt .ref (.slotIn s) * (LC.outRegs P S).bellAt .out (.slotOut s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := LAppMarkScoreAAux.bellExtract_conjTranspose_mul_self P S s (Dmat := 1)
        Matrix.isHermitian_one
      have ha1 : (LC.outRegs P S).op1 (.slotIn s) 1 * (LC.outRegs P S).bellAt .ref (.slotIn s) =
          (LC.outRegs P S).bellAt .ref (.slotIn s) := by
        rw [TC.Regs.bellAt, (LC.outRegs P S).op1_mul_op2_right (by simp),
          Matrix.one_kronecker_one, Matrix.one_mul]
      have ha2 : (LC.outRegs P S).bellAt .ref (.slotIn s) * (LC.outRegs P S).op1 (.slotIn s) 1 =
          (LC.outRegs P S).bellAt .ref (.slotIn s) := by
        rw [TC.Regs.bellAt, (LC.outRegs P S).op2_mul_op1_right (by simp),
          Matrix.one_kronecker_one, Matrix.mul_one]
      simpa [X, ha1, ha2] using h1
    rwa [heq]
  have hstackZ : ‖∑ s ∈ M, (Z s)ᴴ * Z s‖ ≤ RZ := by
    have h := stack_gram_weighted P S M (fun s => markDiff des P.pattern a s r) hα0 hα
      (fun s _ => norm_markDiff_le des P.pattern ha hlam0 hlam hbd s r)
    simpa [Z, RZ, show (M.card : ℝ) * 5 ^ 2 / (4 : ℝ) ^ k = 25 * (M.card : ℝ) / (4 : ℝ) ^ k by ring] using h
  have hσ_herm : ∀ s, (σ s)ᴴ = σ s := fun s => by
    rw [LC.lift_conjTranspose, (LC.markSignAt_isHermitian (LC.Ref k) P.L k s).eq]
  have hsum_X_z : ∑ s ∈ M, ∑ ω, ‖(X s *ᵥ z) ω‖ ^ 2 ≤ RX * fz :=
    LAppMarkScoreAAux.sum_normSq_mulVec_stack_le M X z hstackX
  have hsum_X_z' : ∑ s ∈ M, ∑ ω, ‖(X s *ᵥ z') ω‖ ^ 2 ≤ RX * fz :=
    (LAppMarkScoreAAux.sum_normSq_mulVec_stack_le M X z' hstackX).trans
      (mul_le_mul_of_nonneg_left hnorm hRX0)
  have hsum_Z_z : ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ z) ω‖ ^ 2 ≤ RZ * fz :=
    LAppMarkScoreAAux.sum_normSq_mulVec_stack_le M Z z hstackZ
  have hsum_Z_z' : ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ z') ω‖ ^ 2 ≤ RZ * fz :=
    (LAppMarkScoreAAux.sum_normSq_mulVec_stack_le M Z z' hstackZ).trans
      (mul_le_mul_of_nonneg_left hnorm hRZ0)
  have hsum_Z_σz' : ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ (σ s *ᵥ z')) ω‖ ^ 2 ≤ RZ * fz := by
    have heq : ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ (σ s *ᵥ z')) ω‖ ^ 2 =
        ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ z') ω‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Matrix.mulVec_mulVec, ← (LAppMarkScoreAAux.markSignAt_commute_bellExtract P S s _).eq,
        ← Matrix.mulVec_mulVec]
      exact LAppMarkScoreAAux.normSq_markSignAt_mulVec_eq P hs
        (LAppMarkScoreAAux.bellExtract_preserves_sector P S s _ hz')
    rw [heq]
    exact hsum_Z_z'
  have hsum_Z_σz : ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ (σ s *ᵥ z)) ω‖ ^ 2 ≤ RZ * fz := by
    have heq : ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ (σ s *ᵥ z)) ω‖ ^ 2 =
        ∑ s ∈ M, ∑ ω, ‖(Z s *ᵥ z) ω‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Matrix.mulVec_mulVec, ← (LAppMarkScoreAAux.markSignAt_commute_bellExtract P S s _).eq,
        ← Matrix.mulVec_mulVec]
      exact LAppMarkScoreAAux.normSq_markSignAt_mulVec_eq P hs
        (LAppMarkScoreAAux.bellExtract_preserves_sector P S s _ hz)
    rw [heq]
    exact hsum_Z_z
  have ht1 : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * X s) *ᵥ z)‖ ≤ Real.sqrt (RX * RZ) * fz := by
    have heq : star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * X s) *ᵥ z) =
        ∑ s ∈ M, star (Z s *ᵥ (σ s *ᵥ z')) ⬝ᵥ (X s *ᵥ z) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec,
        show star z' ᵥ* σ s = star (σ s *ᵥ z') by rw [Matrix.star_mulVec, hσ_herm s],
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [heq]
    calc ‖∑ s ∈ M, star (Z s *ᵥ (σ s *ᵥ z')) ⬝ᵥ (X s *ᵥ z)‖
        ≤ Real.sqrt ((RZ * fz) * (RX * fz)) :=
          LAppMarkScoreAAux.norm_sum_inner_mul_le M _ _ (mul_nonneg hRZ0 hfz) (mul_nonneg hRX0 hfz)
            hsum_Z_σz' hsum_X_z
      _ = Real.sqrt (RX * RZ) * fz := by
          rw [show (RZ * fz) * (RX * fz) = (RX * RZ) * fz ^ 2 by ring,
            Real.sqrt_mul (mul_nonneg hRX0 hRZ0), Real.sqrt_sq hfz]
  have ht2 : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (X s)ᴴ * Z s) *ᵥ z)‖ ≤ Real.sqrt (RX * RZ) * fz := by
    have heq : star z' ⬝ᵥ ((∑ s ∈ M, σ s * (X s)ᴴ * Z s) *ᵥ z) =
        ∑ s ∈ M, star (X s *ᵥ z') ⬝ᵥ (Z s *ᵥ (σ s *ᵥ z)) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hc : σ s * (X s)ᴴ = (X s)ᴴ * σ s := by
        have h := congrArg Matrix.conjTranspose
          (LAppMarkScoreAAux.markSignAt_commute_bellExtract P S s 1).eq
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hσ_herm s] at h
        exact h.symm
      rw [hc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        (LAppMarkScoreAAux.markSignAt_commute_bellExtract P S s _).eq,
        Matrix.mulVec_mulVec]
    rw [heq]
    calc ‖∑ s ∈ M, star (X s *ᵥ z') ⬝ᵥ (Z s *ᵥ (σ s *ᵥ z))‖
        ≤ Real.sqrt ((RX * fz) * (RZ * fz)) :=
          LAppMarkScoreAAux.norm_sum_inner_mul_le M _ _ (mul_nonneg hRX0 hfz) (mul_nonneg hRZ0 hfz)
            hsum_X_z' hsum_Z_σz
      _ = Real.sqrt (RX * RZ) * fz := by
          rw [show (RX * fz) * (RZ * fz) = (RX * RZ) * fz ^ 2 by ring,
            Real.sqrt_mul (mul_nonneg hRX0 hRZ0), Real.sqrt_sq hfz]
  have ht3 : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * Z s) *ᵥ z)‖ ≤ RZ * fz := by
    have heq : star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * Z s) *ᵥ z) =
        ∑ s ∈ M, star (Z s *ᵥ (σ s *ᵥ z')) ⬝ᵥ (Z s *ᵥ z) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec,
        show star z' ᵥ* σ s = star (σ s *ᵥ z') by rw [Matrix.star_mulVec, hσ_herm s],
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [heq]
    calc ‖∑ s ∈ M, star (Z s *ᵥ (σ s *ᵥ z')) ⬝ᵥ (Z s *ᵥ z)‖
        ≤ Real.sqrt ((RZ * fz) * (RZ * fz)) :=
          LAppMarkScoreAAux.norm_sum_inner_mul_le M _ _ (mul_nonneg hRZ0 hfz) (mul_nonneg hRZ0 hfz)
            hsum_Z_σz' hsum_Z_z
      _ = RZ * fz := Real.sqrt_mul_self (mul_nonneg hRZ0 hfz)
  have ht4 : ‖star z' ⬝ᵥ ((4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * E s) *ᵥ z))‖ ≤
      13 * (M.card : ℝ) / (4 : ℝ) ^ k * fz := by
    rw [dotProduct_smul, norm_smul, show ‖(4 ^ k : ℂ)⁻¹‖ = ((4 : ℝ) ^ k)⁻¹ by simp [norm_inv, norm_pow]]
    have hE : ∀ s ∈ M, ‖σ s * E s‖ ≤ 13 := by
      intro s _
      have hc3 : ci des P.pattern a s r ≤ 3 := c_le des P.pattern a ha hlam0 hlam hbd s r
      have hc0 : 0 ≤ ci des P.pattern a s r := ci_nonneg des P.pattern a s r
      have hCu : ‖Cu des P.pattern a s r‖ ≤ 2 := norm_Cu_le des P.pattern a s r
      have hmat : ‖(ci des P.pattern a s r : ℂ) •
          (Cu des P.pattern a s r * Cu des P.pattern a s r) - 1‖ ≤ 13 := by
        calc ‖(ci des P.pattern a s r : ℂ) •
                (Cu des P.pattern a s r * Cu des P.pattern a s r) - 1‖
            ≤ ‖(ci des P.pattern a s r : ℂ) •
                (Cu des P.pattern a s r * Cu des P.pattern a s r)‖ + ‖(1 : CMatrix (TC.Dat k))‖ :=
              norm_sub_le _ _
          _ ≤ ci des P.pattern a s r * (‖Cu des P.pattern a s r‖ * ‖Cu des P.pattern a s r‖) + 1 := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
              exact add_le_add (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc0) TC.norm_one_le
          _ ≤ 13 := by nlinarith [norm_nonneg (Cu des P.pattern a s r)]
      calc ‖σ s * E s‖
          ≤ ‖σ s‖ * ‖E s‖ := norm_mul_le _ _
        _ ≤ 1 * (‖(LC.outRegs P S).op1 (.slotIn s) _‖ * ‖(LC.outRegs P S).bellAt .out (.slotOut s)‖) :=
            mul_le_mul (LAppMarkScoreAAux.norm_markSignAt_le_one P s) (norm_mul_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (13 * 1) := by
            rw [one_mul, one_mul]
            exact mul_le_mul ((LAppBellWordsAux.norm_op1_le (LC.outRegs P S) (.slotIn s) _).trans hmat)
              (LAppBellWordsAux.norm_bellAt_le_one (LC.outRegs P S) (a := .out) (b := .slotOut s) (by simp))
              (norm_nonneg _) (by norm_num)
        _ = 13 := by ring
    have hsumE : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * E s) *ᵥ z)‖ ≤ (M.card : ℝ) * (13 * fz) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      calc ‖∑ s ∈ M, star z' ⬝ᵥ ((σ s * E s) *ᵥ z)‖
          ≤ ∑ s ∈ M, ‖star z' ⬝ᵥ ((σ s * E s) *ᵥ z)‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ M, 13 * fz := by
            refine Finset.sum_le_sum fun s hs => ?_
            exact (LAppMarkScoreAAux.norm_dotProduct_mulVec_le_of_sq (σ s * E s) hfz hnorm le_rfl).trans
              (mul_le_mul_of_nonneg_right (hE s hs) hfz)
        _ = (M.card : ℝ) * (13 * fz) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ((4 : ℝ) ^ k)⁻¹ * ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * E s) *ᵥ z)‖
        ≤ ((4 : ℝ) ^ k)⁻¹ * ((M.card : ℝ) * (13 * fz)) :=
          mul_le_mul_of_nonneg_left hsumE (by positivity)
      _ = 13 * (M.card : ℝ) / (4 : ℝ) ^ k * fz := by ring
  rw [hsum_eq, dotProduct_add, dotProduct_sub, dotProduct_add]
  have htri : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * X s) *ᵥ z) +
        star z' ⬝ᵥ ((∑ s ∈ M, σ s * (X s)ᴴ * Z s) *ᵥ z) -
        star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * Z s) *ᵥ z) +
        star z' ⬝ᵥ ((4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * E s) *ᵥ z))‖ ≤
      ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * X s) *ᵥ z)‖ +
        ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (X s)ᴴ * Z s) *ᵥ z)‖ +
        ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Z s)ᴴ * Z s) *ᵥ z)‖ +
        ‖star z' ⬝ᵥ ((4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * E s) *ᵥ z))‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  calc _ ≤ Real.sqrt (RX * RZ) * fz + Real.sqrt (RX * RZ) * fz + RZ * fz +
          13 * (M.card : ℝ) / (4 : ℝ) ^ k * fz := by linarith
    _ = (2 * Real.sqrt (RX * RZ) + (α + 38 * (M.card : ℝ) / (4 : ℝ) ^ k)) * fz := by
          simp only [RZ]; ring

/-- **Unconditional single-sample, fixed-mark-set bound on `weightedMarkSum`**: for any sample `r`,
mark set `M ⊆ markSlotsA P`, and vectors `z, z'` supported on sector `M` with `‖z'‖² ≤ ‖z‖²`,
`|⟨z', weightedMarkSum z⟩| ≤ (12 + 24 |M|/N) ‖z‖²`.  Used for the control-1 remainder in
`LAppMarkScore`. -/
theorem weighted_mark_on_sector_le (des : Design (TC.Dat k)) {a lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    (r : SampleSeq P.L des) (M : Finset (Fin P.L)) (hM : M ⊆ markSlotsA P)
    (z z' : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hz : ∀ ω, markSet ω.2.2 ≠ M → z ω = 0)
    (hz' : ∀ ω, markSet ω.2.2 ≠ M → z' ω = 0)
    (hnorm : ∑ ω, ‖z' ω‖ ^ 2 ≤ ∑ ω, ‖z ω‖ ^ 2) :
    ‖star z' ⬝ᵥ (weightedMarkSum P S des a r *ᵥ z)‖ ≤
      (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) * ∑ ω, ‖z ω‖ ^ 2 := by
  set ℛ := LC.outRegs P S
  let σ : Fin P.L → _ := fun s => LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)
  let Dmat : Fin P.L → CMatrix (TC.Dat k) := fun s =>
    (Real.sqrt (ci des P.pattern a s r) : ℂ) • Cu des P.pattern a s r
  let Y : Fin P.L → _ := fun s => bellExtract ℛ .ref .out (.slotIn s) (.slotOut s) (Dmat s)
  let F : Fin P.L → _ := fun s =>
    ℛ.op1 (.slotIn s) ((ci des P.pattern a s r : ℂ) •
      (Cu des P.pattern a s r * Cu des P.pattern a s r)) * ℛ.bellAt .out (.slotOut s)
  have hsum_eq : weightedMarkSum P S des a r *ᵥ z =
      (∑ s ∈ M, σ s * (Y s)ᴴ * Y s) *ᵥ z - (4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * F s) *ᵥ z) := by
    have h1 : weightedMarkSum P S des a r *ᵥ z =
        ∑ s ∈ M, (σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
          (LC.outRegs P S).bellAt .out (.slotOut s))) *ᵥ z := by
      rw [weightedMarkSum, Matrix.sum_mulVec]
      have hcongr : ∑ s ∈ markSlotsA P,
            (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
              Ji (LC.outRegs P S) des P.pattern a s r .ref *
              (LC.outRegs P S).bellAt .out (.slotOut s)) *ᵥ z =
          ∑ s ∈ markSlotsA P,
            (σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
              (LC.outRegs P S).bellAt .out (.slotOut s))) *ᵥ z :=
        Finset.sum_congr rfl fun s _ => by simp only [σ, Matrix.mul_assoc]
      rw [hcongr]
      symm
      refine Finset.sum_subset hM fun s _ hs => ?_
      have h0 : σ s *ᵥ z = 0 := LAppMarkScoreAAux.markSignAt_mulVec_eq_zero_of_not_mem P hs hz
      have hcF : Commute (σ s) ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
        rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
        exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
          (LAppMarkScoreAAux.markSignAt_commute_op1_out P S s _).mul_right
            (LAppMarkScoreAAux.markSignAt_commute_op1_slotOut P S s _)) _
      have hcB : Commute (σ s) ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
        rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
        exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
          (LAppMarkScoreAAux.markSignAt_commute_op1_ref P S s _).mul_right
            (LAppMarkScoreAAux.markSignAt_apply_eq_of_get_inField P S s _)) _
      have hcJ : Commute (σ s) (Ji (LC.outRegs P S) des P.pattern a s r .ref) := by
        rw [Ji, sampleJ_eq_of_present (LC.outRegs P S) (by simp) (outRegs_op1_ref_one P S)]
        have hcC := LAppMarkScoreAAux.markSignAt_apply_eq_of_get_inField P S s (Cu des P.pattern a s r)
        exact Commute.smul_right
          ((hcC.mul_right (hcB.sub_right (Commute.smul_right (Commute.one_right _) _))).mul_right hcC) _
      rw [(hcJ.mul_right hcF).eq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [h1]
    have hterm : ∀ s ∈ M,
        σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
          (LC.outRegs P S).bellAt .out (.slotOut s)) =
        σ s * (Y s)ᴴ * Y s - (4 ^ k : ℂ)⁻¹ • (σ s * F s) := by
      intro s _
      have hc0 : 0 ≤ ci des P.pattern a s r := ci_nonneg des P.pattern a s r
      have hsqc : (Real.sqrt (ci des P.pattern a s r) : ℂ) *
          (Real.sqrt (ci des P.pattern a s r) : ℂ) = (ci des P.pattern a s r : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc0]
      have hDH : (Dmat s).IsHermitian := by
        show (Dmat s)ᴴ = Dmat s
        simp only [Dmat, Matrix.conjTranspose_smul, (Cu_posDef des P.pattern a s r).isHermitian.eq,
          Complex.star_def, Complex.conj_ofReal]
      have hYhY : (Y s)ᴴ * Y s = (ci des P.pattern a s r : ℂ) •
          ((LC.outRegs P S).op1 (.slotIn s) (Cu des P.pattern a s r) *
            (LC.outRegs P S).bellAt .ref (.slotIn s) *
            (LC.outRegs P S).op1 (.slotIn s) (Cu des P.pattern a s r)) *
          (LC.outRegs P S).bellAt .out (.slotOut s) := by
        have h := LAppMarkScoreAAux.bellExtract_conjTranspose_mul_self P S s hDH
        dsimp only [Y]
        rw [h]
        simp only [Dmat, TC.Regs.op1_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqc]
      rw [Ji, sampleJ_eq_of_present (LC.outRegs P S) (by simp) (outRegs_op1_ref_one P S)]
      simp only [ci, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, ← TC.Regs.op1_mul, smul_sub, TC.Regs.op1_smul, hYhY, F, Matrix.mul_assoc]
      rw [smul_comm]
    have hcongr : ∀ s ∈ M,
        (σ s * (Ji (LC.outRegs P S) des P.pattern a s r .ref *
          (LC.outRegs P S).bellAt .out (.slotOut s))) *ᵥ z =
        (σ s * (Y s)ᴴ * Y s) *ᵥ z - (4 ^ k : ℂ)⁻¹ • ((σ s * F s) *ᵥ z) := fun s hs => by
      rw [hterm s hs, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_congr rfl hcongr]
    simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Matrix.sum_mulVec]
  set fz := ∑ ω, ‖z ω‖ ^ 2
  have hfz : 0 ≤ fz := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_norm : ∀ s : Fin P.L, ‖Dmat s‖ ≤ 2 * Real.sqrt 3 := by
    intro s
    have hc3 : ci des P.pattern a s r ≤ 3 := c_le des P.pattern a ha hlam0 hlam hbd s r
    have hCu : ‖Cu des P.pattern a s r‖ ≤ 2 := norm_Cu_le des P.pattern a s r
    simp only [Dmat, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs3 : Real.sqrt (ci des P.pattern a s r) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hc3
    nlinarith [Real.sqrt_nonneg (ci des P.pattern a s r), norm_nonneg (Cu des P.pattern a s r)]
  have hD_avg : ∀ s ∈ M, (avg (Dmat s * (Dmat s)ᴴ)).re ≤ 12 := by
    intro s _
    have h1 := LAppMarkScoreAAux.re_avg_mul_conjTranspose_le_norm_sq (Dmat s)
    have h2 := hD_norm s
    have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [norm_nonneg (Dmat s)]
  set RY := 12 + 12 * (M.card : ℝ) / (4 : ℝ) ^ k
  have hRY0 : 0 ≤ RY := by positivity
  have hstackY : ‖∑ s ∈ M, (Y s)ᴴ * Y s‖ ≤ RY := by
    have h := stack_gram_weighted P S M Dmat (by norm_num : (0 : ℝ) ≤ 12) hD_avg
      (fun s _ => hD_norm s)
    have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hsq] at h
    simpa [Y, RY, mul_comm (M.card : ℝ) 12] using h
  have hσ_herm : ∀ s, (σ s)ᴴ = σ s := fun s => by
    rw [LC.lift_conjTranspose, (LC.markSignAt_isHermitian (LC.Ref k) P.L k s).eq]
  have hsum_Y_z : ∑ s ∈ M, ∑ ω, ‖(Y s *ᵥ z) ω‖ ^ 2 ≤ RY * fz :=
    LAppMarkScoreAAux.sum_normSq_mulVec_stack_le M Y z hstackY
  have hsum_Y_σz' : ∑ s ∈ M, ∑ ω, ‖(Y s *ᵥ (σ s *ᵥ z')) ω‖ ^ 2 ≤ RY * fz := by
    have heq : ∑ s ∈ M, ∑ ω, ‖(Y s *ᵥ (σ s *ᵥ z')) ω‖ ^ 2 =
        ∑ s ∈ M, ∑ ω, ‖(Y s *ᵥ z') ω‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Matrix.mulVec_mulVec, ← (LAppMarkScoreAAux.markSignAt_commute_bellExtract P S s _).eq,
        ← Matrix.mulVec_mulVec]
      exact LAppMarkScoreAAux.normSq_markSignAt_mulVec_eq P hs
        (LAppMarkScoreAAux.bellExtract_preserves_sector P S s _ hz')
    rw [heq]
    exact (LAppMarkScoreAAux.sum_normSq_mulVec_stack_le M Y z' hstackY).trans
      (mul_le_mul_of_nonneg_left hnorm hRY0)
  have ht1 : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Y s)ᴴ * Y s) *ᵥ z)‖ ≤ RY * fz := by
    have heq : star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Y s)ᴴ * Y s) *ᵥ z) =
        ∑ s ∈ M, star (Y s *ᵥ (σ s *ᵥ z')) ⬝ᵥ (Y s *ᵥ z) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec,
        show star z' ᵥ* σ s = star (σ s *ᵥ z') by rw [Matrix.star_mulVec, hσ_herm s],
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [heq]
    calc ‖∑ s ∈ M, star (Y s *ᵥ (σ s *ᵥ z')) ⬝ᵥ (Y s *ᵥ z)‖
        ≤ Real.sqrt ((RY * fz) * (RY * fz)) :=
          LAppMarkScoreAAux.norm_sum_inner_mul_le M _ _ (mul_nonneg hRY0 hfz) (mul_nonneg hRY0 hfz)
            hsum_Y_σz' hsum_Y_z
      _ = RY * fz := Real.sqrt_mul_self (mul_nonneg hRY0 hfz)
  have ht2 : ‖star z' ⬝ᵥ ((4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * F s) *ᵥ z))‖ ≤
      12 * (M.card : ℝ) / (4 : ℝ) ^ k * fz := by
    rw [dotProduct_smul, norm_smul, show ‖(4 ^ k : ℂ)⁻¹‖ = ((4 : ℝ) ^ k)⁻¹ by simp [norm_inv, norm_pow]]
    have hF : ∀ s ∈ M, ‖σ s * F s‖ ≤ 12 := by
      intro s _
      have hc3 : ci des P.pattern a s r ≤ 3 := c_le des P.pattern a ha hlam0 hlam hbd s r
      have hc0 : 0 ≤ ci des P.pattern a s r := ci_nonneg des P.pattern a s r
      have hCu : ‖Cu des P.pattern a s r‖ ≤ 2 := norm_Cu_le des P.pattern a s r
      have hmat : ‖(ci des P.pattern a s r : ℂ) •
          (Cu des P.pattern a s r * Cu des P.pattern a s r)‖ ≤ 12 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
        calc ci des P.pattern a s r * ‖Cu des P.pattern a s r * Cu des P.pattern a s r‖
            ≤ ci des P.pattern a s r * (‖Cu des P.pattern a s r‖ * ‖Cu des P.pattern a s r‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc0
          _ ≤ 12 := by nlinarith [norm_nonneg (Cu des P.pattern a s r)]
      calc ‖σ s * F s‖
          ≤ ‖σ s‖ * ‖F s‖ := norm_mul_le _ _
        _ ≤ 1 * (‖ℛ.op1 (.slotIn s) _‖ * ‖ℛ.bellAt .out (.slotOut s)‖) :=
            mul_le_mul (LAppMarkScoreAAux.norm_markSignAt_le_one P s) (norm_mul_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (12 * 1) := by
            rw [one_mul, one_mul]
            exact mul_le_mul ((LAppBellWordsAux.norm_op1_le ℛ (.slotIn s) _).trans hmat)
              (LAppBellWordsAux.norm_bellAt_le_one ℛ (a := .out) (b := .slotOut s) (by simp))
              (norm_nonneg _) (by norm_num)
        _ = 12 := by ring
    have hsumF : ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * F s) *ᵥ z)‖ ≤ (M.card : ℝ) * (12 * fz) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      calc ‖∑ s ∈ M, star z' ⬝ᵥ ((σ s * F s) *ᵥ z)‖
          ≤ ∑ s ∈ M, ‖star z' ⬝ᵥ ((σ s * F s) *ᵥ z)‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ M, 12 * fz := by
            refine Finset.sum_le_sum fun s hs => ?_
            exact (LAppMarkScoreAAux.norm_dotProduct_mulVec_le_of_sq (σ s * F s) hfz hnorm le_rfl).trans
              (mul_le_mul_of_nonneg_right (hF s hs) hfz)
        _ = (M.card : ℝ) * (12 * fz) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ((4 : ℝ) ^ k)⁻¹ * ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * F s) *ᵥ z)‖
        ≤ ((4 : ℝ) ^ k)⁻¹ * ((M.card : ℝ) * (12 * fz)) :=
          mul_le_mul_of_nonneg_left hsumF (by positivity)
      _ = 12 * (M.card : ℝ) / (4 : ℝ) ^ k * fz := by ring
  rw [hsum_eq, dotProduct_sub]
  calc ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Y s)ᴴ * Y s) *ᵥ z) -
          star z' ⬝ᵥ ((4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * F s) *ᵥ z))‖
      ≤ ‖star z' ⬝ᵥ ((∑ s ∈ M, σ s * (Y s)ᴴ * Y s) *ᵥ z)‖ +
          ‖star z' ⬝ᵥ ((4 ^ k : ℂ)⁻¹ • ((∑ s ∈ M, σ s * F s) *ᵥ z))‖ := norm_sub_le _ _
    _ ≤ RY * fz + 12 * (M.card : ℝ) / (4 : ℝ) ^ k * fz := add_le_add ht1 ht2
    _ = (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) * fz := by simp only [RY]; ring

end SectorBounds

end

end Indefinite.LApp
