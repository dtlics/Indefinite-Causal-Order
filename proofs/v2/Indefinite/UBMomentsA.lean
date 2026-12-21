import Indefinite.UBTensorCommute
import Indefinite.UBInverseMoments
import Indefinite.UBSchur

/-!
# Moments of the middle program, part A: proof helpers (`UBMomentsA`)

First half of the module `UBMoments`, split off for length.  Consumers import
`Indefinite.UBMoments`, which imports this file.  The docstring of `UBMoments` has the paper
references (Appendix G, `sec:ub-ports`, `eq:upper-moment`; Section 4.1, `sec:late-input`), the
plan references (master plan Part 5.5, row `UBMoments`, X17, P4–P6; UB plan Part 5.2,
module 18, §2.0 G6, §2.6 B9b and B11, §2.1 L8), the notation and the conventions.

## Contents (namespace `UBMomentsAAux`)

* Scalar facts.
  * The supporting lines `sq_supp` (`x²`, slope `2l`) and `abs_cube_supp` (`|x|³`, slope
    `3l|l|`).
  * `pf_sub_one_sq_le`: `(√(1+x) − 1)² ≤ x²` for `x ≥ −1` (L8).
  * The constants of B11: `cW_le`, `cW_sq_le` (`c² ≤ 25d⁴`), `cW_cube_le` (`c³ ≤ 125d⁶`),
    `sq_scale_le` and `cube_scale_le`.
* Matrix facts.
  * `cfc_sq_eq`: `cfc (x ↦ x²) A = A²`.
  * Real scalar matrices: `ofReal_smul_one_le`, `le_of_ofReal_smul_one_le` and
    `norm_ofReal_smul_one_le`.
  * `affine_le_cfc`: a supporting line lies below `g(A)`.
  * `trace_mul_cfc_le_of_supp`: the abstract pinching step of G6.
* The moments of `Λ_τ = middleLam d N' z` (B11).
  * `wIntegrable_middleLam_sq` and `re_wexp_trace_middleLam_sq_le`:
    `re E Tr Λ_τ² ≤ c²d/(3N²)`.
  * The polynomial majorant `cubeMaj` of `|Λ_τ|³` (FLAG-6), with `wIntegrable_cubeMaj`,
    `cfc_abs_cube_le_cubeMaj` and `re_wexp_trace_cubeMaj_le`: `re E Tr p(Λ_τ) ≤ (8/3)c³d/N³`.

## Conventions

As in `UBMoments`.  Loewner bounds use complex scalars `((t : ℝ) : ℂ) • 1` (`MatrixOrder`);
norms are the L2 operator norm; `cfc` is the real functional calculus of `TCFunCalc`; `wexp` is
the Bochner expectation.  The abstract helpers hold for every finite index type, including the
empty one.
-/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.UB

noncomputable section

/-! ### Helpers: scalar inequalities, real scalar matrices and abstract pinching -/

namespace UBMomentsAAux

/-- Supporting line of `x ↦ x²` at `l`, slope `2l` (B11). -/
theorem sq_supp (l x : ℝ) : l ^ 2 + 2 * l * (x - l) ≤ x ^ 2 := by
  nlinarith [sq_nonneg (x - l)]

/-- Supporting line of the convex `x ↦ |x|³` at `l`, slope `3 l |l|` (B11).  In the four sign
cases the difference is `(x − l)²(x + 2l)`, a sum of nonnegative monomials, or
`(x − l)²(−x − 2l)`. -/
theorem abs_cube_supp (l x : ℝ) : |l| ^ 3 + 3 * (l * |l|) * (x - l) ≤ |x| ^ 3 := by
  rcases le_total 0 l with hl | hl <;> rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hl, abs_of_nonneg hx]
    nlinarith [mul_nonneg (sq_nonneg (x - l)) (by linarith : (0 : ℝ) ≤ x + 2 * l)]
  · rw [abs_of_nonneg hl, abs_of_nonpos hx]
    nlinarith [pow_nonneg (neg_nonneg.2 hx) 3, mul_nonneg (sq_nonneg l) (neg_nonneg.2 hx),
      pow_nonneg hl 3]
  · rw [abs_of_nonpos hl, abs_of_nonneg hx]
    nlinarith [pow_nonneg hx 3, pow_nonneg (neg_nonneg.2 hl) 3, mul_nonneg (sq_nonneg l) hx]
  · rw [abs_of_nonpos hl, abs_of_nonpos hx]
    nlinarith [mul_nonneg (sq_nonneg (x - l)) (by linarith : (0 : ℝ) ≤ -x - 2 * l)]

/-- L8: `(√(1+x) − 1)² ≤ x²` for `x ≥ −1`.  With `s = √(1+x) ≥ 0`, `x = s² − 1` and
`x² − (s − 1)² = (s − 1)²(s² + 2s)`. -/
theorem pf_sub_one_sq_le {x : ℝ} (hx : -1 ≤ x) : (TC.pf x - 1) ^ 2 ≤ x ^ 2 := by
  have hs : 0 ≤ TC.pf x := Real.sqrt_nonneg _
  have hss : TC.pf x * TC.pf x = 1 + x := TC.pf_mul_self hx
  obtain ⟨s, hsd⟩ : ∃ s, TC.pf x = s := ⟨_, rfl⟩
  rw [hsd] at hs hss ⊢
  have hx' : x = s * s - 1 := by linarith
  subst hx'
  nlinarith [mul_nonneg (sq_nonneg (s - 1)) (add_nonneg (sq_nonneg s) (mul_nonneg zero_le_two hs))]

/-- `c = 5d² − 1 ≤ 5d²`. -/
theorem cW_le (d : ℕ) : cW d ≤ 5 * (d : ℝ) ^ 2 := by
  rw [cW_eq]
  linarith

/-- B11: `c² ≤ 25 d⁴` (from `0 < c ≤ 5d²`). -/
theorem cW_sq_le (d : ℕ) [NeZero d] : cW d ^ 2 ≤ 25 * (d : ℝ) ^ 4 := by
  calc cW d ^ 2 ≤ (5 * (d : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (UBInverseMomentsAux.cW_pos d).le (cW_le d) 2
    _ = 25 * (d : ℝ) ^ 4 := by ring

/-- B11: `c³ ≤ 125 d⁶` (from `0 < c ≤ 5d²`). -/
theorem cW_cube_le (d : ℕ) [NeZero d] : cW d ^ 3 ≤ 125 * (d : ℝ) ^ 6 := by
  calc cW d ^ 3 ≤ (5 * (d : ℝ) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (UBInverseMomentsAux.cW_pos d).le (cW_le d) 3
    _ = 125 * (d : ℝ) ^ 6 := by ring

/-- B11, rounding the second moment: `c²/(3N²) ≤ (25/3)(D²/N)²` when `c² ≤ 25 D⁴`. -/
theorem sq_scale_le {c D N : ℝ} (hN : 0 < N) (hc : c ^ 2 ≤ 25 * D ^ 4) :
    c ^ 2 / (3 * N ^ 2) ≤ 25 / 3 * (D ^ 2 / N) ^ 2 := by
  have heq : 25 / 3 * (D ^ 2 / N) ^ 2 = 25 * D ^ 4 / (3 * N ^ 2) := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right hc (mul_pos (by norm_num) (pow_pos hN 2)).le

/-- B11, rounding the third moment: `(8/3)c³/N³ ≤ (1000/3)(D²/N)³` when `c³ ≤ 125 D⁶`. -/
theorem cube_scale_le {c D N : ℝ} (hN : 0 < N) (hc : c ^ 3 ≤ 125 * D ^ 6) :
    8 / 3 * c ^ 3 / N ^ 3 ≤ 1000 / 3 * (D ^ 2 / N) ^ 3 := by
  have heq : 1000 / 3 * (D ^ 2 / N) ^ 3 = 8 / 3 * (125 * D ^ 6) / N ^ 3 := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (pow_pos hN 3).le

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `cfc (x ↦ x²) A = A²` for Hermitian `A`. -/
theorem cfc_sq_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x ^ 2) A = A ^ 2 := by
  have h := TC.cfc_mul_cfc (fun x : ℝ => x) (fun x : ℝ => x) A
  rw [TC.cfc_id_eq hA] at h
  rw [sq, h]
  exact cfc_congr fun x _ => sq x

omit [Fintype n] in
/-- Real scalar matrices are ordered like their scalars. -/
theorem ofReal_smul_one_le {a b : ℝ} (h : a ≤ b) :
    ((a : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ ((b : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.zero_le_real.2 (sub_nonneg.2 h))

omit [Fintype n] in
/-- The converse of `ofReal_smul_one_le` for a nonempty index type (the index `i` witnesses
it). -/
theorem le_of_ofReal_smul_one_le (i : n) {a b : ℝ}
    (h : ((a : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ ((b : ℝ) : ℂ) • (1 : Matrix n n ℂ)) : a ≤ b := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub] at h
  have h1 : 0 ≤ (((b - a : ℝ) : ℂ) • (1 : Matrix n n ℂ)) i i := h.diag_nonneg
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact sub_nonneg.1 (Complex.zero_le_real.1 h1)

/-- The norm of a nonnegative real scalar matrix (`TC.norm_smul_one_le`). -/
theorem norm_ofReal_smul_one_le {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    ‖((a : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ b := by
  refine (TC.norm_smul_one_le _).trans ?_
  rw [Complex.norm_of_nonneg ha]
  exact h

private theorem ofReal_smul_eq {m : Type*} (r : ℝ) (M : Matrix m m ℂ) :
    (r : ℂ) • M = r • M :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) r M).symm

/-- **A supporting line lies below `g(A)`.**  If `g(l) + g'(l)(x − l) ≤ g(x)` on the spectrum of
the Hermitian `A`, then `g(l) + g'(l)(A − l) ⪯ g(A)`.

Proof sketch.  The left side is `cfc (x ↦ g(l) + g'(l)(x − l)) A`: use `TC.cfc_add_cfc`,
`TC.cfc_sub_cfc`, `TC.cfc_const_eq hA`, `TC.cfc_id_eq hA` and `cfc_const_mul` (with
`TC.TCFunCalcAux.ofReal_smul_eq` for the real scalar).  Then apply `TC.cfc_le_cfc_of_le`. -/
theorem affine_le_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) {g g' : ℝ → ℝ} (l : ℝ)
    (hsupp : ∀ x ∈ spectrum ℝ A, g l + g' l * (x - l) ≤ g x) :
    (g l : ℂ) • (1 : Matrix n n ℂ) + (g' l : ℂ) • (A - (l : ℂ) • (1 : Matrix n n ℂ)) ≤
      cfc g A := by
  have h1 : cfc (fun x : ℝ => g l + g' l * (x - l)) A =
      (g l : ℂ) • (1 : Matrix n n ℂ) + (g' l : ℂ) • (A - (l : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [← TC.cfc_add_cfc (fun _ : ℝ => g l) (fun x : ℝ => g' l * (x - l)) A,
      TC.cfc_const_eq hA (g l),
      cfc_const_mul (g' l) (fun x : ℝ => x - l) A (TC.continuousOn_spectrum _ A),
      ← ofReal_smul_eq,
      ← TC.cfc_sub_cfc (fun x : ℝ => x) (fun _ : ℝ => l) A,
      TC.cfc_id_eq hA, TC.cfc_const_eq hA l]
  rw [← h1]
  exact TC.cfc_le_cfc_of_le hsupp

/-- **G6, the abstract pinching step.**  Let `L` be Hermitian and `ω ⪰ 0` commute with `L`.
Suppose `M` lies above the supporting lines `g(l) + g'(l)(L − l)` at every eigenvalue `l` of
`L`.  Then `re Tr(ω g(L)) ≤ re Tr(ω M)`.

Proof sketch.  For `ℓ ∈ TC.specVals L` put `Q_ℓ = TC.specProj L ℓ`.
1. `Q_ℓ (g(ℓ) + g'(ℓ)(L − ℓ)) Q_ℓ = g(ℓ) Q_ℓ`, by `TC.mul_specProj` and
   `TC.specProj_mul_self`.
2. Hence `g(ℓ) Q_ℓ ⪯ Q_ℓ M Q_ℓ`, by `TC.conjTranspose_mul_mul_le` and
   `TC.specProj_isHermitian`.
3. Hence `re Tr(ω (g(ℓ) Q_ℓ)) ≤ re Tr(ω Q_ℓ M Q_ℓ)`, by `TC.re_trace_mul_le hω`.
4. The right side is `re Tr(ω Q_ℓ M)`, because `Q_ℓ ω Q_ℓ = ω Q_ℓ` (`TC.commute_specProj hωL`,
   idempotence) and the trace is cyclic.
5. Sum over `ℓ`: `TC.cfc_eq_sum_specProj hL g` on the left, `TC.sum_specProj hL` on the right,
   with `Matrix.mul_sum`, `Matrix.trace_sum` and `Complex.re_sum`. -/
theorem trace_mul_cfc_le_of_supp {L ω M : Matrix n n ℂ} (hL : L.IsHermitian)
    (hω : ω.PosSemidef) (hωL : Commute ω L) (g g' : ℝ → ℝ)
    (hM : ∀ l ∈ spectrum ℝ L,
      (g l : ℂ) • (1 : Matrix n n ℂ) + (g' l : ℂ) • (L - (l : ℂ) • (1 : Matrix n n ℂ)) ≤ M) :
    (ω * cfc g L).trace.re ≤ (ω * M).trace.re := by
  have hterm : ∀ ℓ ∈ TC.specVals L,
      (ω * ((g ℓ : ℂ) • TC.specProj L ℓ)).trace.re ≤ (ω * (TC.specProj L ℓ * M)).trace.re := by
    intro ℓ hℓ
    set Q := TC.specProj L ℓ
    have hLQ : (L - (ℓ : ℂ) • (1 : Matrix n n ℂ)) * Q = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, TC.mul_specProj hL ℓ, sub_self]
    have hQAQ : Qᴴ * ((g ℓ : ℂ) • (1 : Matrix n n ℂ) +
        (g' ℓ : ℂ) • (L - (ℓ : ℂ) • (1 : Matrix n n ℂ))) * Q = (g ℓ : ℂ) • Q := by
      rw [(TC.specProj_isHermitian L ℓ).eq, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, hLQ, smul_zero, add_zero, Matrix.mul_smul,
        TC.specProj_mul_self]
    have hle : (g ℓ : ℂ) • Q ≤ Q * M * Q := by
      have h1 := TC.conjTranspose_mul_mul_le (hM ℓ (TC.mem_specVals.1 hℓ)) Q
      rw [hQAQ, (TC.specProj_isHermitian L ℓ).eq] at h1
      exact h1
    have htr_le := TC.re_trace_mul_le hω hle
    have htr_eq : (ω * (Q * M * Q)).trace = (ω * (Q * M)).trace := by
      rw [← Matrix.mul_assoc ω (Q * M) Q, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc Q ω (Q * M), ← (TC.commute_specProj hωL ℓ).eq,
        Matrix.mul_assoc ω Q (Q * M), ← Matrix.mul_assoc Q Q M, TC.specProj_mul_self]
    rwa [htr_eq] at htr_le
  have hlhs : (ω * cfc g L).trace.re =
      ∑ ℓ ∈ TC.specVals L, (ω * ((g ℓ : ℂ) • TC.specProj L ℓ)).trace.re := by
    rw [TC.cfc_eq_sum_specProj hL g, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hrhs : (ω * M).trace.re =
      ∑ ℓ ∈ TC.specVals L, (ω * (TC.specProj L ℓ * M)).trace.re := by
    conv_lhs => rw [← Matrix.one_mul M, ← TC.sum_specProj hL]
    rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum hterm

end UBMomentsAAux

/-! ### The moments of `Λ_τ` (proof helpers of B11) -/

namespace UBMomentsAAux

/-- **FLAG-6.**  The polynomial majorant of `|Λ_τ|³`: `p(Λ_τ) = Λ_τ² (2c/N − Λ_τ)`, that is
`N⁻³ (c − rYᵀ)² (c + rYᵀ)`.  For `x ≤ c/N` we have `|x|³ ≤ x² (2c/N − x)`, and on the cone the
spectrum of `Λ_τ` lies below `c/N` (`cfc_abs_cube_le_cubeMaj`).  Its expectation has the trace
`N⁻³ (c³d − c²r u₁ − c r² u₂ + r³ u₃)` (`re_wexp_trace_cubeMaj_le`). -/
def cubeMaj (d N' : ℕ) (z : HE d) : Matrix (Fin d) (Fin d) ℂ :=
  middleLam d N' z ^ 2 *
    (((2 * cW d / ((N' : ℝ) + 1) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - middleLam d N' z)

section LamMoments

variable {d N' : ℕ}

private theorem middleLam_eq_complex_smul (d N' : ℕ) (z : HE d) :
    middleLam d N' z =
      ((((N' : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • (Yinv z)ᵀ) := by
  rw [middleLam, ← ofReal_smul_eq]

private theorem transpose_pow_two {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Aᵀ ^ 2 = (A ^ 2)ᵀ := by
  rw [sq, sq, Matrix.transpose_mul]

private theorem transpose_pow_three {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Aᵀ ^ 3 = (A ^ 3)ᵀ := by
  rw [pow_succ Aᵀ 2, pow_succ' A 2, transpose_pow_two, Matrix.transpose_mul]

private theorem poly_sq_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (s c r : ℂ) :
    (s • (c • (1 : Matrix n n ℂ) - r • A)) ^ 2 =
      (s ^ 2) • ((c ^ 2) • (1 : Matrix n n ℂ) - (2 * c * r) • A + (r ^ 2) • A ^ 2) := by
  simp only [sq, smul_sub, smul_add, smul_smul, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem poly_cube_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (s c r : ℂ) :
    (s • (c • (1 : Matrix n n ℂ) - r • A)) ^ 2 *
        ((2 * c * s) • (1 : Matrix n n ℂ) - s • (c • (1 : Matrix n n ℂ) - r • A)) =
      (s ^ 3) • ((c ^ 3) • (1 : Matrix n n ℂ) - (c ^ 2 * r) • A -
        (c * r ^ 2) • A ^ 2 + (r ^ 3) • A ^ 3) := by
  have h3 : A ^ 3 = A * (A * A) := by rw [pow_succ', sq]
  rw [h3]
  simp only [sq, smul_sub, smul_add, smul_smul, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem middleLam_sq_eq_transpose (d N' : ℕ) (z : HE d) :
    middleLam d N' z ^ 2 =
      ((((N' : ℝ) + 1)⁻¹ ^ 2 : ℝ) : ℂ) •
        (((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv z) ^ 2)ᵀ := by
  have hT : (cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • (Yinv z)ᵀ =
      ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv z)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]
  rw [middleLam_eq_complex_smul, hT, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.transpose_mul, Complex.ofReal_pow, sq, sq]

private theorem middleLam_sq_eq (d N' : ℕ) (z : HE d) :
    middleLam d N' z ^ 2 =
      ((((N' : ℝ) + 1)⁻¹ ^ 2 : ℝ) : ℂ) •
        (((cW d : ℂ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (2 * (cW d : ℂ) * (rexp d : ℂ)) • (Yinv z)ᵀ +
          ((rexp d : ℂ) ^ 2) • (Yinv z ^ 2)ᵀ) := by
  rw [middleLam_eq_complex_smul, poly_sq_eq, transpose_pow_two, Complex.ofReal_pow]

private theorem cubeMaj_eq (d N' : ℕ) (z : HE d) :
    cubeMaj d N' z =
      ((((N' : ℝ) + 1)⁻¹ ^ 3 : ℝ) : ℂ) •
        (((cW d : ℂ) ^ 3) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ((cW d : ℂ) ^ 2 * (rexp d : ℂ)) • (Yinv z)ᵀ -
          ((cW d : ℂ) * (rexp d : ℂ) ^ 2) • (Yinv z ^ 2)ᵀ +
          ((rexp d : ℂ) ^ 3) • (Yinv z ^ 3)ᵀ) := by
  have h2c : ((2 * cW d / ((N' : ℝ) + 1) : ℝ) : ℂ) =
      2 * (cW d : ℂ) * ((((N' : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv]
    push_cast
    rfl
  rw [cubeMaj, middleLam_eq_complex_smul, h2c, poly_cube_eq, transpose_pow_two,
    transpose_pow_three, Complex.ofReal_pow]

private theorem wIntegrable_Yinv_transpose_pow {j : ℕ} (hj : ∀ _ : Fin d, j ≤ rexp d) :
    WIntegrable fun z : HE d => (Yinv z ^ j)ᵀ := fun a b => by
  simpa only [Matrix.transpose_apply] using
    integrable_weight_mul_Ypow_apply (d := d) (hj a) b a

private theorem posSemidef_transpose {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  have hH : Mᵀ.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.transpose_apply]
    exact hM.isHermitian.apply j i
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have heq : star v ⬝ᵥ (Mᵀ *ᵥ v) = star (star v) ⬝ᵥ (M *ᵥ star v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply,
      star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [heq]
  exact hM.dotProduct_mulVec_nonneg (star v)

/-- `Λ_τ²` is entrywise integrable.

Proof sketch.  `Λ_τ² = N⁻² (c² − 2cr Yᵀ + r² (Yᵀ)²)`.  Entry `(a, b)` combines `δ_ab`, `Y_ba`
and `(Y²)_ba` (`Matrix.transpose_pow`).  Each is integrable against `w`:
`integrable_weight_mul_Ypow_apply` with `j ≤ 2 ≤ rexp d = 4d` (`d ≥ 1` since `a : Fin d`), and
`integrable_weight` for `δ_ab`.  Combine with `Integrable.add`, `Integrable.sub` and
`Integrable.const_mul`. -/
theorem wIntegrable_middleLam_sq : WIntegrable fun z : HE d => middleLam d N' z ^ 2 := by
  have h1 : WIntegrable fun z : HE d => (Yinv z)ᵀ := by
    simpa only [pow_one] using
      wIntegrable_Yinv_transpose_pow (d := d) (j := 1) fun a => by
        have := a.pos; rw [rexp]; omega
  have h2 : WIntegrable fun z : HE d => (Yinv z ^ 2)ᵀ :=
    wIntegrable_Yinv_transpose_pow (d := d) (j := 2) fun a => by
      have := a.pos; rw [rexp]; omega
  have hfun : (fun z : HE d => middleLam d N' z ^ 2) = fun z =>
      ((((N' : ℝ) + 1)⁻¹ ^ 2 : ℝ) : ℂ) •
        (((cW d : ℂ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (2 * (cW d : ℂ) * (rexp d : ℂ)) • (Yinv z)ᵀ +
          ((rexp d : ℂ) ^ 2) • (Yinv z ^ 2)ᵀ) :=
    funext fun z => middleLam_sq_eq d N' z
  rw [hfun]
  exact (((WIntegrable.const _).sub (h1.const_smul _)).add (h2.const_smul _)).const_smul _

/-- B11, second moment of `Λ_τ`: `re E Tr Λ_τ² ≤ c² d / (3N²)`.

Proof sketch.  `Λ_τ² = N⁻² ((c − rY)²)ᵀ`, because `(Xᵀ)² = (X²)ᵀ` and `(N⁻¹ • X)² = N⁻² • X²`.
So `Tr Λ_τ² = N⁻² Tr (c − rY)²` (`Matrix.trace_transpose`).  Pull out `N⁻²` (`wexp_const_mul`)
and apply `second_moment_le`. -/
theorem re_wexp_trace_middleLam_sq_le [NeZero d] :
    (wexp fun z : HE d => (middleLam d N' z ^ 2).trace).re ≤
      cW d ^ 2 * (d : ℝ) / (3 * ((N' : ℝ) + 1) ^ 2) := by
  have htr : (fun z : HE d => (middleLam d N' z ^ 2).trace) = fun z =>
      ((((N' : ℝ) + 1)⁻¹ ^ 2 : ℝ) : ℂ) *
        (((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv z) ^ 2).trace := by
    funext z
    rw [middleLam_sq_eq_transpose, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
  rw [htr, wexp_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hle := mul_le_mul_of_nonneg_left (second_moment_le d) (sq_nonneg (((N' : ℝ) + 1)⁻¹))
  refine hle.trans_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- The cube majorant is entrywise integrable.  It is a polynomial of degree `3 ≤ rexp d` in
`Yᵀ`, so its entries are combinations of `δ_ab`, `Y_ba`, `(Y²)_ba` and `(Y³)_ba`
(`integrable_weight_mul_Ypow_apply`, `integrable_weight`). -/
theorem wIntegrable_cubeMaj : WIntegrable (cubeMaj d N') := by
  have h1 : WIntegrable fun z : HE d => (Yinv z)ᵀ := by
    simpa only [pow_one] using
      wIntegrable_Yinv_transpose_pow (d := d) (j := 1) fun a => by
        have := a.pos; rw [rexp]; omega
  have h2 : WIntegrable fun z : HE d => (Yinv z ^ 2)ᵀ :=
    wIntegrable_Yinv_transpose_pow (d := d) (j := 2) fun a => by
      have := a.pos; rw [rexp]; omega
  have h3 : WIntegrable fun z : HE d => (Yinv z ^ 3)ᵀ :=
    wIntegrable_Yinv_transpose_pow (d := d) (j := 3) fun a => by
      have := a.pos; rw [rexp]; omega
  have hfun : cubeMaj d N' = fun z =>
      ((((N' : ℝ) + 1)⁻¹ ^ 3 : ℝ) : ℂ) •
        (((cW d : ℂ) ^ 3) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ((cW d : ℂ) ^ 2 * (rexp d : ℂ)) • (Yinv z)ᵀ -
          ((cW d : ℂ) * (rexp d : ℂ) ^ 2) • (Yinv z ^ 2)ᵀ +
          ((rexp d : ℂ) ^ 3) • (Yinv z ^ 3)ᵀ) :=
    funext fun z => cubeMaj_eq d N' z
  rw [hfun]
  exact ((((WIntegrable.const _).sub (h1.const_smul _)).sub (h2.const_smul _)).add
    (h3.const_smul _)).const_smul _

/-- **FLAG-6.**  On the cone, `|Λ_τ|³ ⪯ p(Λ_τ)`.

Proof sketch.  `Y ≻ 0` on the cone (`Yinv_posDef`), hence `Yᵀ ≻ 0`, and every eigenvalue `x`
of `Λ_τ` satisfies `x ≤ c/N` (`TC.le_smul_one_iff`, `middleLam_isHermitian`).  For `x ≤ c/N`
and `c ≥ 0` (`UBInverseMomentsAux.cW_pos`) we have `|x|³ ≤ x²(2c/N − x)`: for `x ≤ 0` the
difference is `2c x²/N`, and for `0 ≤ x` it is `2x²(c/N − x)`.  Conclude with
`TC.cfc_le_cfc_of_le`, writing `p(Λ_τ)` as `cfc p Λ_τ` (`TC.cfc_mul_cfc`, `TC.cfc_sub_cfc`,
`TC.cfc_const_eq`, `TC.cfc_id_eq`). -/
theorem cfc_abs_cube_le_cubeMaj [NeZero d] {z : HE d} (hz : z ∈ posCone d) :
    cfc (fun x : ℝ => |x| ^ 3) (middleLam d N' z) ≤ cubeMaj d N' z := by
  set A := middleLam d N' z
  have hA : A.IsHermitian := middleLam_isHermitian z
  set b : ℝ := cW d / ((N' : ℝ) + 1)
  have hb : 0 ≤ b := div_nonneg (UBInverseMomentsAux.cW_pos d).le (by positivity)
  have hAle : A ≤ (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.le_iff]
    have hdiff : (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A =
        ((((N' : ℝ) + 1)⁻¹ * (rexp d : ℝ) : ℝ) : ℂ) • (Yinv z)ᵀ := by
      dsimp only [A]
      rw [middleLam_eq_complex_smul, smul_sub, smul_smul, smul_smul]
      have hb1 : (b : ℂ) = ((((N' : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (cW d : ℂ) := by
        dsimp only [b]
        rw [div_eq_inv_mul]
        push_cast
        rfl
      have hb2 : ((((N' : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (rexp d : ℂ) =
          ((((N' : ℝ) + 1)⁻¹ * (rexp d : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hb1, hb2, sub_sub_cancel]
    rw [hdiff]
    exact (posSemidef_transpose (Yinv_posDef hz).posSemidef).smul
      (Complex.zero_le_real.2 (by positivity))
  have hspec : ∀ x ∈ spectrum ℝ A, x ≤ b := (TC.le_smul_one_iff hA b).1 hAle
  have hcfc : cfc (fun x : ℝ => x ^ 2 * (2 * b - x)) A = cubeMaj d N' z := by
    rw [← TC.cfc_mul_cfc (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * b - x) A,
      cfc_sq_eq hA, ← TC.cfc_sub_cfc (fun _ : ℝ => 2 * b) (fun x : ℝ => x) A,
      TC.cfc_const_eq hA (2 * b), TC.cfc_id_eq hA, cubeMaj]
    have h2b : 2 * b = 2 * cW d / ((N' : ℝ) + 1) := by dsimp only [b]; ring
    rw [h2b]
  rw [← hcfc]
  refine TC.cfc_le_cfc_of_le fun x hx => ?_
  have hxb : x ≤ b := hspec x hx
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hxb)]
  · rw [abs_of_nonpos hx0]
    nlinarith [mul_nonneg hb (sq_nonneg x)]

/-- B11, third moment: `re E Tr p(Λ_τ) ≤ (8/3) c³ d / N³`.

Proof sketch.  Two identities:
* `p(Λ_τ) = N⁻³ (c³ − c²r Yᵀ − c r² (Yᵀ)² + r³ (Yᵀ)³)`;
* `Tr (Yᵀ)^j = Tr Y^j`.

By `wexp` linearity (integrable by `integrable_weight_mul_trace_Ypow` with `j ≤ 3 ≤ 4d`) and
`wexp_trace_Ypow`, the real part is `N⁻³ (c³d − c²r u₁ − c r² u₂ + r³ u₃)`.  Then:
* `u_one` gives `c² r u₁ = c³ d`, since `r = 4d` (`rexp_cast`);
* `−c r² u₂ ≤ 0` (`u_nonneg`, `cW_pos`);
* `r³ u₃ ≤ 64 d³ c³ / (24 d²) = (8/3) c³ d` (`u_three_le`). -/
theorem re_wexp_trace_cubeMaj_le [NeZero d] :
    (wexp fun z : HE d => (cubeMaj d N' z).trace).re ≤
      8 / 3 * cW d ^ 3 * (d : ℝ) / ((N' : ℝ) + 1) ^ 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hc : 0 < cW d := UBInverseMomentsAux.cW_pos d
  have h1 : 1 ≤ rexp d := by unfold rexp; omega
  have h2 : 2 ≤ rexp d := by unfold rexp; omega
  have h3 : 3 ≤ rexp d := by unfold rexp; omega
  have htr : (fun z : HE d => (cubeMaj d N' z).trace) = fun z =>
      ((((N' : ℝ) + 1)⁻¹ ^ 3 : ℝ) : ℂ) *
        ((((cW d : ℂ) ^ 3 * (d : ℂ) -
            (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv z ^ 1).trace) -
            (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv z ^ 2).trace) +
            (rexp d : ℂ) ^ 3 * (Yinv z ^ 3).trace) := by
    funext z
    rw [cubeMaj_eq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose, Matrix.trace_transpose,
      Matrix.trace_transpose, pow_one]
    simp only [smul_eq_mul]
  have hint0 : Integrable (fun z : HE d => weight z • ((cW d : ℂ) ^ 3 * (d : ℂ))) :=
    (integrable_weight d).smul_const _
  have hint1 : Integrable (fun z : HE d =>
      weight z • ((cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv z ^ 1).trace)) :=
    UBMiddleProgramAux.integrable_const_mul _ (integrable_weight_mul_trace_Ypow h1)
  have hint2 : Integrable (fun z : HE d =>
      weight z • ((cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv z ^ 2).trace)) :=
    UBMiddleProgramAux.integrable_const_mul _ (integrable_weight_mul_trace_Ypow h2)
  have hint3 : Integrable (fun z : HE d =>
      weight z • ((rexp d : ℂ) ^ 3 * (Yinv z ^ 3).trace)) :=
    UBMiddleProgramAux.integrable_const_mul _ (integrable_weight_mul_trace_Ypow h3)
  have hint01 : Integrable (fun z : HE d =>
      weight z • ((cW d : ℂ) ^ 3 * (d : ℂ) -
        (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv z ^ 1).trace)) :=
    (hint0.sub hint1).congr (Filter.Eventually.of_forall fun z => (smul_sub _ _ _).symm)
  have hint012 : Integrable (fun z : HE d =>
      weight z • (((cW d : ℂ) ^ 3 * (d : ℂ) -
        (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv z ^ 1).trace) -
        (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv z ^ 2).trace)) :=
    (hint01.sub hint2).congr (Filter.Eventually.of_forall fun z => (smul_sub _ _ _).symm)
  have hinner :
      (wexp fun z : HE d =>
        ((((cW d : ℂ) ^ 3 * (d : ℂ) -
            (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv z ^ 1).trace) -
            (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv z ^ 2).trace) +
            (rexp d : ℂ) ^ 3 * (Yinv z ^ 3).trace)).re ≤
      8 / 3 * cW d ^ 3 * (d : ℝ) := by
    have hE :
        (wexp fun z : HE d =>
          ((((cW d : ℂ) ^ 3 * (d : ℂ) -
              (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv z ^ 1).trace) -
              (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv z ^ 2).trace) +
              (rexp d : ℂ) ^ 3 * (Yinv z ^ 3).trace)) =
        ((cW d ^ 3 * d - cW d ^ 2 * (rexp d : ℝ) * u d 1 -
          cW d * (rexp d : ℝ) ^ 2 * u d 2 + (rexp d : ℝ) ^ 3 * u d 3 : ℝ) : ℂ) := by
      rw [wexp_add hint012 hint3, wexp_sub hint01 hint2, wexp_sub hint0 hint1, wexp_const,
        wexp_const_mul, wexp_const_mul, wexp_const_mul,
        wexp_trace_Ypow, wexp_trace_Ypow, wexp_trace_Ypow]
      push_cast
      rfl
    rw [hE, Complex.ofReal_re, UBInverseMomentsAux.rexp_cast, u_one]
    have hcancel : cW d ^ 3 * d - cW d ^ 2 * (4 * d) * (cW d / 4) = 0 := by ring
    have hu2_nonneg : 0 ≤ cW d * (4 * d) ^ 2 * u d 2 :=
      mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) (u_nonneg d 2)
    have hu3 : u d 3 * (24 * d ^ 2) ≤ cW d ^ 3 :=
      (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hd 2))).1 (u_three_le d)
    have hmul3 : (4 * d) ^ 3 * u d 3 ≤ 8 / 3 * cW d ^ 3 * d := by
      calc (4 * d) ^ 3 * u d 3
          = (8 / 3 * d) * (u d 3 * (24 * d ^ 2)) := by ring
        _ ≤ (8 / 3 * d) * cW d ^ 3 := mul_le_mul_of_nonneg_left hu3 (by linarith)
        _ = 8 / 3 * cW d ^ 3 * d := by ring
    linarith
  rw [htr, wexp_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hle := mul_le_mul_of_nonneg_left hinner (pow_nonneg (by positivity : (0 : ℝ) ≤ ((N' : ℝ) + 1)⁻¹) 3)
  refine hle.trans_eq ?_
  rw [inv_pow, div_eq_mul_inv]
  ring

end LamMoments

end UBMomentsAAux

end

end Indefinite.UB
