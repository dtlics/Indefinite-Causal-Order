import Indefinite.TCFunCalc

/-!
# Auxiliary lemmas for `TDPortRemarks` (`TDPortRemarksA`)

Generic facts behind the known-`V` paragraph of Section 4.2 (`sections/ports.tex:102-119`,
coverage-audit gap TD-28): the functions `p(x) = √(1+x)` (`TC.pf`) and `f = 1/p` (`TC.ff`) of the
module `TCFunCalc`, applied by Mathlib's continuous functional calculus `cfc` to a Hermitian
matrix whose spectrum lies in `(-1, ∞)`.

* `neg_one_lt_of_norm_lt`: a Hermitian matrix of norm `< 1` has its spectrum in `(-1, ∞)` (the
  paper's `‖D‖ ≤ 1/4`, and `‖K‖ ≤ ‖D‖`, give this for `D` and `K = V†DV`);
* `cfc_pf_mul_self`: `p(A)² = I + A` (the Gram operator `I + K` of `U_B p(D) V`, l.110-111);
* `cfc_ff_mul_cfc_pf`, `cfc_pf_mul_cfc_ff`: `f(A) p(A) = p(A) f(A) = I` ("Writing `f=1/p`",
  l.113).

Conventions as in `TCFunCalcA`: `‖·‖` is the L2 operator norm (scope `Matrix.Norms.L2Operator`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Indefinite.TD

noncomputable section

namespace TDPortRemarksAux

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix of norm `< 1` has its spectrum in `(-1, ∞)`. -/
theorem neg_one_lt_of_norm_lt {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : ‖A‖ < 1) :
    ∀ x ∈ spectrum ℝ A, -1 < x := by
  intro x hx
  have hx' := TC.spectrum_subset_Icc hA le_rfl hx
  linarith [hx'.1]

/-- `p(A)² = I + A` for a Hermitian matrix `A` with spectrum in `(-1, ∞)`, where
`p(x) = √(1+x)` (`TC.pf`). -/
theorem cfc_pf_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x ∈ spectrum ℝ A, -1 < x) : cfc TC.pf A * cfc TC.pf A = 1 + A := by
  have h1 : (1 : Matrix n n ℂ) + A = cfc (fun x : ℝ => 1 + x) A := by
    rw [← TC.cfc_add_cfc, TC.cfc_const_eq hA, TC.cfc_id_eq hA, Complex.ofReal_one, one_smul]
  rw [TC.cfc_mul_cfc, h1]
  exact cfc_congr fun x hx => TC.pf_mul_self (h x hx).le

/-- `f(A) p(A) = I` for a Hermitian matrix `A` with spectrum in `(-1, ∞)`, where `f = 1/p`
(`TC.ff`). -/
theorem cfc_ff_mul_cfc_pf {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x ∈ spectrum ℝ A, -1 < x) : cfc TC.ff A * cfc TC.pf A = 1 :=
  calc cfc TC.ff A * cfc TC.pf A = cfc (fun x => TC.ff x * TC.pf x) A := TC.cfc_mul_cfc _ _ A
    _ = cfc (fun _ : ℝ => (1 : ℝ)) A := cfc_congr fun x hx => TC.ff_mul_pf (h x hx)
    _ = 1 := by rw [TC.cfc_const_eq hA, Complex.ofReal_one, one_smul]

/-- `p(A) f(A) = I` for a Hermitian matrix `A` with spectrum in `(-1, ∞)`. -/
theorem cfc_pf_mul_cfc_ff {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x ∈ spectrum ℝ A, -1 < x) : cfc TC.pf A * cfc TC.ff A = 1 :=
  calc cfc TC.pf A * cfc TC.ff A = cfc (fun x => TC.pf x * TC.ff x) A := TC.cfc_mul_cfc _ _ A
    _ = cfc (fun _ : ℝ => (1 : ℝ)) A := cfc_congr fun x hx => by
        rw [mul_comm]
        exact TC.ff_mul_pf (h x hx)
    _ = 1 := by rw [TC.cfc_const_eq hA, Complex.ofReal_one, one_smul]

end TDPortRemarksAux

end

end Indefinite.TD
