import Indefinite.UBWishartIBP
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Algebra.Order.Chebyshev

/-!
# Inverse moments of the middle ensemble (`UBInverseMoments`)

Paper: Appendix G (`decoder.tex`), §G.2 "Preparing the middle ports" (`sec:ub-ports`), last
paragraph. With `Y = τ⁻¹`, `u_j = E Tr Y^j`, `r = 4d` and `c = d² − 1 + rd`, the integration by
parts `(upper-ibp)` with `F = (Y^j)_{ij'}`, `H = E_{ij'}`, summed over `i, j'`, gives for
`j = 0, 1, 2`
`r u_{j+1} = (c − j) u_j + ∑_{t=1}^{j} E[(Tr Y^t)(Tr Y^{j+1−t})] ≤ c u_j + j d u_{j+1}`;
with `u_0 = d` this gives `u_j / d = O(d^j)` for `j ≤ 3`, and `g(x) = |x|^j` (`j = 2, 3`) in the
pinching–Jensen bound `E_B g(L) ≼ (1/d) E Tr g((c − rY)/N) · 1` proves `(upper-moment)`.

Plan: upper-bound outline §2.5 (B10, steps 1–6), §2.0 G7 (Chebyshev's sum inequality) and
§5.2 module 15 (`UBInverseMoments`); Tier C outline §5.5, row `UBInverseMoments`
("inverse-moment bounds"), and Part 7, P5 (FLAG-6: the paper's "Hölder" is Chebyshev's sum
inequality). No Part 4 resolution changes this module.

## Formal route

* `u d j := Re E[Tr Y^j]` (`u`; the expectation is real, `wexp_trace_Ypow`). The plan's `u j`
  takes `d` explicitly, since it cannot be inferred from `j`.
* **Recursion** (B10 steps 1–2, `moment_recursion`): `upper_ibp_Ypow` (`UBWishartIBP`) with
  `H = E_ab` summed over `a, b`, using `(Y^t E_ab Y^s)_{ab} = (Y^t)_{aa} (Y^s)_{bb}`,
  `Tr(Y E_ab) = Y_{ba}` and `Tr E_ab = δ_ab`; real parts.
* **Chebyshev** (G7, FLAG-6, `chebyshev_trace`): `Tr Y^t Tr Y^s ≤ d Tr Y^{t+s}` for `Y ≽ 0`
  (the plan assumes `Y ≻ 0`; positive semidefinite suffices). In expectation:
  `re_wexp_trace_mul_trace_le`. Hence `(r − jd) u_{j+1} ≤ (c − j) u_j` (`moment_step_le`, B10
  step 3) and `u_0 = d`, `u_1 = c/4`, `u_2 ≤ c²/(12d)`, `u_3 ≤ c³/(24d²)` (B10 step 4).
* **Second moment** (B10 step 5): `E Tr (c − rY)² = c² d − 2cr u_1 + r² u_2 ≤ c² d/3`.
* **Third moment** (B10 step 6): `|c − ry|³ ≤ (c − ry)² (c + ry)` for `y ≥ 0` gives, pointwise on
  the cone, `Tr |c − rY|³ ≤ c³ d − c² r Tr Y − c r² Tr Y² + r³ Tr Y³`
  (`UBInverseMomentsAux.trace_cfc_abs_cube_le`), hence `E Tr |c − rY|³ ≤ r³ u_3 ≤ (8/3) c³ d`.
  No integrability of `w · Tr |c − rY|³` is needed: if it fails the expectation is `0`
  (`UBInverseMomentsAux.wexp_of_not_integrable`) and the bound is trivial; otherwise use
  `UBInverseMomentsAux.re_wexp_le_re_wexp`.

## Contents

* helpers (namespace `UBInverseMomentsAux`): `rexp_cast` (`r = 4d` in `ℝ`), `cW_pos`,
  `wexp_of_not_integrable`, `re_wexp_le_re_wexp`, `trace_sq_smul_one_sub_smul`,
  `trace_cfc_abs_cube_le`, `trace_cfc_transpose`;
* integrability: `integrable_weight_mul_trace_Ypow`, `integrable_weight_mul_trace_Ypow_mul_trace`;
* the moments: `u`, `u_def`, `wexp_trace_Ypow`, `u_zero`, `u_nonneg`;
* **`chebyshev_trace`** (G7), `re_wexp_trace_mul_trace_le`;
* **`moment_recursion`** (B10, the paper's identity), `moment_step_le`;
* **`u_one`**, **`u_two_le`**, **`u_three_le`** (B10 step 4);
* **`second_moment_le`**: `Re E Tr (c·1 − r·Y)² ≤ c² d / 3`;
* **`third_moment_le`**: `Re E Tr |c·1 − r·Y|³ ≤ (8/3) c³ d`, with `|·|³` through `cfc`.

Notation: `r = rexp d = 4d` and `c = cW d = d² − 1 + rd = 5d² − 1` (`UBWishartA`; do not
`open Real` here, see the warning there); scalar matrices are written with complex scalars,
`(c : ℂ) • 1` (the convention of `TCFunCalcA`); `cfc` is Mathlib's continuous functional calculus
of Hermitian matrices (`Matrix.IsHermitian.instContinuousFunctionalCalculus`).

Edge cases: for `d = 0` every `u 0 j` is `0` (traces of `0 × 0` matrices) and `u_one` is false
(`cW 0 / 4 = −1/4`). `cW_pos`, `moment_recursion`, `moment_step_le`, `u_one`, `u_two_le`,
`u_three_le`, `second_moment_le` and `third_moment_le` assume `[NeZero d]` (the paper has
`d ≥ 2`); everything else holds for every `d` (the matrix lemmas `chebyshev_trace`,
`trace_sq_smul_one_sub_smul`, `trace_cfc_abs_cube_le`, `trace_cfc_transpose` for every finite
index type, including the empty one). `j = 0` is allowed in the recursion (empty sum). The
exponent conditions `t + s ≤ rexp d` are the integrability conditions of
`integrable_weight_mul_Ypow_apply_mul` (without them `re_wexp_trace_mul_trace_le` could fail by
the Bochner convention).

Consumers: `UBMoments` (B9c/B11). Pinching–Jensen there gives `Re E Tr g(Λ_τ)` with
`Λ_τ = (c·1 − r·Yᵀ)/N`; the transpose is removed with `UBInverseMomentsAux.trace_cfc_transpose`
(or `Matrix.trace_transpose` for `g = x²`), the factor `1/N` with `cfc_comp_smul`, and then
`second_moment_le` (`g = x²`) and `third_moment_le` (`g = |x|³`) apply; `c < 5d²` is `cW_eq`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Indefinite.UB

noncomputable section

variable {d : ℕ}

/-! ### Helpers -/

namespace UBInverseMomentsAux

/-- `r = 4d` as a real number. -/
theorem rexp_cast (d : ℕ) : (rexp d : ℝ) = 4 * d := by
  simp only [rexp, Nat.cast_mul, Nat.cast_ofNat]

/-- `c = 5d² − 1 > 0` for `d ≥ 1`. -/
theorem cW_pos (d : ℕ) [NeZero d] : 0 < cW d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  rw [cW_eq]
  nlinarith

/-- Bochner convention: `E[F] = 0` when `w F` is not integrable. -/
theorem wexp_of_not_integrable {F : HE d → ℂ} (h : ¬ Integrable (fun x => weight x • F x)) :
    wexp F = 0 := by
  rw [wexp_def, integral_undef h, smul_zero]

/-- Monotonicity of the real part of the expectation (integrable `w F`, `w G`; only the values on
the cone matter). -/
theorem re_wexp_le_re_wexp {F G : HE d → ℂ} (hF : Integrable (fun x => weight x • F x))
    (hG : Integrable (fun x => weight x • G x)) (h : ∀ x ∈ posCone d, (F x).re ≤ (G x).re) :
    (wexp F).re ≤ (wexp G).re := by
  have key : ∀ H : HE d → ℂ, Integrable (fun x => weight x • H x) →
      (wexp H).re = (Zc d)⁻¹ * ∫ x, weight x * (H x).re := by
    intro H hH
    have h1 := integral_re hH
    simp only [RCLike.re_to_complex, Complex.smul_re, smul_eq_mul] at h1
    rw [wexp_def, Complex.smul_re, smul_eq_mul, h1]
  have hF' : Integrable (fun x => weight x * (F x).re) := by
    simpa only [RCLike.re_to_complex, Complex.smul_re, smul_eq_mul] using hF.re
  have hG' : Integrable (fun x => weight x * (G x).re) := by
    simpa only [RCLike.re_to_complex, Complex.smul_re, smul_eq_mul] using hG.re
  rw [key F hF, key G hG]
  refine mul_le_mul_of_nonneg_left (integral_mono hF' hG' fun x => ?_)
    (inv_nonneg.2 (Zc_pos d).le)
  by_cases hx : x ∈ posCone d
  · exact mul_le_mul_of_nonneg_left (h x hx) (weight_nonneg x)
  · simp only [weight_of_notMem hx, zero_mul, le_refl]

/-- `Tr (c·1 − r·Y)² = c² n − 2cr Tr Y + r² Tr Y²` (B10 step 5, pointwise). -/
theorem trace_sq_smul_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Matrix n n ℂ) (c r : ℂ) :
    ((c • (1 : Matrix n n ℂ) - r • Y) ^ 2).trace =
      c ^ 2 * Fintype.card n - 2 * c * r * Y.trace + r ^ 2 * (Y ^ 2).trace := by
  simp only [sq, sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

/-- Integrability of `w · F` survives multiplying `F` by a constant. -/
private theorem integrable_weight_const_mul (c : ℂ) {F : HE d → ℂ}
    (h : Integrable (fun x => weight x • F x)) :
    Integrable (fun x => weight x • (c * F x)) :=
  (h.const_mul c).congr (Filter.Eventually.of_forall fun x => mul_smul_comm (weight x) c (F x))

/-- The trace of `cfc f A` is the sum of `f` over the eigenvalues. -/
private theorem trace_cfc {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change ((hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- The real part of `Tr A^k` is the sum of the `k`-th powers of the eigenvalues of Hermitian `A`. -/
private theorem trace_pow_re {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have htr : (A ^ k).trace = ∑ i, ((hA.eigenvalues i ^ k : ℝ) : ℂ) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply]
    change ((hA.eigenvectorUnitary : Matrix n n ℂ) * _ *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ).trace = _
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.pow_apply, Function.comp_apply]
    exact (Complex.ofReal_pow (hA.eigenvalues i) k).symm
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Entry `(a, b)` of `A * E_ab * B` is `A_{aa} B_{bb}`. -/
private theorem mul_single_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (a b : n) :
    (A * Matrix.single a b (1 : ℂ) * B) a b = A a a * B b b := by
  simp [Matrix.mul_apply, Matrix.single, ite_and]

/-- **B10 step 6, pointwise.** For `Y ≽ 0` and `c, r ≥ 0`:
`Tr |c·1 − r·Y|³ ≤ c³ n − c² r Tr Y − c r² Tr Y² + r³ Tr Y³` (real parts), with `|·|³` through
`cfc`.

Proof sketch: with the eigenvalues `y_i ≥ 0` of `Y` (`Matrix.PosSemidef.eigenvalues_nonneg`),
`c·1 − r·Y = cfc (fun y => c − r y) Y` (`cfc_sub`, `cfc_const`, `cfc_const_mul`, `cfc_id`), so
`cfc |·|³ (c·1 − r·Y) = cfc (fun y => |c − r y|³) Y` (`cfc_comp`), whose trace is
`∑_i |c − r y_i|³` (`Matrix.IsHermitian.cfc_eq`, cyclicity of the trace; as `TC.trace_cfc`),
and `Tr Y^k = ∑_i y_i^k` (`cfc_pow`). For `y ≥ 0`: `|c − ry| ≤ c + ry`, so
`|c − ry|³ = (c − ry)² |c − ry| ≤ (c − ry)² (c + ry) = c³ − c²ry − cr²y² + r³y³`; sum over `i`. -/
theorem trace_cfc_abs_cube_le {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}
    (hY : Y.PosSemidef) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (cfc (fun t : ℝ => |t| ^ 3) ((c : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • Y)).trace.re ≤
      c ^ 3 * Fintype.card n - c ^ 2 * r * Y.trace.re - c * r ^ 2 * (Y ^ 2).trace.re +
        r ^ 3 * (Y ^ 3).trace.re := by
  have hYh : Y.IsHermitian := hY.isHermitian
  have hlin : (c : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • Y = cfc (fun y : ℝ => c - r * y) Y := by
    rw [hYh.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hU : (hYh.eigenvectorUnitary : Matrix n n ℂ) *
        (hYh.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem hYh.eigenvectorUnitary.2
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun y : ℝ => c - r * y) ∘ hYh.eigenvalues) =
        (c : ℂ) • (1 : Matrix n n ℂ) -
          (r : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hYh.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Complex.ofReal_sub, Complex.ofReal_mul]
      · simp [hij]
    have hYeq : Y = (hYh.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hYh.eigenvalues) *
        (hYh.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hYh.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    rw [hdiag]
    change (c : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • Y =
      (hYh.eigenvectorUnitary : Matrix n n ℂ) *
        ((c : ℂ) • (1 : Matrix n n ℂ) -
          (r : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hYh.eigenvalues)) *
        (hYh.eigenvectorUnitary : Matrix n n ℂ)ᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU, ← hYeq]
  have hcomp : cfc (fun t : ℝ => |t| ^ 3) ((c : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • Y) =
      cfc (fun y : ℝ => |c - r * y| ^ 3) Y := by
    rw [hlin]
    exact (cfc_comp (fun t : ℝ => |t| ^ 3) (fun y : ℝ => c - r * y) Y hYh.isSelfAdjoint
      ((Y.finite_real_spectrum.image _).continuousOn _)
      (Y.finite_real_spectrum.continuousOn _)).symm
  have hlhs : (cfc (fun t : ℝ => |t| ^ 3) ((c : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • Y)).trace.re =
      ∑ i, |c - r * hYh.eigenvalues i| ^ 3 := by
    rw [hcomp, trace_cfc hYh, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hrhs : c ^ 3 * Fintype.card n - c ^ 2 * r * Y.trace.re - c * r ^ 2 * (Y ^ 2).trace.re +
      r ^ 3 * (Y ^ 3).trace.re =
      ∑ i, (c ^ 3 - c ^ 2 * r * hYh.eigenvalues i - c * r ^ 2 * hYh.eigenvalues i ^ 2 +
        r ^ 3 * hYh.eigenvalues i ^ 3) := by
    have h1 : Y.trace.re = ∑ i, hYh.eigenvalues i := by
      simpa [pow_one] using trace_pow_re hYh 1
    rw [h1, trace_pow_re hYh 2, trace_pow_re hYh 3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun i _ => ?_
  have hy : 0 ≤ hYh.eigenvalues i := hY.eigenvalues_nonneg i
  have habs : |c - r * hYh.eigenvalues i| ≤ c + r * hYh.eigenvalues i :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  calc |c - r * hYh.eigenvalues i| ^ 3
      = |c - r * hYh.eigenvalues i| ^ 2 * |c - r * hYh.eigenvalues i| := by ring
    _ = (c - r * hYh.eigenvalues i) ^ 2 * |c - r * hYh.eigenvalues i| := by rw [sq_abs]
    _ ≤ (c - r * hYh.eigenvalues i) ^ 2 * (c + r * hYh.eigenvalues i) :=
        mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    _ = c ^ 3 - c ^ 2 * r * hYh.eigenvalues i - c * r ^ 2 * hYh.eigenvalues i ^ 2 +
          r ^ 3 * hYh.eigenvalues i ^ 3 := by ring

/-- The trace of `cfc f` is invariant under transposition (for `UBMoments`, where the
pinching–Jensen bound produces `Tr g((c·1 − r·Yᵀ)/N)`).

Proof sketch: for Hermitian `A`, `Aᵀ = A.map star`; `M ↦ M.map star` is a continuous
`ℝ`-star-algebra homomorphism of `Matrix n n ℂ`, so `cfc f (A.map star) = (cfc f A).map star`
(`StarAlgHomClass.map_cfc`; cf. `TCFunCalcAAux.map_cfc_aux`), and
`Tr (M.map star) = star (Tr M)`, while `Tr (cfc f A)` is real. (Alternatively: `Aᵀ` and `A` have
the same characteristic polynomial, `Matrix.charpoly_transpose`, hence the same eigenvalues with
multiplicity.) -/
theorem trace_cfc_transpose {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) : (cfc f Aᵀ).trace = (cfc f A).trace := by
  have hAT : Aᵀ.IsHermitian := by
    change (Aᵀ)ᴴ = Aᵀ
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have h := congr_fun (congr_fun hA.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  have heig : hAT.eigenvalues = hA.eigenvalues :=
    (hAT.eigenvalues_eq_eigenvalues_iff hA).2 (Matrix.charpoly_transpose A)
  rw [trace_cfc hAT f, trace_cfc hA f, heig]

end UBInverseMomentsAux

open UBInverseMomentsAux

/-! ### Integrability of traces of powers of `Y` -/

/-- `w · Tr Y^j` is integrable for `j ≤ r` (sum of `integrable_weight_mul_Ypow_apply`). -/
theorem integrable_weight_mul_trace_Ypow {j : ℕ} (hj : j ≤ rexp d) :
    Integrable (fun x : HE d => weight x • (Yinv x ^ j).trace) := by
  refine (integrable_finsetSum Finset.univ fun a _ =>
    integrable_weight_mul_Ypow_apply (d := d) hj a a).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Matrix.trace, Matrix.diag, Finset.smul_sum]

/-- `w · Tr Y^t Tr Y^s` is integrable for `t + s ≤ r` (double sum of
`integrable_weight_mul_Ypow_apply_mul`). -/
theorem integrable_weight_mul_trace_Ypow_mul_trace {t s : ℕ} (hts : t + s ≤ rexp d) :
    Integrable (fun x : HE d => weight x • ((Yinv x ^ t).trace * (Yinv x ^ s).trace)) := by
  refine (integrable_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ =>
      integrable_weight_mul_Ypow_apply_mul (d := d) hts a a b b).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum, Finset.smul_sum]

/-! ### The inverse moments `u_j = E Tr Y^j` -/

/-- **B10: the inverse moments** `u_j = E Tr Y^j` (the paper's `u_j`, real part of the complex
expectation; the expectation itself is real, `wexp_trace_Ypow`). -/
def u (d j : ℕ) : ℝ := (wexp fun x : HE d => (Yinv x ^ j).trace).re

theorem u_def (d j : ℕ) : u d j = (wexp fun x : HE d => (Yinv x ^ j).trace).re :=
  rfl

/-- The expectation of `Tr Y^j` is real: `E Tr Y^j = u_j` (`star_wexp`; `Y^j` is Hermitian). -/
theorem wexp_trace_Ypow (d j : ℕ) :
    (wexp fun x : HE d => (Yinv x ^ j).trace) = (u d j : ℂ) := by
  have h : star (wexp fun x : HE d => (Yinv x ^ j).trace) =
      wexp fun x : HE d => (Yinv x ^ j).trace := by
    rw [star_wexp]
    congr 1
    funext x
    rw [← Matrix.trace_conjTranspose, ((Yinv_isHermitian x).pow j).eq]
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- **B10: `u_0 = E Tr 1 = d`.** -/
theorem u_zero (d : ℕ) : u d 0 = d := by
  simp only [u, pow_zero, Matrix.trace_one, Fintype.card_fin, wexp_const, Complex.natCast_re]

/-- `u_j ≥ 0`: on the cone `Y ≻ 0`, so `Tr Y^j ≥ 0` (`wexp_nonneg`). -/
theorem u_nonneg (d j : ℕ) : 0 ≤ u d j := by
  have h : 0 ≤ wexp fun x : HE d => (Yinv x ^ j).trace :=
    wexp_nonneg fun x hx => ((Yinv_posDef hx).posSemidef.pow j).trace_nonneg
  exact (Complex.nonneg_iff.1 h).1

/-! ### Chebyshev's sum inequality (G7, FLAG-6) -/

/-- **G7, Chebyshev's sum inequality for traces** (FLAG-6: the paper's "Hölder"): for `Y ≽ 0`
on an `n`-element index type, `Tr Y^t · Tr Y^s ≤ n Tr Y^{t+s}` (real parts). The plan assumes
`Y ≻ 0`; positive semidefinite suffices.

Proof sketch: with the eigenvalues `y_i ≥ 0` of `Y` (`Matrix.PosSemidef.eigenvalues_nonneg`),
`Tr Y^k = ∑_i y_i^k` (spectral theorem `Matrix.IsHermitian.spectral_theorem`, or `cfc_pow` and the
trace of `cfc`); `i ↦ y_i^t` and `i ↦ y_i^s` monovary (`pow_le_pow_left₀`, and
`y_i^s < y_k^s → y_i < y_k` for `s ≥ 1`; for `s = 0` there is nothing to check), so
`Monovary.sum_mul_sum_le_card_mul_sum` applies, with `y^t y^s = y^{t+s}` (`pow_add`). -/
theorem chebyshev_trace {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}
    (hY : Y.PosSemidef) (t s : ℕ) :
    (Y ^ t).trace.re * (Y ^ s).trace.re ≤ Fintype.card n * (Y ^ (t + s)).trace.re := by
  have hYh : Y.IsHermitian := hY.isHermitian
  rw [trace_pow_re hYh t, trace_pow_re hYh s, trace_pow_re hYh (t + s)]
  simp_rw [pow_add]
  have hmono : Monovary (fun i => hYh.eigenvalues i ^ t) (fun i => hYh.eigenvalues i ^ s) := by
    intro i j hij
    have hle : hYh.eigenvalues i ≤ hYh.eigenvalues j := by
      by_contra h
      exact not_lt.2 (pow_le_pow_left₀ (hY.eigenvalues_nonneg j) (le_of_not_ge h) s) hij
    exact pow_le_pow_left₀ (hY.eigenvalues_nonneg i) hle t
  exact hmono.sum_mul_sum_le_card_mul_sum

/-- **Chebyshev in expectation**: `Re E[Tr Y^t Tr Y^s] ≤ d u_{t+s}` for `t + s ≤ r`.

Proof sketch: `re_wexp_le_re_wexp` with `G x = d · Tr Y^{t+s}`; integrability from
`integrable_weight_mul_trace_Ypow_mul_trace` and `integrable_weight_mul_trace_Ypow` (times a
constant); on the cone the traces are real (`Matrix.PosSemidef.trace_nonneg`, `Complex.nonneg_iff`),
so `Re(Tr Y^t Tr Y^s) = Re Tr Y^t · Re Tr Y^s ≤ d Re Tr Y^{t+s}` (`chebyshev_trace` with
`(Yinv_posDef hx).posSemidef`, `Fintype.card_fin`); finally `wexp_const_mul`. -/
theorem re_wexp_trace_mul_trace_le {t s : ℕ} (hts : t + s ≤ rexp d) :
    (wexp fun x : HE d => (Yinv x ^ t).trace * (Yinv x ^ s).trace).re ≤ d * u d (t + s) := by
  have hF : Integrable (fun x : HE d => weight x • ((Yinv x ^ t).trace * (Yinv x ^ s).trace)) :=
    integrable_weight_mul_trace_Ypow_mul_trace hts
  have hG : Integrable (fun x : HE d => weight x • ((d : ℂ) * (Yinv x ^ (t + s)).trace)) :=
    integrable_weight_const_mul (d : ℂ) (integrable_weight_mul_trace_Ypow hts)
  have hpt : ∀ x ∈ posCone d,
      ((Yinv x ^ t).trace * (Yinv x ^ s).trace).re ≤ ((d : ℂ) * (Yinv x ^ (t + s)).trace).re := by
    intro x hx
    have hY : (Yinv x).PosSemidef := (Yinv_posDef hx).posSemidef
    have ht_im : (Yinv x ^ t).trace.im = 0 :=
      (Complex.nonneg_iff.1 (hY.pow t).trace_nonneg).2.symm
    have hs_im : (Yinv x ^ s).trace.im = 0 :=
      (Complex.nonneg_iff.1 (hY.pow s).trace_nonneg).2.symm
    rw [Complex.mul_re, ht_im, hs_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    simpa only [Fintype.card_fin] using chebyshev_trace hY t s
  have hle := re_wexp_le_re_wexp hF hG hpt
  rw [wexp_const_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] at hle
  exact hle

/-! ### The recursion (B10) -/

/-- **B10, the paper's identity** (`j = 0, 1, 2`):
`r u_{j+1} = (c − j) u_j + ∑_{t=1}^{j} Re E[Tr Y^t · Tr Y^{j+1−t}]`.

Proof sketch: for each `a, b`, `upper_ibp_Ypow hj a b (Matrix.single a b 1)`
(`UBWishartIBP`), with `Tr E_ab = δ_ab` (`Matrix.trace_single_eq_same`,
`Matrix.trace_single_eq_of_ne`), `(Y^t E_ab Y^s)_{ab} = (Y^t)_{aa} (Y^s)_{bb}` (`Matrix.mul_apply`,
`Matrix.mul_single_apply_same`) and `Tr(Y E_ab) = Y_{ba}` (`Matrix.trace_mul_single`); sum over
`a, b` and recombine the expectations (`wexp_sum`, `wexp_const_mul`; the summands are integrable
by `integrable_weight_mul_Ypow_apply` and `integrable_weight_mul_Ypow_apply_mul`, all exponents
`≤ j + 1 ≤ 3 ≤ rexp d`): `∑_{ab} (Y^j)_{ab} δ_ab = Tr Y^j`,
`∑_{ab} (Y^t)_{aa} (Y^s)_{bb} = Tr Y^t Tr Y^s`, `∑_{ab} Y_{ba} (Y^j)_{ab} = Tr Y^{j+1}`. This gives
`j E Tr Y^j − ∑_t E[Tr Y^t Tr Y^{j+1−t}] = c E Tr Y^j − r E Tr Y^{j+1}`; take real parts
(`c, r, j` real). -/
theorem moment_recursion [NeZero d] {j : ℕ} (hj : j ≤ 2) :
    (rexp d : ℝ) * u d (j + 1) =
      (cW d - j) * u d j +
        ∑ t ∈ Finset.Icc 1 j,
          (wexp fun x : HE d => (Yinv x ^ t).trace * (Yinv x ^ (j + 1 - t)).trace).re := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hj_le : j ≤ rexp d := by unfold rexp; omega
  have h1j_le : 1 + j ≤ rexp d := by unfold rexp; omega
  have hsum :
      ∑ a : Fin d, ∑ b : Fin d,
        ((j : ℂ) * (Matrix.single a b (1 : ℂ)).trace * wexp (fun x => (Yinv x ^ j) a b) -
          ∑ t ∈ Finset.Icc 1 j,
            wexp (fun x => (Yinv x ^ t * Matrix.single a b (1 : ℂ) * Yinv x ^ (j + 1 - t) :
              Matrix (Fin d) (Fin d) ℂ) a b)) =
      ∑ a : Fin d, ∑ b : Fin d,
        ((cW d : ℂ) * (Matrix.single a b (1 : ℂ)).trace * wexp (fun x => (Yinv x ^ j) a b) -
          (rexp d : ℂ) *
            wexp (fun x => (Yinv x * Matrix.single a b (1 : ℂ)).trace * (Yinv x ^ j) a b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact upper_ibp_Ypow (d := d) hj a b (Matrix.single a b (1 : ℂ))
  have htr_j :
      ∑ a : Fin d, ∑ b : Fin d,
        (Matrix.single a b (1 : ℂ)).trace * wexp (fun x => (Yinv x ^ j) a b) =
      (u d j : ℂ) := by
    have hdiag : ∀ a : Fin d,
        (∑ b : Fin d, (Matrix.single a b (1 : ℂ)).trace * wexp (fun x => (Yinv x ^ j) a b)) =
        wexp (fun x => (Yinv x ^ j) a a) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        rw [Matrix.trace_single_eq_of_ne a b (1 : ℂ) hba.symm, zero_mul]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    simp_rw [hdiag]
    rw [← wexp_sum Finset.univ (fun a _ => integrable_weight_mul_Ypow_apply hj_le a a)]
    exact wexp_trace_Ypow d j
  have htr_prod :
      ∑ a : Fin d, ∑ b : Fin d, ∑ t ∈ Finset.Icc 1 j,
        wexp (fun x => (Yinv x ^ t * Matrix.single a b (1 : ℂ) * Yinv x ^ (j + 1 - t) :
          Matrix (Fin d) (Fin d) ℂ) a b) =
      ∑ t ∈ Finset.Icc 1 j,
        wexp (fun x : HE d => (Yinv x ^ t).trace * (Yinv x ^ (j + 1 - t)).trace) := by
    have hswap :
        (∑ a : Fin d, ∑ b : Fin d, ∑ t ∈ Finset.Icc 1 j,
          wexp (fun x => (Yinv x ^ t * Matrix.single a b (1 : ℂ) * Yinv x ^ (j + 1 - t) :
            Matrix (Fin d) (Fin d) ℂ) a b)) =
        ∑ t ∈ Finset.Icc 1 j, ∑ a : Fin d, ∑ b : Fin d,
          wexp (fun x => (Yinv x ^ t) a a * (Yinv x ^ (j + 1 - t)) b b) := by
      trans (∑ a : Fin d, ∑ t ∈ Finset.Icc 1 j, ∑ b : Fin d,
          wexp (fun x => (Yinv x ^ t * Matrix.single a b (1 : ℂ) * Yinv x ^ (j + 1 - t) :
            Matrix (Fin d) (Fin d) ℂ) a b))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        congr 1
        funext x
        exact mul_single_mul_apply (Yinv x ^ t) (Yinv x ^ (j + 1 - t)) a b
    rw [hswap]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t + (j + 1 - t) ≤ rexp d := by
      have ht1 := (Finset.mem_Icc.1 ht).1
      have ht2 := (Finset.mem_Icc.1 ht).2
      unfold rexp
      omega
    have hinner : ∀ a : Fin d,
        (∑ b : Fin d, wexp (fun x => (Yinv x ^ t) a a * (Yinv x ^ (j + 1 - t)) b b)) =
        wexp (fun x => ∑ b : Fin d, (Yinv x ^ t) a a * (Yinv x ^ (j + 1 - t)) b b) := fun a =>
      (wexp_sum Finset.univ fun b _ => integrable_weight_mul_Ypow_apply_mul hts a a b b).symm
    simp_rw [hinner]
    have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x : HE d =>
          weight x • ∑ b : Fin d, (Yinv x ^ t) a a * (Yinv x ^ (j + 1 - t)) b b) := by
      intro a _
      refine (integrable_finsetSum Finset.univ fun b _ =>
        integrable_weight_mul_Ypow_apply_mul hts a a b b).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Finset.smul_sum]
    rw [← wexp_sum Finset.univ hint_a]
    congr 1
    funext x
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  have htr_j1 :
      ∑ a : Fin d, ∑ b : Fin d,
        wexp (fun x => (Yinv x * Matrix.single a b (1 : ℂ)).trace * (Yinv x ^ j) a b) =
      (u d (j + 1) : ℂ) := by
    have hpt : ∀ a b : Fin d,
        (fun x : HE d => (Yinv x * Matrix.single a b (1 : ℂ)).trace * (Yinv x ^ j) a b) =
        (fun x : HE d => (Yinv x ^ 1) b a * (Yinv x ^ j) a b) := by
      intro a b
      funext x
      rw [Matrix.trace_mul_single, pow_one]
      simp
    simp_rw [hpt]
    have hinner : ∀ a : Fin d,
        (∑ b : Fin d, wexp (fun x => (Yinv x ^ 1) b a * (Yinv x ^ j) a b)) =
        wexp (fun x => ∑ b : Fin d, (Yinv x ^ 1) b a * (Yinv x ^ j) a b) := fun a =>
      (wexp_sum Finset.univ fun b _ => integrable_weight_mul_Ypow_apply_mul h1j_le b a a b).symm
    simp_rw [hinner]
    have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x : HE d =>
          weight x • ∑ b : Fin d, (Yinv x ^ 1) b a * (Yinv x ^ j) a b) := by
      intro a _
      refine (integrable_finsetSum Finset.univ fun b _ =>
        integrable_weight_mul_Ypow_apply_mul h1j_le b a a b).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Finset.smul_sum]
    rw [← wexp_sum Finset.univ hint_a, ← wexp_trace_Ypow d (j + 1)]
    congr 1
    funext x
    rw [Finset.sum_comm]
    simp only [pow_one]
    rw [pow_succ']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [Finset.sum_sub_distrib] at hsum
  rw [htr_prod] at hsum
  simp only [mul_assoc, ← Finset.mul_sum] at hsum
  rw [htr_j, htr_j1] at hsum
  have hre := congrArg Complex.re hsum
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, mul_zero, sub_zero] at hre
  linarith

/-- **B10 step 3**: `(r − j d) u_{j+1} ≤ (c − j) u_j` for `j ≤ 2` (`moment_recursion`, and each of
the `j` terms of the sum is at most `d u_{j+1}` by `re_wexp_trace_mul_trace_le`, since
`t + (j + 1 − t) = j + 1 ≤ 3 ≤ rexp d`; `Finset.sum_le_sum`, `Nat.card_Icc`). -/
theorem moment_step_le [NeZero d] {j : ℕ} (hj : j ≤ 2) :
    ((rexp d : ℝ) - j * d) * u d (j + 1) ≤ (cW d - j) * u d j := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hrec := moment_recursion (d := d) hj
  have hsum :
      ∑ t ∈ Finset.Icc 1 j,
        (wexp fun x : HE d => (Yinv x ^ t).trace * (Yinv x ^ (j + 1 - t)).trace).re ≤
      (j : ℝ) * ((d : ℝ) * u d (j + 1)) := by
    calc ∑ t ∈ Finset.Icc 1 j,
          (wexp fun x : HE d => (Yinv x ^ t).trace * (Yinv x ^ (j + 1 - t)).trace).re
        ≤ ∑ _t ∈ Finset.Icc 1 j, (d : ℝ) * u d (j + 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 := (Finset.mem_Icc.1 ht).1
          have ht2 := (Finset.mem_Icc.1 ht).2
          have hadd : t + (j + 1 - t) = j + 1 := by omega
          have hts : t + (j + 1 - t) ≤ rexp d := by unfold rexp; omega
          have h := re_wexp_trace_mul_trace_le (d := d) hts
          rwa [hadd] at h
      _ = (j : ℝ) * ((d : ℝ) * u d (j + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [sub_mul, mul_assoc]
  linarith

/-- **B10 step 4: `u_1 = c/4`** (the recursion with `j = 0`: `r u_1 = c u_0 = c d`, `r = 4d`). -/
theorem u_one (d : ℕ) [NeZero d] : u d 1 = cW d / 4 := by
  have h := moment_recursion (d := d) (j := 0) (Nat.zero_le 2)
  rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, u_zero, rexp_cast] at h
  simp only [Nat.cast_zero, sub_zero, add_zero, zero_add] at h
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h2 : (d : ℝ) * (4 * u d 1 - cW d) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hd
  · linarith

/-- **B10 step 4: `u_2 ≤ c²/(12d)`** (`3d u_2 ≤ (c − 1) u_1 ≤ c²/4`). -/
theorem u_two_le (d : ℕ) [NeZero d] : u d 2 ≤ cW d ^ 2 / (12 * d) := by
  have h : ((rexp d : ℝ) - 1 * d) * u d 2 ≤ (cW d - 1) * u d 1 := by
    exact_mod_cast moment_step_le (d := d) (j := 1) (by norm_num)
  rw [rexp_cast, u_one] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc := cW_pos d
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **B10 step 4: `u_3 ≤ c³/(24d²)`** (`2d u_3 ≤ (c − 2) u_2 ≤ c u_2 ≤ c³/(12d)`). -/
theorem u_three_le (d : ℕ) [NeZero d] : u d 3 ≤ cW d ^ 3 / (24 * d ^ 2) := by
  have h : ((rexp d : ℝ) - 2 * d) * u d 3 ≤ (cW d - 2) * u d 2 := by
    exact_mod_cast moment_step_le (d := d) (j := 2) le_rfl
  rw [rexp_cast] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc := cW_pos d
  have h2 : u d 2 * (12 * d) ≤ cW d ^ 2 := by
    have := u_two_le d
    rwa [le_div_iff₀ (by linarith)] at this
  have h3 : 2 * d * u d 3 ≤ cW d * u d 2 := by
    linarith [u_nonneg d 2]
  have h4 : 12 * d * (2 * d * u d 3) ≤ 12 * d * (cW d * u d 2) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : cW d * (u d 2 * (12 * d)) ≤ cW d * cW d ^ 2 :=
    mul_le_mul_of_nonneg_left h2 hc.le
  rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hd 2))]
  linarith [h4, h5]

/-! ### The second and third moments of `c − rY` (B10 steps 5–6, for B11) -/

/-- **B10 step 5, the second moment**: `Re E Tr (c·1 − r·Y)² ≤ c² d / 3`.

Proof sketch: pointwise `Tr (c·1 − r·Y)² = c² d − 2cr Tr Y + r² Tr Y²`
(`trace_sq_smul_one_sub_smul`); split the expectation (`wexp_add`, `wexp_sub`, `wexp_const`,
`wexp_const_mul`, `integrable_weight_mul_trace_Ypow`): `c² d − 2cr u_1 + r² u_2`
(`wexp_trace_Ypow` or real parts). With `r u_1 = c d` (`u_one`, `rexp_cast`) this is
`−c² d + r² u_2 ≤ −c² d + 16 d² · c²/(12d) = c² d / 3` (`u_two_le`). -/
theorem second_moment_le (d : ℕ) [NeZero d] :
    (wexp fun x : HE d =>
        (((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x) ^ 2).trace).re ≤
      cW d ^ 2 * d / 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 : 1 ≤ rexp d := by unfold rexp; omega
  have h2 : 2 ≤ rexp d := by unfold rexp; omega
  have hint0 : Integrable (fun x : HE d => weight x • ((cW d : ℂ) ^ 2 * (d : ℂ))) :=
    integrable_weight_mul_of_le (C := ‖(cW d : ℂ) ^ 2 * (d : ℂ)‖) (fun _ _ => le_rfl)
      aestronglyMeasurable_const
  have hint1 : Integrable (fun x : HE d =>
      weight x • (2 * (cW d : ℂ) * (rexp d : ℂ) * (Yinv x ^ 1).trace)) :=
    integrable_weight_const_mul _ (integrable_weight_mul_trace_Ypow h1)
  have hint2 : Integrable (fun x : HE d =>
      weight x • ((rexp d : ℂ) ^ 2 * (Yinv x ^ 2).trace)) :=
    integrable_weight_const_mul _ (integrable_weight_mul_trace_Ypow h2)
  have hint01 : Integrable (fun x : HE d =>
      weight x • ((cW d : ℂ) ^ 2 * (d : ℂ) -
        2 * (cW d : ℂ) * (rexp d : ℂ) * (Yinv x ^ 1).trace)) :=
    (hint0.sub hint1).congr (Filter.Eventually.of_forall fun x => (smul_sub _ _ _).symm)
  have heq :
      (wexp fun x : HE d =>
        (((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x) ^ 2).trace) =
      (cW d : ℂ) ^ 2 * (d : ℂ) - 2 * (cW d : ℂ) * (rexp d : ℂ) * (u d 1 : ℂ) +
        (rexp d : ℂ) ^ 2 * (u d 2 : ℂ) := by
    have hfun :
        (fun x : HE d =>
          (((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x) ^ 2).trace) =
        fun x : HE d =>
          ((cW d : ℂ) ^ 2 * (d : ℂ) - 2 * (cW d : ℂ) * (rexp d : ℂ) * (Yinv x ^ 1).trace) +
            (rexp d : ℂ) ^ 2 * (Yinv x ^ 2).trace := by
      funext x
      rw [trace_sq_smul_one_sub_smul, Fintype.card_fin, pow_one]
    rw [hfun, wexp_add hint01 hint2, wexp_sub hint0 hint1, wexp_const,
      wexp_const_mul, wexp_const_mul, wexp_trace_Ypow, wexp_trace_Ypow]
  have hre :
      (wexp fun x : HE d =>
        (((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x) ^ 2).trace).re =
      cW d ^ 2 * d - 2 * cW d * (rexp d : ℝ) * u d 1 + (rexp d : ℝ) ^ 2 * u d 2 := by
    have hcast :
        (cW d : ℂ) ^ 2 * (d : ℂ) - 2 * (cW d : ℂ) * (rexp d : ℂ) * (u d 1 : ℂ) +
          (rexp d : ℂ) ^ 2 * (u d 2 : ℂ) =
        ((cW d ^ 2 * d - 2 * cW d * (rexp d : ℝ) * u d 1 + (rexp d : ℝ) ^ 2 * u d 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, hcast, Complex.ofReal_re]
  rw [hre, rexp_cast, u_one]
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hu2 : u d 2 * (12 * d) ≤ cW d ^ 2 := (le_div_iff₀ (by linarith)).1 (u_two_le d)
  have hmul : (4 * d) ^ 2 * u d 2 ≤ 4 / 3 * cW d ^ 2 * d := by
    calc (4 * d) ^ 2 * u d 2
        = (4 / 3 * d) * (u d 2 * (12 * d)) := by ring
      _ ≤ (4 / 3 * d) * cW d ^ 2 := mul_le_mul_of_nonneg_left hu2 (by linarith)
      _ = 4 / 3 * cW d ^ 2 * d := by ring
  have hcancel : cW d ^ 2 * d - 2 * cW d * (4 * d) * (cW d / 4) = -(cW d ^ 2 * d) := by ring
  linarith

/-- **B10 step 6, the third moment**: `Re E Tr |c·1 − r·Y|³ ≤ (8/3) c³ d`, with `|·|³` through
`cfc`.

Proof sketch: by cases on the integrability of `w · Tr |c·1 − r·Y|³`. If it fails, the
expectation is `0` (`wexp_of_not_integrable`) and `0 ≤ (8/3) c³ d` (`cW_pos`). Otherwise
`re_wexp_le_re_wexp` with the pointwise bound `trace_cfc_abs_cube_le` (`Yinv_posDef`,
`c = cW d ≥ 0`, `r = rexp d ≥ 0`, `Complex.ofReal_natCast`) and the integrable right side
(`integrable_weight_mul_trace_Ypow` for `j ≤ 3`) gives
`≤ c³ d − c² r u_1 − c r² u_2 + r³ u_3`; then `c² r u_1 = c³ d` (`u_one`), `u_2 ≥ 0`
(`u_nonneg`) and `r³ u_3 ≤ 64 d³ · c³/(24 d²) = (8/3) c³ d` (`u_three_le`). -/
theorem third_moment_le (d : ℕ) [NeZero d] :
    (wexp fun x : HE d =>
        (cfc (fun t : ℝ => |t| ^ 3)
          ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x)).trace).re ≤
      8 / 3 * cW d ^ 3 * d := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hc : 0 < cW d := cW_pos d
  by_cases hint : Integrable (fun x : HE d =>
      weight x • (cfc (fun t : ℝ => |t| ^ 3)
        ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x)).trace)
  · have h1 : 1 ≤ rexp d := by unfold rexp; omega
    have h2 : 2 ≤ rexp d := by unfold rexp; omega
    have h3 : 3 ≤ rexp d := by unfold rexp; omega
    let G : HE d → ℂ := fun x =>
      (cW d : ℂ) ^ 3 * (d : ℂ) -
        (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv x ^ 1).trace -
        (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv x ^ 2).trace +
        (rexp d : ℂ) ^ 3 * (Yinv x ^ 3).trace
    have hint0 : Integrable (fun x : HE d => weight x • ((cW d : ℂ) ^ 3 * (d : ℂ))) :=
      integrable_weight_mul_of_le (C := ‖(cW d : ℂ) ^ 3 * (d : ℂ)‖) (fun _ _ => le_rfl)
        aestronglyMeasurable_const
    have hint1 : Integrable (fun x : HE d =>
        weight x • ((cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv x ^ 1).trace)) :=
      integrable_weight_const_mul _ (integrable_weight_mul_trace_Ypow h1)
    have hint2 : Integrable (fun x : HE d =>
        weight x • ((cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv x ^ 2).trace)) :=
      integrable_weight_const_mul _ (integrable_weight_mul_trace_Ypow h2)
    have hint3 : Integrable (fun x : HE d =>
        weight x • ((rexp d : ℂ) ^ 3 * (Yinv x ^ 3).trace)) :=
      integrable_weight_const_mul _ (integrable_weight_mul_trace_Ypow h3)
    have hint01 : Integrable (fun x : HE d =>
        weight x • ((cW d : ℂ) ^ 3 * (d : ℂ) -
          (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv x ^ 1).trace)) :=
      (hint0.sub hint1).congr (Filter.Eventually.of_forall fun x => (smul_sub _ _ _).symm)
    have hint012 : Integrable (fun x : HE d =>
        weight x • (((cW d : ℂ) ^ 3 * (d : ℂ) -
          (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv x ^ 1).trace) -
          (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv x ^ 2).trace)) :=
      (hint01.sub hint2).congr (Filter.Eventually.of_forall fun x => (smul_sub _ _ _).symm)
    have hintG : Integrable (fun x : HE d => weight x • G x) :=
      (hint012.add hint3).congr (Filter.Eventually.of_forall fun x => (smul_add _ _ _).symm)
    have hpt : ∀ x ∈ posCone d,
        ((cfc (fun t : ℝ => |t| ^ 3)
          ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • Yinv x)).trace).re ≤
        (G x).re := by
      intro x hx
      have hG_re : (G x).re =
          cW d ^ 3 * d - cW d ^ 2 * (rexp d : ℝ) * (Yinv x).trace.re -
            cW d * (rexp d : ℝ) ^ 2 * (Yinv x ^ 2).trace.re +
            (rexp d : ℝ) ^ 3 * (Yinv x ^ 3).trace.re := by
        have hG_cast : G x =
            ((cW d ^ 3 * d : ℝ) : ℂ) -
              ((cW d ^ 2 * (rexp d : ℝ) : ℝ) : ℂ) * (Yinv x).trace -
              ((cW d * (rexp d : ℝ) ^ 2 : ℝ) : ℂ) * (Yinv x ^ 2).trace +
              (((rexp d : ℝ) ^ 3 : ℝ) : ℂ) * (Yinv x ^ 3).trace := by
          dsimp only [G]
          rw [pow_one]
          push_cast
          rfl
        rw [hG_cast]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hG_re]
      have hbd := trace_cfc_abs_cube_le (Yinv_posDef hx).posSemidef hc.le
        (Nat.cast_nonneg (rexp d))
      simpa only [Complex.ofReal_natCast, Fintype.card_fin] using hbd
    have hle := re_wexp_le_re_wexp hint hintG hpt
    have hEG : wexp G =
        (cW d : ℂ) ^ 3 * (d : ℂ) - (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (u d 1 : ℂ) -
          (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (u d 2 : ℂ) +
          (rexp d : ℂ) ^ 3 * (u d 3 : ℂ) := by
      show wexp (fun x => (((cW d : ℂ) ^ 3 * (d : ℂ) -
          (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (Yinv x ^ 1).trace) -
          (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (Yinv x ^ 2).trace) +
          (rexp d : ℂ) ^ 3 * (Yinv x ^ 3).trace) = _
      rw [wexp_add hint012 hint3, wexp_sub hint01 hint2, wexp_sub hint0 hint1, wexp_const,
        wexp_const_mul, wexp_const_mul, wexp_const_mul,
        wexp_trace_Ypow, wexp_trace_Ypow, wexp_trace_Ypow]
    have hEG_re : (wexp G).re =
        cW d ^ 3 * d - cW d ^ 2 * (rexp d : ℝ) * u d 1 -
          cW d * (rexp d : ℝ) ^ 2 * u d 2 + (rexp d : ℝ) ^ 3 * u d 3 := by
      have hcast :
          (cW d : ℂ) ^ 3 * (d : ℂ) - (cW d : ℂ) ^ 2 * (rexp d : ℂ) * (u d 1 : ℂ) -
            (cW d : ℂ) * (rexp d : ℂ) ^ 2 * (u d 2 : ℂ) +
            (rexp d : ℂ) ^ 3 * (u d 3 : ℂ) =
          ((cW d ^ 3 * d - cW d ^ 2 * (rexp d : ℝ) * u d 1 -
            cW d * (rexp d : ℝ) ^ 2 * u d 2 + (rexp d : ℝ) ^ 3 * u d 3 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hEG, hcast, Complex.ofReal_re]
    rw [hEG_re, rexp_cast, u_one] at hle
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
  · rw [wexp_of_not_integrable hint, Complex.zero_re]
    positivity

end

end Indefinite.UB
