import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Field.GeomSum

/-!
# Bernstein's inequality at the center, part A: trigonometric polynomials and Fejér kernels

Tier C module, first half of `LCBernstein` (namespace `Indefinite.LC`).  Consumers import
`Indefinite.LCBernstein`, which imports this file; this file imports only Mathlib.

**Paper.** Bernstein's inequality at zero is used as a classical fact in Appendix B (`force.tex`,
the slope of the marked circuit, `eq:slope`, an input of Lemma 10 `lem:adaptive`) and in
Appendix F (`unequal.tex`, the mixed derivative for two boxes).

**Plan.** lower-bound outline Part 3, E10 (route steps 4 and 5) and §5.2 `LCBernstein`;
Tier C outline §5.2 (row `LCBernstein`), §3.4 (`C_B`), resolution R8.  The module is
split at a lemma boundary (master plan 3.2, size rule):
* this file: the trigonometric polynomials `trig`, the Fejér kernels `fejer` and the node bound
  `nodes_fejer_deriv` (E10 steps 4–5);
* `LCBernstein`: the quadrature at roots of unity, the de la Vallée-Poussin kernel and the two
  Bernstein inequalities (E10 steps 1–3 and 6).

## Main definitions
* `trig k c θ = ∑_{|j| ≤ k} c j e^{ijθ}`, a trigonometric polynomial of degree `≤ k`;
* `fejerCoeff m j = 1 - |j|/(m+1)` and the Fejér kernel `fejer m = trig m (fejerCoeff m)`, i.e.
  `K_m(θ) = ∑_{|j| ≤ m} (1 - |j|/(m+1)) e^{ijθ}`;
* `quadNode M l = 2πl/M`, the nodes of the `M`-point quadrature.

## Main statements
* `hasDerivAt_trig`, `deriv_trig`, `norm_trig_le`: termwise differentiation and the coefficient
  bound;
* `fejer_closed`: `K_m(θ) = sin²((m+1)θ/2) / ((m+1) sin²(θ/2))` when `sin(θ/2) ≠ 0`;
* `fejer_deriv_near`: `‖K_m'(θ)‖ ≤ (m+1)²/2` for every `θ`;
* `fejer_deriv_far`: `‖K_m'(θ)‖ ≤ 1/sin²(θ/2) + 1/((m+1)|sin(θ/2)|³)` when `sin(θ/2) ≠ 0`;
* `sin_half_quadNode_ge`: Jordan's inequality at the nodes, `sin(πl/M) ≥ 2 min(l, M-l)/M`;
* `nodes_fejer_deriv`: `M⁻¹ ∑_{l<M} ‖K_m'(2πl/M)‖ ≤ 5(m+1)` when `M ≥ 2(m+1)`.

## Deviations from the plan's pseudocode
* Node sums run over `Finset.range M` (not `Fin M`), with the node `quadNode M l`.
* The far bound is stated with `sin(θ/2)`; it holds for every `θ` with `sin(θ/2) ≠ 0`, so no
  periodicity argument is needed at the nodes `l > M/2` (use `sin_half_quadNode_ge`).
* The near bound is `(m+1)²/2` instead of `(m+1)²/3`.  It follows termwise from
  `|j|(1 - |j|/(m+1)) ≤ (m+1)/4` and `2m+1` terms, and still gives `nodes_fejer_deriv`: the near
  nodes (`min(l, M-l) ≤ L := M/(2(m+1))`, at most `2L+1` of them) contribute `≤ 3(m+1)/4`; a far
  node with `r = min(l, M-l) > L` has `|sin| ≥ 2r/M > 1/(m+1)`, hence `‖K_m'‖ ≤ 2/sin² ≤ M²/(2r²)`,
  and the far nodes contribute `≤ M ∑_{r > L} 1/r² ≤ 4(m+1)` (`sum_Ico_inv_sq_le`); in total
  `≤ 4.75(m+1)`.
-/

namespace Indefinite.LC
noncomputable section

/-! ### Trigonometric polynomials -/

/-- A trigonometric polynomial of degree `≤ k`: `trig k c θ = ∑_{|j| ≤ k} c j e^{ijθ}`.
Only the values `c j` with `|j| ≤ k` matter. -/
def trig (k : ℕ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(k : ℤ)) k, c j * Complex.exp (j * θ * Complex.I)

/-- Termwise differentiation: `T'(θ) = ∑_{|j| ≤ k} c j (ij) e^{ijθ}`, again a trigonometric
polynomial of degree `≤ k`. -/
theorem hasDerivAt_trig (k : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (trig k c) (trig k (fun j => c j * (j * Complex.I)) θ) θ := by
  show HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.Icc (-(k : ℤ)) k, c j * Complex.exp (j * t * Complex.I))
    (∑ j ∈ Finset.Icc (-(k : ℤ)) k, c j * (j * Complex.I) * Complex.exp (j * θ * Complex.I)) θ
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h : HasDerivAt (fun t : ℝ => (j : ℂ) * (t : ℂ) * Complex.I) ((j : ℂ) * Complex.I) θ := by
    simpa using (((hasDerivAt_id θ).ofReal_comp).const_mul (j : ℂ)).mul_const Complex.I
  convert (h.cexp).const_mul (c j) using 1
  ring

theorem differentiable_trig (k : ℕ) (c : ℤ → ℂ) : Differentiable ℝ (trig k c) :=
  fun θ => (hasDerivAt_trig k c θ).differentiableAt

theorem deriv_trig (k : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    deriv (trig k c) θ = trig k (fun j => c j * (j * Complex.I)) θ :=
  (hasDerivAt_trig k c θ).deriv

/-- The coefficient bound `‖T(θ)‖ ≤ ∑_{|j| ≤ k} ‖c j‖`. -/
theorem norm_trig_le (k : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    ‖trig k c θ‖ ≤ ∑ j ∈ Finset.Icc (-(k : ℤ)) k, ‖c j‖ := by
  rw [trig]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have h : ‖Complex.exp (j * θ * Complex.I)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I ((j : ℝ) * θ)
    push_cast at this
    exact this
  rw [h, mul_one]

theorem trig_add (k : ℕ) (c d : ℤ → ℂ) (θ : ℝ) :
    trig k c θ + trig k d θ = trig k (c + d) θ := by
  simp only [trig, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem const_mul_trig (k : ℕ) (a : ℂ) (c : ℤ → ℂ) (θ : ℝ) :
    a * trig k c θ = trig k (fun j => a * c j) θ := by
  simp only [trig, Finset.mul_sum, mul_assoc]

namespace LCBernsteinAAux

/-- Splitting a symmetric integer interval:
`∑_{|j| ≤ n} g j = g 0 + ∑_{i < n} (g (i+1) + g (-(i+1)))`. -/
theorem sum_Icc_symm {β : Type*} [AddCommMonoid β] (g : ℤ → β) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, g j =
      g 0 + ∑ i ∈ Finset.range n, (g ((i : ℤ) + 1) + g (-((i : ℤ) + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor <;> intro h <;> omega
    have h1 : -((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc]
      omega
    have h2 : (n : ℤ) + 1 ∉ insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h2, Finset.sum_insert h1, ih, Finset.sum_range_succ]
    abel

/-- `e^{ix} + e^{-ix} = 2 cos x`. -/
theorem exp_add_exp_neg (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      2 * ((Real.cos x : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]

/-- A trigonometric polynomial with real even coefficients is the cosine sum
`a 0 + 2 ∑_{i < k} a (i+1) cos((i+1)θ)`. -/
theorem trig_ofReal_symm (k : ℕ) (a : ℤ → ℝ) (ha : ∀ j, a (-j) = a j) (θ : ℝ) :
    trig k (fun j => (a j : ℂ)) θ =
      ((a 0 + 2 * ∑ i ∈ Finset.range k, a ((i : ℤ) + 1) * Real.cos (((i : ℝ) + 1) * θ) : ℝ) :
        ℂ) := by
  simp only [trig]
  rw [sum_Icc_symm]
  have h0 : ((a 0 : ℝ) : ℂ) * Complex.exp (((0 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = (a 0 : ℂ) := by
    simp
  have hi : ∀ i : ℕ, ((a ((i : ℤ) + 1) : ℝ) : ℂ) *
        Complex.exp ((((i : ℤ) + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
      ((a (-((i : ℤ) + 1)) : ℝ) : ℂ) *
        Complex.exp ((((-((i : ℤ) + 1)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      2 * (((a ((i : ℤ) + 1) : ℝ) : ℂ) * ((Real.cos (((i : ℝ) + 1) * θ) : ℝ) : ℂ)) := by
    intro i
    have e1 : (((i : ℤ) + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
        ((((i : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have e2 : (((-((i : ℤ) + 1)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
        -((((i : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [ha, e1, e2, ← mul_add, exp_add_exp_neg]
    ring
  rw [h0, Finset.sum_congr rfl fun i _ => hi i]
  push_cast
  rw [Finset.mul_sum]

/-- The Dirichlet identity `(1 + 2∑_{i<n} cos((i+1)θ))(1 - cos θ) = cos(nθ) - cos((n+1)θ)`. -/
theorem dirichlet_mul (θ : ℝ) (n : ℕ) :
    (1 + 2 * ∑ i ∈ Finset.range n, Real.cos (((i : ℝ) + 1) * θ)) * (1 - Real.cos θ) =
      Real.cos ((n : ℝ) * θ) - Real.cos (((n : ℝ) + 1) * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    have h := Real.two_mul_cos_mul_cos (((n : ℝ) + 1) * θ) θ
    have e1 : ((n : ℝ) + 1) * θ - θ = (n : ℝ) * θ := by ring
    have e2 : ((n : ℝ) + 1) * θ + θ = ((n : ℝ) + 1 + 1) * θ := by ring
    rw [e1, e2] at h
    linear_combination ih - h

/-- The Fejér identity `((m+1) + 2∑_{i<m} (m-i) cos((i+1)θ))(1 - cos θ) = 1 - cos((m+1)θ)`. -/
theorem fejer_sum_mul (θ : ℝ) (m : ℕ) :
    ((m : ℝ) + 1 + 2 * ∑ i ∈ Finset.range m, ((m : ℝ) - i) * Real.cos (((i : ℝ) + 1) * θ)) *
        (1 - Real.cos θ) = 1 - Real.cos (((m : ℝ) + 1) * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hD := dirichlet_mul θ (m + 1)
    rw [Finset.sum_range_succ, Nat.cast_add_one] at hD
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    have hsplit : ∑ i ∈ Finset.range m, ((m : ℝ) + 1 - i) * Real.cos (((i : ℝ) + 1) * θ) =
        ∑ i ∈ Finset.range m, ((m : ℝ) - i) * Real.cos (((i : ℝ) + 1) * θ) +
          ∑ i ∈ Finset.range m, Real.cos (((i : ℝ) + 1) * θ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    linear_combination ih + hD

end LCBernsteinAAux

/-! ### Fejér kernels -/

/-- The Fejér coefficients `1 - |j|/(m+1)` (only `|j| ≤ m` is used, where they are positive). -/
def fejerCoeff (m : ℕ) (j : ℤ) : ℂ := ((1 - |(j : ℝ)| / ((m : ℝ) + 1) : ℝ) : ℂ)

/-- The Fejér kernel `K_m(θ) = ∑_{|j| ≤ m} (1 - |j|/(m+1)) e^{ijθ}` (E10, step 1). -/
def fejer (m : ℕ) (θ : ℝ) : ℂ := trig m (fejerCoeff m) θ

theorem hasDerivAt_fejer (m : ℕ) (θ : ℝ) :
    HasDerivAt (fejer m) (trig m (fun j => fejerCoeff m j * (j * Complex.I)) θ) θ :=
  hasDerivAt_trig m (fejerCoeff m) θ

theorem differentiable_fejer (m : ℕ) : Differentiable ℝ (fejer m) :=
  differentiable_trig m (fejerCoeff m)

theorem deriv_fejer (m : ℕ) (θ : ℝ) :
    deriv (fejer m) θ = trig m (fun j => fejerCoeff m j * (j * Complex.I)) θ :=
  (hasDerivAt_fejer m θ).deriv

namespace LCBernsteinAAux

/-- The Fejér kernel as a real cosine sum:
`K_m(θ) = 1 + 2∑_{i<m} (1 - (i+1)/(m+1)) cos((i+1)θ)`. -/
theorem fejer_eq_real (m : ℕ) (θ : ℝ) :
    fejer m θ = ((1 + 2 * ∑ i ∈ Finset.range m,
      (1 - ((i : ℝ) + 1) / ((m : ℝ) + 1)) * Real.cos (((i : ℝ) + 1) * θ) : ℝ) : ℂ) := by
  have h := trig_ofReal_symm m (fun j : ℤ => 1 - |(j : ℝ)| / ((m : ℝ) + 1))
    (fun j => by simp only [Int.cast_neg, abs_neg]) θ
  have hf : fejer m θ =
      trig m (fun j : ℤ => (((1 - |(j : ℝ)| / ((m : ℝ) + 1)) : ℝ) : ℂ)) θ := rfl
  have hi : ∀ i : ℕ, (1 - |((((i : ℤ) + 1 : ℤ)) : ℝ)| / ((m : ℝ) + 1)) =
      1 - ((i : ℝ) + 1) / ((m : ℝ) + 1) := by
    intro i
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_pos hpos]
  rw [hf, h]
  simp only [hi, Int.cast_zero, abs_zero, zero_div, sub_zero]

/-- The norm of a coefficient of `K_m'`: `‖(1 - |j|/(m+1)) · ij‖ = (1 - |j|/(m+1))|j|`. -/
theorem norm_fejerCoeff_mul (m : ℕ) (j : ℤ) (hj : |(j : ℝ)| ≤ m) :
    ‖fejerCoeff m j * ((j : ℂ) * Complex.I)‖ = (1 - |(j : ℝ)| / ((m : ℝ) + 1)) * |(j : ℝ)| := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos : 0 ≤ 1 - |(j : ℝ)| / ((m : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hm]
    linarith
  rw [fejerCoeff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
    Complex.norm_I, mul_one, Complex.norm_intCast]

end LCBernsteinAAux

/-- **Closed form of the Fejér kernel** (E10, step 4):
`K_m(θ) = sin²((m+1)θ/2) / ((m+1) sin²(θ/2))` whenever `sin(θ/2) ≠ 0`.
Route: `(m+1) K_m = ∑_{n ≤ m} D_n` with the Dirichlet kernels `D_n = ∑_{|j| ≤ n} e^{ijθ}`,
`D_n(θ) sin(θ/2) = sin((n+1/2)θ)` (finite geometric sum or telescoping), and
`2 sin((n+1/2)θ) sin(θ/2) = cos(nθ) - cos((n+1)θ)` telescopes to `1 - cos((m+1)θ)`. -/
theorem fejer_closed (m : ℕ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    fejer m θ =
      ((Real.sin (((m : ℝ) + 1) * θ / 2) ^ 2 / (((m : ℝ) + 1) * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by
  rw [LCBernsteinAAux.fejer_eq_real]
  congr 1
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hden : ((m : ℝ) + 1) * Real.sin (θ / 2) ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hθ)
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by congr 1; ring
    rw [h1, Real.cos_two_mul]
    linear_combination -2 * Real.sin_sq_add_cos_sq (θ / 2)
  have hcos2 : 1 - Real.cos (((m : ℝ) + 1) * θ) =
      2 * Real.sin (((m : ℝ) + 1) * θ / 2) ^ 2 := by
    have h1 : Real.cos (((m : ℝ) + 1) * θ) = Real.cos (2 * (((m : ℝ) + 1) * θ / 2)) := by
      congr 1; ring
    rw [h1, Real.cos_two_mul]
    linear_combination -2 * Real.sin_sq_add_cos_sq (((m : ℝ) + 1) * θ / 2)
  have key := LCBernsteinAAux.fejer_sum_mul θ m
  rw [hcos, hcos2] at key
  have hs : ((m : ℝ) + 1) * ∑ i ∈ Finset.range m,
      (1 - ((i : ℝ) + 1) / ((m : ℝ) + 1)) * Real.cos (((i : ℝ) + 1) * θ) =
      ∑ i ∈ Finset.range m, ((m : ℝ) - i) * Real.cos (((i : ℝ) + 1) * θ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field
  rw [eq_div_iff hden]
  linear_combination (2 * Real.sin (θ / 2) ^ 2) * hs + (1 / 2 : ℝ) * key

/-- **Near bound** (E10, step 4): `‖K_m'(θ)‖ ≤ ∑_{|j| ≤ m} |j| (1 - |j|/(m+1)) ≤ (m+1)²/2`
(each term is `≤ (m+1)/4`, and there are `2m+1` terms; the exact value is `m(m+2)/3`). -/
theorem fejer_deriv_near (m : ℕ) (θ : ℝ) : ‖deriv (fejer m) θ‖ ≤ ((m : ℝ) + 1) ^ 2 / 2 := by
  rw [deriv_fejer]
  refine (norm_trig_le _ _ _).trans ?_
  rw [LCBernsteinAAux.sum_Icc_symm]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h0 : ‖fejerCoeff m 0 * (((0 : ℤ) : ℂ) * Complex.I)‖ = 0 := by simp
  have hterm : ∀ i ∈ Finset.range m,
      ‖fejerCoeff m ((i : ℤ) + 1) * ((((i : ℤ) + 1 : ℤ) : ℂ) * Complex.I)‖ +
        ‖fejerCoeff m (-((i : ℤ) + 1)) * ((((-((i : ℤ) + 1)) : ℤ) : ℂ) * Complex.I)‖ ≤
      ((m : ℝ) + 1) / 2 := by
    intro i hi
    have him : (i : ℝ) + 1 ≤ m := by
      have h : i + 1 ≤ m := Finset.mem_range.mp hi
      exact_mod_cast h
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have e1 : |((((i : ℤ) + 1 : ℤ)) : ℝ)| = (i : ℝ) + 1 := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_pos hpos]
    have e2 : |((((-((i : ℤ) + 1)) : ℤ)) : ℝ)| = (i : ℝ) + 1 := by
      rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_pos hpos]
    rw [LCBernsteinAAux.norm_fejerCoeff_mul m _ (by rw [e1]; exact him),
      LCBernsteinAAux.norm_fejerCoeff_mul m _ (by rw [e2]; exact him), e1, e2]
    have key : (1 - ((i : ℝ) + 1) / ((m : ℝ) + 1)) * ((i : ℝ) + 1) ≤ ((m : ℝ) + 1) / 4 := by
      rw [one_sub_div hm.ne', div_mul_eq_mul_div, div_le_div_iff₀ hm (by norm_num)]
      nlinarith [sq_nonneg ((m : ℝ) + 1 - 2 * ((i : ℝ) + 1))]
    linarith
  rw [h0, zero_add]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **Far bound** (E10, step 4): differentiate the closed form `fejer_closed` (valid on a
neighbourhood of `θ`):
`K_m' = s cos((m+1)θ/2)/t² - s² cos(θ/2)/((m+1) t³)` with `s = sin((m+1)θ/2)`, `t = sin(θ/2)`. -/
theorem fejer_deriv_far (m : ℕ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    ‖deriv (fejer m) θ‖ ≤
      1 / Real.sin (θ / 2) ^ 2 + 1 / (((m : ℝ) + 1) * |Real.sin (θ / 2)| ^ 3) := by
  have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hev : fejer m =ᶠ[nhds θ] fun x : ℝ =>
      ((Real.sin (((m : ℝ) + 1) * x / 2) ^ 2 / (((m : ℝ) + 1) * Real.sin (x / 2) ^ 2) : ℝ) :
        ℂ) := by
    have hcont : Continuous fun x : ℝ => Real.sin (x / 2) := by fun_prop
    have hopen : IsOpen {x : ℝ | Real.sin (x / 2) ≠ 0} := isOpen_ne_fun hcont continuous_const
    filter_upwards [hopen.mem_nhds hθ] with x hx
    exact fejer_closed m hx
  have hs : HasDerivAt (fun x : ℝ => Real.sin (((m : ℝ) + 1) * x / 2))
      (Real.cos (((m : ℝ) + 1) * θ / 2) * (((m : ℝ) + 1) / 2)) θ := by
    have h := ((hasDerivAt_id' θ).const_mul ((m : ℝ) + 1)).div_const 2
    rw [mul_one] at h
    exact h.sin
  have ht : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    ((hasDerivAt_id' θ).div_const (2 : ℝ)).sin
  have hden : ((m : ℝ) + 1) * Real.sin (θ / 2) ^ 2 ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero 2 hθ)
  have hQ := (hs.fun_pow 2).fun_div ((ht.fun_pow 2).const_mul ((m : ℝ) + 1)) hden
  have hQ' : HasDerivAt
      (fun x : ℝ => Real.sin (((m : ℝ) + 1) * x / 2) ^ 2 / (((m : ℝ) + 1) * Real.sin (x / 2) ^ 2))
      (Real.sin (((m : ℝ) + 1) * θ / 2) * Real.cos (((m : ℝ) + 1) * θ / 2) /
          Real.sin (θ / 2) ^ 2 -
        Real.sin (((m : ℝ) + 1) * θ / 2) ^ 2 * Real.cos (θ / 2) /
          (((m : ℝ) + 1) * Real.sin (θ / 2) ^ 3)) θ := by
    convert hQ using 1
    simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field
  have hC : HasDerivAt (fun x : ℝ => ((Real.sin (((m : ℝ) + 1) * x / 2) ^ 2 /
      (((m : ℝ) + 1) * Real.sin (x / 2) ^ 2) : ℝ) : ℂ))
      (((Real.sin (((m : ℝ) + 1) * θ / 2) * Real.cos (((m : ℝ) + 1) * θ / 2) /
          Real.sin (θ / 2) ^ 2 -
        Real.sin (((m : ℝ) + 1) * θ / 2) ^ 2 * Real.cos (θ / 2) /
          (((m : ℝ) + 1) * Real.sin (θ / 2) ^ 3) : ℝ) : ℂ)) θ := hQ'.ofReal_comp
  rw [hev.deriv_eq, hC.deriv, Complex.norm_real, Real.norm_eq_abs]
  have ht0 : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hθ
  have ht2 : 0 < Real.sin (θ / 2) ^ 2 := by
    have h := pow_pos ht0 2
    rwa [sq_abs] at h
  have hA : |Real.sin (((m : ℝ) + 1) * θ / 2) * Real.cos (((m : ℝ) + 1) * θ / 2) /
      Real.sin (θ / 2) ^ 2| ≤ 1 / Real.sin (θ / 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos ht2]
    apply div_le_div_of_nonneg_right _ ht2.le
    calc |Real.sin (((m : ℝ) + 1) * θ / 2)| * |Real.cos (((m : ℝ) + 1) * θ / 2)| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB : |Real.sin (((m : ℝ) + 1) * θ / 2) ^ 2 * Real.cos (θ / 2) /
      (((m : ℝ) + 1) * Real.sin (θ / 2) ^ 3)| ≤
      1 / (((m : ℝ) + 1) * |Real.sin (θ / 2)| ^ 3) := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos ha]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc |Real.sin (((m : ℝ) + 1) * θ / 2)| ^ 2 * |Real.cos (θ / 2)| ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
            (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact (abs_sub _ _).trans (add_le_add hA hB)

/-! ### The nodes `2πl/M` -/

/-- The quadrature nodes `t_l = 2πl/M`. -/
def quadNode (M l : ℕ) : ℝ := 2 * Real.pi * l / M

namespace LCBernsteinAAux

/-- Jordan's inequality in the form used at the nodes: `2r/M ≤ sin(πr/M)` for `2r ≤ M`. -/
theorem jordan_nodes {M r : ℕ} (hM : 0 < M) (hr : 2 * r ≤ M) :
    2 * (r : ℝ) / M ≤ Real.sin (Real.pi * r / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hr' : 2 * (r : ℝ) ≤ M := by exact_mod_cast hr
  have hx0 : 0 ≤ Real.pi * r / M := by positivity
  have hx1 : Real.pi * r / M ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hMr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le]
  have h := Real.mul_le_sin hx0 hx1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : 2 / Real.pi * (Real.pi * r / M) = 2 * (r : ℝ) / M := by field
  rw [e] at h
  exact h

end LCBernsteinAAux

/-- **Jordan's inequality at the nodes**: for `l ≤ M`, `sin(t_l/2) = sin(πl/M) ≥ 2 min(l, M-l)/M`
(`Real.mul_le_sin`, and `sin(π - x) = sin x` for `l > M/2`).  For `M = 0` both sides vanish. -/
theorem sin_half_quadNode_ge {M l : ℕ} (hl : l ≤ M) :
    2 * (min l (M - l) : ℕ) / (M : ℝ) ≤ Real.sin (quadNode M l / 2) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hl0 : l = 0 := by omega
    subst hl0
    simp [quadNode]
  · have hq : quadNode M l / 2 = Real.pi * l / M := by
      rw [quadNode]; ring
    rw [hq]
    rcases le_total (2 * l) M with h | h
    · rw [min_eq_left (by omega : l ≤ M - l)]
      exact LCBernsteinAAux.jordan_nodes hM h
    · rw [min_eq_right (by omega : M - l ≤ l)]
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have hsin : Real.sin (Real.pi * l / M) = Real.sin (Real.pi * ((M - l : ℕ) : ℝ) / M) := by
        rw [← Real.sin_pi_sub, Nat.cast_sub hl]
        congr 1
        field
      rw [hsin]
      exact LCBernsteinAAux.jordan_nodes hM (by omega)

namespace LCBernsteinAAux

/-- Telescoping: `∑_{a ≤ r < b} 1/r² + 2/(2b-1) ≤ 2/(2a-1)` for `1 ≤ a ≤ b`
(`1/r² ≤ 2/(2r-1) - 2/(2r+1)`). -/
theorem inv_sq_telescope {a : ℕ} (ha : 1 ≤ a) {b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, 1 / (r : ℝ) ^ 2 + 2 / (2 * (b : ℝ) - 1) ≤ 2 / (2 * (a : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast le_trans ha hab
    have h1 : (0 : ℝ) < 2 * (b : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 2 * ((b : ℝ) + 1) - 1 := by linarith
    have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := pow_pos (by linarith) 2
    have key : 1 / (b : ℝ) ^ 2 + 2 / (2 * ((b + 1 : ℕ) : ℝ) - 1) ≤ 2 / (2 * (b : ℝ) - 1) := by
      rw [Nat.cast_add_one, div_add_div _ _ hb2.ne' h2.ne', div_le_div_iff₀ (mul_pos hb2 h2) h1]
      nlinarith
    linarith

/-- Tail of `∑ 1/r²` (helper copy of `sum_Ico_inv_sq_le`, needed before it is declared). -/
theorem inv_sq_tail {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ r ∈ Finset.Ico a b, 1 / (r : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2a : 2 / (2 * (a : ℝ) - 1) ≤ 2 / (a : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rcases le_or_gt a b with hab | hab
  · have h := inv_sq_telescope ha hab
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast le_trans ha hab
    have hb' : 0 ≤ 2 / (2 * (b : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  · rw [Finset.Ico_eq_empty_of_le hab.le, Finset.sum_empty]
    positivity

/-- The comparison function of the node sum (E10, step 5): `a²/2` at the near nodes `r ≤ L`
and `M²/(2r²)` at the far nodes. -/
def nodeBound (L M : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  if r ≤ L then a ^ 2 / 2 else (M : ℝ) ^ 2 / (2 * (r : ℝ) ^ 2)

theorem nodeBound_nonneg (L M : ℕ) (a : ℝ) (r : ℕ) : 0 ≤ nodeBound L M a r := by
  unfold nodeBound
  split_ifs <;> positivity

/-- The pointwise bound at a node: `‖K_m'(t_l)‖ ≤ nodeBound L M (m+1) (min(l, M-l))` with
`L = M/(2(m+1))`. -/
theorem node_deriv_le {m M l : ℕ} (hl : l < M) (hM : 0 < M) :
    ‖deriv (fejer m) (quadNode M l)‖ ≤
      nodeBound (M / (2 * (m + 1))) M ((m : ℝ) + 1) (min l (M - l)) := by
  have hsin := sin_half_quadNode_ge (M := M) hl.le
  generalize hr : min l (M - l) = r at hsin ⊢
  unfold nodeBound
  split_ifs with hrL
  · exact fejer_deriv_near m _
  · rw [not_le] at hrL
    have hpos : 0 < 2 * (m + 1) := by omega
    have hlt : M < 2 * (m + 1) * r :=
      calc M < 2 * (m + 1) * (M / (2 * (m + 1)) + 1) := Nat.lt_mul_div_succ M hpos
        _ ≤ 2 * (m + 1) * r := Nat.mul_le_mul_left _ hrL
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt' : (M : ℝ) < 2 * ((m : ℝ) + 1) * r := by exact_mod_cast hlt
    have hr0 : (0 : ℝ) < r := by
      have h : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hrL
      exact_mod_cast h
    have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    generalize ht : Real.sin (quadNode M l / 2) = t at hsin
    have htpos : 0 < t := lt_of_lt_of_le (div_pos (by linarith) hMr) hsin
    have hfar := fejer_deriv_far m (θ := quadNode M l) (by rw [ht]; exact htpos.ne')
    rw [ht, abs_of_pos htpos] at hfar
    have h2r : 2 * (r : ℝ) ≤ M * t := by
      rw [div_le_iff₀ hMr] at hsin
      linarith
    have hat : 1 < ((m : ℝ) + 1) * t := by
      have h1 : ((m : ℝ) + 1) * (2 * r) ≤ ((m : ℝ) + 1) * (M * t) :=
        mul_le_mul_of_nonneg_left h2r ha.le
      have h2 : (M : ℝ) * 1 < M * (((m : ℝ) + 1) * t) := by nlinarith
      exact lt_of_mul_lt_mul_left h2 hMr.le
    have ht2 : 0 < t ^ 2 := pow_pos htpos 2
    have h3 : 1 / (((m : ℝ) + 1) * t ^ 3) ≤ 1 / t ^ 2 := by
      apply one_div_le_one_div_of_le ht2
      nlinarith [mul_lt_mul_of_pos_left hat ht2]
    calc ‖deriv (fejer m) (quadNode M l)‖
        ≤ 1 / t ^ 2 + 1 / (((m : ℝ) + 1) * t ^ 3) := hfar
      _ ≤ 2 / t ^ 2 := by
          have h4 : 2 / t ^ 2 = 1 / t ^ 2 + 1 / t ^ 2 := by ring
          linarith
      _ ≤ (M : ℝ) ^ 2 / (2 * (r : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ ht2 (mul_pos two_pos (pow_pos hr0 2))]
          nlinarith [mul_nonneg (sub_nonneg.mpr h2r) (sub_nonneg.mpr h2r),
            mul_nonneg hr0.le (sub_nonneg.mpr h2r)]

/-- Reflection: `∑_{l<M} (f l + f (M - l)) ≤ 2 ∑_{r ≤ M} f r` for `f ≥ 0`. -/
theorem sum_range_add_reflect_le (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (M : ℕ) :
    ∑ l ∈ Finset.range M, (f l + f (M - l)) ≤ 2 * ∑ r ∈ Finset.range (M + 1), f r := by
  have hrefl : ∑ l ∈ Finset.range M, f (M - l) = ∑ l ∈ Finset.range M, f (l + 1) := by
    calc ∑ l ∈ Finset.range M, f (M - l) = ∑ l ∈ Finset.range M, f (M - 1 - l + 1) :=
          Finset.sum_congr rfl fun l hl => by
            have h := Finset.mem_range.mp hl
            congr 1
            omega
      _ = ∑ l ∈ Finset.range M, f (l + 1) := Finset.sum_range_reflect (fun l => f (l + 1)) M
  rw [Finset.sum_add_distrib, hrefl]
  have e1 := Finset.sum_range_succ f M
  have e2 := Finset.sum_range_succ' f M
  linarith [hf M, hf 0]

/-- The sum of the comparison function: near part `(L+1)a²/2`, far part `≤ M²/(L+1)`. -/
theorem nodeBound_sum_le {L M : ℕ} (a : ℝ) (hLM : L ≤ M) :
    ∑ r ∈ Finset.range (M + 1), nodeBound L M a r ≤
      ((L : ℝ) + 1) * (a ^ 2 / 2) + (M : ℝ) ^ 2 / ((L : ℝ) + 1) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (L + 1))
    (by omega : L + 1 ≤ M + 1)]
  have hA : ∀ r ∈ Finset.Ico 0 (L + 1), nodeBound L M a r = a ^ 2 / 2 := by
    intro r hr
    rw [nodeBound, if_pos (by have := (Finset.mem_Ico.mp hr).2; omega)]
  have hB : ∀ r ∈ Finset.Ico (L + 1) (M + 1),
      nodeBound L M a r = (M : ℝ) ^ 2 / 2 * (1 / (r : ℝ) ^ 2) := by
    intro r hr
    rw [nodeBound, if_neg (by have := (Finset.mem_Ico.mp hr).1; omega)]
    ring
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, Finset.sum_const, Nat.card_Ico,
    Nat.sub_zero, nsmul_eq_mul, ← Finset.mul_sum]
  have htail := inv_sq_tail (a := L + 1) (by omega) (M + 1)
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left htail hM2
  have h4 : (M : ℝ) ^ 2 / 2 * (2 / ((L + 1 : ℕ) : ℝ)) = (M : ℝ) ^ 2 / ((L : ℝ) + 1) := by
    push_cast
    ring
  push_cast
  linarith [h3, h4]

end LCBernsteinAAux

/-- **Node sum of the Fejér derivative** (E10, step 5): for `M ≥ 2(m+1)`,
`M⁻¹ ∑_{l<M} ‖K_m'(2πl/M)‖ ≤ 5(m+1)`.
Route (see the module docstring): split the nodes by `r = min(l, M-l)` at `L = M/(2(m+1))`;
near nodes use `fejer_deriv_near`, far nodes use `fejer_deriv_far` with `sin_half_quadNode_ge`
and the tail bound `LCBernsteinAAux.sum_Ico_inv_sq_le`. -/
theorem nodes_fejer_deriv {m M : ℕ} (hM : 2 * (m + 1) ≤ M) :
    (M : ℝ)⁻¹ * ∑ l ∈ Finset.range M, ‖deriv (fejer m) (quadNode M l)‖ ≤ 5 * ((m : ℝ) + 1) := by
  have hpos : 0 < 2 * (m + 1) := by omega
  have hMpos : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hf0 := LCBernsteinAAux.nodeBound_nonneg (M / (2 * (m + 1))) M ((m : ℝ) + 1)
  have hpt : ∀ l ∈ Finset.range M, ‖deriv (fejer m) (quadNode M l)‖ ≤
      LCBernsteinAAux.nodeBound (M / (2 * (m + 1))) M ((m : ℝ) + 1) l +
        LCBernsteinAAux.nodeBound (M / (2 * (m + 1))) M ((m : ℝ) + 1) (M - l) := by
    intro l hl
    refine (LCBernsteinAAux.node_deriv_le (Finset.mem_range.mp hl) hMpos).trans ?_
    rcases min_choice l (M - l) with h | h <;> rw [h] <;> linarith [hf0 l, hf0 (M - l)]
  have hsum2 := (Finset.sum_le_sum hpt).trans
    (LCBernsteinAAux.sum_range_add_reflect_le _ hf0 M)
  have hsum3 := LCBernsteinAAux.nodeBound_sum_le (L := M / (2 * (m + 1))) (M := M)
    ((m : ℝ) + 1) (Nat.div_le_self _ _)
  have hL0 : (0 : ℝ) ≤ ((M / (2 * (m + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL1 : ((M / (2 * (m + 1)) : ℕ) : ℝ) * (2 * ((m : ℝ) + 1)) ≤ M := by
    have h : M / (2 * (m + 1)) * (2 * (m + 1)) ≤ M := Nat.div_mul_le_self M (2 * (m + 1))
    exact_mod_cast h
  have hL2 : (M : ℝ) < 2 * ((m : ℝ) + 1) * (((M / (2 * (m + 1)) : ℕ) : ℝ) + 1) := by
    have h : M < 2 * (m + 1) * (M / (2 * (m + 1)) + 1) := Nat.lt_mul_div_succ M hpos
    exact_mod_cast h
  have h2a : 2 * ((m : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hLpos : (0 : ℝ) < ((M / (2 * (m + 1)) : ℕ) : ℝ) + 1 := by linarith
  have hdiv : (M : ℝ) ^ 2 / (((M / (2 * (m + 1)) : ℕ) : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) * M := by
    rw [div_le_iff₀ hLpos]
    nlinarith [mul_lt_mul_of_pos_left hL2 hMr]
  have hq1 : (((M / (2 * (m + 1)) : ℕ) : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 / 2) ≤
      ((m : ℝ) + 1) * M / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 ha.le, mul_le_mul_of_nonneg_left h2a ha.le]
  rw [inv_mul_le_iff₀ hMr]
  linarith [hsum2, hsum3, hdiv, hq1]

namespace LCBernsteinAAux

/-- Tail of `∑ 1/r²`: `∑_{a ≤ r < b} 1/r² ≤ 2/a` for `a ≥ 1` (telescope
`1/r² ≤ 2/(2r-1) - 2/(2r+1)`, or `1/r² ≤ 1/(r-1) - 1/r` for `r ≥ 2`). -/
theorem sum_Ico_inv_sq_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ r ∈ Finset.Ico a b, 1 / (r : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  exact inv_sq_tail ha b

end LCBernsteinAAux

end
end Indefinite.LC
