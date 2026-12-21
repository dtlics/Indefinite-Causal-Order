import Indefinite.LCBernsteinA
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernstein's inequality at the center (E10)

Tier C module, namespace `Indefinite.LC`.  It imports `Indefinite.LCBernsteinA` (trigonometric
polynomials `trig`, Fejér kernels `fejer`, nodes `quadNode`, the node bound
`nodes_fejer_deriv`) and Mathlib, and no other project module.

**Paper.** Appendix B (`force.tex`): Bernstein's inequality at zero, applied to the truncated
mark polynomial of degree `O(b)` and to its tail, gives the slope `p + O(bε) + e^{-Ω(b)}` of the
marked circuit (`eq:slope`, an input of Lemma 10 `lem:adaptive`).  Appendix F (`unequal.tex`):
Bernstein's inequality in each variable bounds the mixed coefficient of the two-box error
polynomial.  The paper quotes the inequality as a classical fact; any absolute constant works.

**Plan.** lower-bound outline Part 3, E10, and §5.2 `LCBernstein`; Tier C outline
§5.2 (row `LCBernstein`: `bernstein_trig`, `bernstein_center : |P'(0)| ≤ 25·max k 1·S`), §3.4
(the constant `C_B`, `25` here) and R8.  Consumers:
* `LCSlope` (C38, `[H4]`): `bernstein_center` (or `bernstein_center_deriv`) for
  `G = F_≤ - p·X` with `natDegree G ≤ max K₀ 1` and `|G| ≤ 2ε + e^{-b}` on `[-1,1]`;
* `TCBernstein2` (`bivariate_mixed`): `bernstein_coeff_one` applied twice, first in `x` for each
  fixed `y`, then in `y` to the coefficient of `x`.

## Route (E10: discrete de la Vallée-Poussin identity, no integrals)
1. `vpKernel k = 2 K_{2k-1} - K_{k-1}` has coefficient `1` for `|j| ≤ k` and degree `≤ 2k-1`.
2. `roots_quadrature`, `trig_coeff_quadrature`: with the nodes `t_l = 2πl/M`,
   `M⁻¹ ∑_{l<M} e^{-ijt_l} R(t_l)` is the `j`-th coefficient of `R = trig m d` when `m + |j| < M`.
3. `vp_quadrature`: for `M = 4k`, `T'(0) = M⁻¹ ∑_l T(-t_l) V'(t_l)` for every `T = trig k c`
   (apply step 2 to `V' = 2K'_{2k-1} - K'_{k-1}`, of degree `≤ 2k-1 < 4k - k`).
   `nodes_vp_deriv`: `M⁻¹ ∑_l ‖V'(t_l)‖ ≤ 2·5·(2k) + 5k = 25k` (`nodes_fejer_deriv` twice).
   Together: `bernstein_trig`.
4. `exists_trig_eq_poly_sin`: `θ ↦ P(sin θ)` is a trigonometric polynomial of degree
   `≤ natDegree P` (`sin θ = (e^{iθ} - e^{-iθ})/(2i)`; helpers `exists_trig_of_le`,
   `exists_trig_mul`, or a direct binomial expansion).  Since `(P ∘ sin)'(0) = P'(0)` and
   `sin θ ∈ [-1,1]`, `bernstein_trig` gives `bernstein_center` (for `k = 0`, use the degree
   bound `max k 1 = 1`).

The three glue steps (`nodes_vp_deriv` from `nodes_fejer_deriv`, `bernstein_trig` from
`vp_quadrature` and `nodes_vp_deriv`, `bernstein_center` from `exists_trig_eq_poly_sin` and
`bernstein_trig`) use the concrete bounds in the statements below.


## Main statements
* `bernstein_trig : ‖T'(0)‖ ≤ 25·k·S` for `T = trig k c` with `‖T‖ ≤ S` on `ℝ`;
* `bernstein_center : |P'(0)| ≤ 25·max k 1·S` for `natDegree P ≤ k` and `|P| ≤ S` on `[-1,1]`;
* `bernstein_center_deriv`, `bernstein_coeff_one`: the same bound for
  `deriv (fun x => P.eval x) 0` and for `P.coeff 1`;
* `C_B = 25` (an `abbrev`, so a bound written with `C_B` is closed by the `25` statements).

## Deviations from the plan's pseudocode
* Node sums run over `Finset.range M` with the node `quadNode M l` (not `Fin M`).
* The quadrature identity of E10 step 3 is stated in the form `T'(0) = M⁻¹ ∑_l T(-t_l) V'(t_l)`
  (`vp_quadrature`), so that `nodes_vp_deriv` is evaluated at the nodes `t_l` themselves.
* New names (not in the plan's list): `trig_coeff_quadrature`, `vpKernel`, `vp_quadrature`,
  `nodes_vp_deriv`, `exists_trig_of_le`, `exists_trig_mul`, `exists_trig_eq_poly_sin`,
  `bernstein_center_deriv`, `bernstein_coeff_one`, `C_B_eq`.
-/

namespace Indefinite.LC
noncomputable section

open Polynomial

/-! ### Quadrature at the `M`-th roots of unity (E10, step 2) -/

/-- **Roots-of-unity quadrature**: `M⁻¹ ∑_{l<M} e^{ij·2πl/M} = [M ∣ j]` for `M > 0`
(`IsPrimitiveRoot.geom_sum_eq_zero` with `Complex.isPrimitiveRoot_exp`, or `geom_sum_eq` with
`Complex.exp_eq_one_iff`). -/
theorem roots_quadrature {M : ℕ} (hM : 0 < M) (j : ℤ) :
    (M : ℂ)⁻¹ * ∑ l ∈ Finset.range M, Complex.exp (j * quadNode M l * Complex.I) =
      if (M : ℤ) ∣ j then 1 else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hprim := Complex.isPrimitiveRoot_exp M hM.ne'
  have hterm : ∀ l : ℕ, Complex.exp (j * quadNode M l * Complex.I) =
      (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) ^ l := by
    intro l
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    simp only [quadNode]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  have hζM : (Complex.exp (2 * Real.pi * Complex.I / M) ^ j) ^ M = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hprim.pow_eq_one,
      one_zpow]
  split_ifs with hdvd
  · have hζ1 : Complex.exp (2 * Real.pi * Complex.I / M) ^ j = 1 :=
      (hprim.zpow_eq_one_iff_dvd j).mpr hdvd
    rw [hζ1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hM0
  · have hζ1 : Complex.exp (2 * Real.pi * Complex.I / M) ^ j ≠ 1 :=
      fun h => hdvd ((hprim.zpow_eq_one_iff_dvd j).mp h)
    rw [geom_sum_eq hζ1, hζM, sub_self, zero_div, mul_zero]

/-- **Coefficient extraction**: for `R = trig m d` and `m + |j| < M`,
`M⁻¹ ∑_{l<M} e^{-ijt_l} R(t_l)` is the `j`-th coefficient of `R` (zero if `|j| > m`).
Expand `R`, exchange the sums and use `roots_quadrature` for `j' - j`: since
`|j' - j| ≤ m + |j| < M`, `M ∣ j' - j` only for `j' = j`. -/
theorem trig_coeff_quadrature {m M : ℕ} {j : ℤ} (hM : (m : ℤ) + |j| < M) (d : ℤ → ℂ) :
    (M : ℂ)⁻¹ * ∑ l ∈ Finset.range M,
        Complex.exp (-(j * quadNode M l * Complex.I)) * trig m d (quadNode M l) =
      if |j| ≤ (m : ℤ) then d j else 0 := by
  have hMpos : 0 < M := by
    have h := abs_nonneg j
    omega
  have hexp : ∀ l : ℕ, Complex.exp (-(j * quadNode M l * Complex.I)) * trig m d (quadNode M l) =
      ∑ j' ∈ Finset.Icc (-(m : ℤ)) m,
        d j' * Complex.exp (((j' - j : ℤ) : ℂ) * quadNode M l * Complex.I) := by
    intro l
    rw [trig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun l _ => hexp l, Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ j' ∈ Finset.Icc (-(m : ℤ)) m,
      (M : ℂ)⁻¹ * ∑ l ∈ Finset.range M,
          d j' * Complex.exp (((j' - j : ℤ) : ℂ) * quadNode M l * Complex.I) =
        if j' = j then d j' else 0 := by
    intro j' hj'
    rw [← Finset.mul_sum, mul_left_comm, roots_quadrature hMpos]
    have hiff : (M : ℤ) ∣ (j' - j) ↔ j' = j := by
      constructor
      · intro hdvd
        have hj'' := Finset.mem_Icc.mp hj'
        have habs : |j' - j| < (M : ℤ) := by
          rw [abs_lt]
          rcases abs_cases j with ⟨hj1, _⟩ | ⟨hj1, _⟩ <;> constructor <;> omega
        have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
        omega
      · rintro rfl
        simp
    by_cases h : j' = j
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  by_cases h : |j| ≤ (m : ℤ)
  · rw [if_pos (Finset.mem_Icc.mpr (abs_le.mp h)), if_pos h]
  · rw [if_neg (fun h' => h (abs_le.mpr (Finset.mem_Icc.mp h'))), if_neg h]

/-! ### The de la Vallée-Poussin kernel (E10, steps 1 and 3) -/

/-- The de la Vallée-Poussin kernel `V_k = 2 K_{2k-1} - K_{k-1}` (used for `k ≥ 1`): its
coefficients are `1` for `|j| ≤ k` and its degree is `≤ 2k - 1`. -/
def vpKernel (k : ℕ) (θ : ℝ) : ℂ := 2 * fejer (2 * k - 1) θ - fejer (k - 1) θ

theorem hasDerivAt_vpKernel (k : ℕ) (θ : ℝ) :
    HasDerivAt (vpKernel k) (2 * deriv (fejer (2 * k - 1)) θ - deriv (fejer (k - 1)) θ) θ :=
  (((differentiable_fejer (2 * k - 1) θ).hasDerivAt).const_mul (2 : ℂ)).sub
    (differentiable_fejer (k - 1) θ).hasDerivAt

theorem deriv_vpKernel (k : ℕ) (θ : ℝ) :
    deriv (vpKernel k) θ = 2 * deriv (fejer (2 * k - 1)) θ - deriv (fejer (k - 1)) θ :=
  (hasDerivAt_vpKernel k θ).deriv

namespace LCBernsteinAux

/-- The coefficients of `V_k'` at `|j| ≤ k` (E10, steps 1 and 3): with `M = 4k` nodes,
`M⁻¹ ∑_l e^{-ijt_l} V_k'(t_l) = ij`. -/
theorem vp_coeff {k : ℕ} (hk : 1 ≤ k) {j : ℤ} (hj : |j| ≤ (k : ℤ)) :
    ((4 * k : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
        Complex.exp (-(j * quadNode (4 * k) l * Complex.I)) *
          deriv (vpKernel k) (quadNode (4 * k) l) = (j : ℂ) * Complex.I := by
  have hsplit : ((4 * k : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
        Complex.exp (-(j * quadNode (4 * k) l * Complex.I)) *
          deriv (vpKernel k) (quadNode (4 * k) l) =
      2 * (((4 * k : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
        Complex.exp (-(j * quadNode (4 * k) l * Complex.I)) *
          trig (2 * k - 1) (fun j => fejerCoeff (2 * k - 1) j * (j * Complex.I))
            (quadNode (4 * k) l)) -
      ((4 * k : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
        Complex.exp (-(j * quadNode (4 * k) l * Complex.I)) *
          trig (k - 1) (fun j => fejerCoeff (k - 1) j * (j * Complex.I))
            (quadNode (4 * k) l) := by
    simp only [deriv_vpKernel, deriv_fejer, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hA := trig_coeff_quadrature (m := 2 * k - 1) (M := 4 * k) (j := j) (by omega)
    (fun j => fejerCoeff (2 * k - 1) j * (j * Complex.I))
  have hB := trig_coeff_quadrature (m := k - 1) (M := 4 * k) (j := j) (by omega)
    (fun j => fejerCoeff (k - 1) j * (j * Complex.I))
  rw [hsplit, hA, hB, if_pos (by omega)]
  have e1 : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have e2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  by_cases hjk : |j| ≤ ((k - 1 : ℕ) : ℤ)
  · rw [if_pos hjk]
    simp only [fejerCoeff, e1, e2]
    have hr : 2 * (1 - |(j : ℝ)| / (2 * (k : ℝ))) - (1 - |(j : ℝ)| / (k : ℝ)) = 1 := by ring
    have hc : 2 * (((1 - |(j : ℝ)| / (2 * (k : ℝ))) : ℝ) : ℂ) -
        (((1 - |(j : ℝ)| / (k : ℝ)) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hr
    linear_combination ((j : ℂ) * Complex.I) * hc
  · rw [if_neg hjk]
    have hjk' : |j| = (k : ℤ) := by omega
    have hjr : |(j : ℝ)| = (k : ℝ) := by
      rw [← Int.cast_abs, hjk', Int.cast_natCast]
    simp only [fejerCoeff, e1, hjr]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr : 2 * (1 - (k : ℝ) / (2 * (k : ℝ))) = 1 := by field
    have hc : 2 * (((1 - (k : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) = 1 := by exact_mod_cast hr
    linear_combination ((j : ℂ) * Complex.I) * hc

/-- Linearity of `trig` in the coefficients, for a finite sum of coefficient families. -/
theorem trig_finset_sum {ι : Type*} (s : Finset ι) (K : ℕ) (c : ι → ℤ → ℂ) (θ : ℝ) :
    trig K (fun j => ∑ i ∈ s, c i j) θ = ∑ i ∈ s, trig K (c i) θ := by
  simp only [trig, Finset.sum_mul]
  exact Finset.sum_comm

end LCBernsteinAux

/-- **The discrete de la Vallée-Poussin identity** (E10, step 3): with `M = 4k` nodes,
`T'(0) = M⁻¹ ∑_{l<M} T(-t_l) V_k'(t_l)` for every `T = trig k c`, `k ≥ 1`.
Both sides are linear in `c`; for `T = e^{ijθ}` (`|j| ≤ k`) the right side is the `j`-th
coefficient of `V_k' = 2 K_{2k-1}' - K_{k-1}'` (`trig_coeff_quadrature`, `deriv_fejer`), i.e.
`ij·(2(1 - |j|/(2k)) - (1 - |j|/k)) = ij` for `|j| ≤ k - 1` and `ij·2(1 - 1/2) = ij` for
`|j| = k`. -/
theorem vp_quadrature {k : ℕ} (hk : 1 ≤ k) (c : ℤ → ℂ) :
    deriv (trig k c) 0 =
      ((4 * k : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
        trig k c (-quadNode (4 * k) l) * deriv (vpKernel k) (quadNode (4 * k) l) := by
  have hcoef : ∀ j ∈ Finset.Icc (-(k : ℤ)) k,
      ((4 * k : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
          Complex.exp (-(j * quadNode (4 * k) l * Complex.I)) *
            deriv (vpKernel k) (quadNode (4 * k) l) = (j : ℂ) * Complex.I :=
    fun j hj => LCBernsteinAux.vp_coeff hk (abs_le.mpr (Finset.mem_Icc.mp hj))
  rw [deriv_trig]
  have hL : trig k (fun j => c j * ((j : ℂ) * Complex.I)) 0 =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, c j * ((j : ℂ) * Complex.I) := by
    simp [trig]
  rw [hL]
  have hR : ∀ l : ℕ, trig k c (-quadNode (4 * k) l) * deriv (vpKernel k) (quadNode (4 * k) l) =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, c j * (Complex.exp (-(j * quadNode (4 * k) l * Complex.I)) *
        deriv (vpKernel k) (quadNode (4 * k) l)) := by
    intro l
    rw [trig, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    congr 3
    push_cast
    ring
  rw [Finset.sum_congr rfl fun l _ => hR l, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum, mul_left_comm _ (c j), hcoef j hj]

/-- **Node sum of `V_k'`** (E10, end of step 5): `M⁻¹ ∑_{l<M} ‖V_k'(t_l)‖ ≤ 25k` for `M = 4k`,
from `deriv_vpKernel` and `nodes_fejer_deriv` with `m = 2k-1` (`2(m+1) = 4k`) and `m = k-1`. -/
theorem nodes_vp_deriv {k : ℕ} (hk : 1 ≤ k) :
    ((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k), ‖deriv (vpKernel k) (quadNode (4 * k) l)‖ ≤
      25 * k := by
  have h1 := nodes_fejer_deriv (m := 2 * k - 1) (M := 4 * k) (by omega)
  have h2 := nodes_fejer_deriv (m := k - 1) (M := 4 * k) (by omega)
  have c1 : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [c1] at h1
  rw [c2] at h2
  have hM : (0 : ℝ) ≤ ((4 * k : ℕ) : ℝ)⁻¹ := by positivity
  have hpt : ∀ l ∈ Finset.range (4 * k), ‖deriv (vpKernel k) (quadNode (4 * k) l)‖ ≤
      2 * ‖deriv (fejer (2 * k - 1)) (quadNode (4 * k) l)‖ +
        ‖deriv (fejer (k - 1)) (quadNode (4 * k) l)‖ := by
    intro l _
    rw [deriv_vpKernel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_two]
  calc ((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k), ‖deriv (vpKernel k) (quadNode (4 * k) l)‖
      ≤ ((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
          (2 * ‖deriv (fejer (2 * k - 1)) (quadNode (4 * k) l)‖ +
            ‖deriv (fejer (k - 1)) (quadNode (4 * k) l)‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hM
    _ = 2 * (((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
            ‖deriv (fejer (2 * k - 1)) (quadNode (4 * k) l)‖) +
          ((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
            ‖deriv (fejer (k - 1)) (quadNode (4 * k) l)‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 2 * (5 * (2 * k)) + 5 * k := by gcongr
    _ = 25 * k := by ring

/-! ### Bernstein's inequality -/

/-- **Bernstein's inequality at `0` for trigonometric polynomials** (E10 (a), `C_B = 25`):
if `‖trig k c θ‖ ≤ S` for all `θ`, then `‖(trig k c)'(0)‖ ≤ 25 k S`.
For `k = 0` the derivative vanishes; for `k ≥ 1` combine `vp_quadrature` and `nodes_vp_deriv`. -/
theorem bernstein_trig {k : ℕ} (c : ℤ → ℂ) {S : ℝ} (hS : ∀ θ : ℝ, ‖trig k c θ‖ ≤ S) :
    ‖deriv (trig k c) 0‖ ≤ 25 * k * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [deriv_trig]
    simp [trig]
  · rw [vp_quadrature hk c, norm_mul, norm_inv, Complex.norm_natCast]
    have hM : (0 : ℝ) ≤ ((4 * k : ℕ) : ℝ)⁻¹ := by positivity
    calc ((4 * k : ℕ) : ℝ)⁻¹ * ‖∑ l ∈ Finset.range (4 * k),
            trig k c (-quadNode (4 * k) l) * deriv (vpKernel k) (quadNode (4 * k) l)‖
        ≤ ((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
            S * ‖deriv (vpKernel k) (quadNode (4 * k) l)‖ := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)) hM
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _)
      _ = S * (((4 * k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (4 * k),
            ‖deriv (vpKernel k) (quadNode (4 * k) l)‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ S * (25 * k) := mul_le_mul_of_nonneg_left (nodes_vp_deriv hk) hS0
      _ = 25 * k * S := by ring

/-- Raising the degree bound of a trigonometric polynomial (set the coefficients outside
`[-k, k]` to zero).  Helper for `exists_trig_eq_poly_sin`. -/
theorem exists_trig_of_le {k k' : ℕ} (h : k ≤ k') (c : ℤ → ℂ) :
    ∃ c' : ℤ → ℂ, ∀ θ : ℝ, trig k' c' θ = trig k c θ := by
  refine ⟨fun j => if j ∈ Finset.Icc (-(k : ℤ)) k then c j else 0, fun θ => ?_⟩
  have hsub : Finset.Icc (-(k : ℤ)) k ⊆ Finset.Icc (-(k' : ℤ)) k' := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  simp only [trig]
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
  · intro j _ hj
    rw [if_neg hj, zero_mul]

/-- Products of trigonometric polynomials: degrees add (the coefficients are the convolution
`e n = ∑_{j + j' = n} c j c' j'`).  Helper for `exists_trig_eq_poly_sin`. -/
theorem exists_trig_mul (k k' : ℕ) (c c' : ℤ → ℂ) :
    ∃ e : ℤ → ℂ, ∀ θ : ℝ, trig k c θ * trig k' c' θ = trig (k + k') e θ := by
  refine ⟨fun n => ∑ j ∈ Finset.Icc (-(k : ℤ)) k, ∑ j' ∈ Finset.Icc (-(k' : ℤ)) k',
    if n = j + j' then c j * c' j' else 0, fun θ => ?_⟩
  simp only [trig]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  rw [Finset.sum_ite_eq']
  have hj1 := Finset.mem_Icc.mp hj
  have hj2 := Finset.mem_Icc.mp hj'
  rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **`P(sin θ)` is a trigonometric polynomial** of degree `≤ k` when `natDegree P ≤ k`
(E10, step 6): `sin θ = trig 1 c₁ θ` with `c₁ 1 = 1/(2i)`, `c₁ (-1) = -1/(2i)`, so `sin^r` has
degree `≤ r` (`exists_trig_mul`), and `P(sin θ) = ∑_{r ≤ k} P.coeff r · sin^r θ`
(`trig_add`, `const_mul_trig`, `exists_trig_of_le`). -/
theorem exists_trig_eq_poly_sin {k : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ k) :
    ∃ c : ℤ → ℂ, ∀ θ : ℝ, trig k c θ = ((P.eval (Real.sin θ) : ℝ) : ℂ) := by
  have hsin : ∀ θ : ℝ, trig 1 (fun j => -((j : ℂ) * Complex.I) / 2) θ =
      ((Real.sin θ : ℝ) : ℂ) := by
    intro θ
    simp only [trig, LCBernsteinAAux.sum_Icc_symm, Finset.range_one, Finset.sum_singleton]
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    ring_nf
  have hpow : ∀ r : ℕ, ∃ c : ℤ → ℂ, ∀ θ : ℝ, trig r c θ = ((Real.sin θ ^ r : ℝ) : ℂ) := by
    intro r
    induction r with
    | zero => exact ⟨fun _ => 1, fun θ => by simp [trig]⟩
    | succ r ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨e, he⟩ := exists_trig_mul r 1 c (fun j => -((j : ℂ) * Complex.I) / 2)
      exact ⟨e, fun θ => by rw [← he, hc, hsin]; push_cast; ring⟩
  have hmono : ∀ r, r ≤ k → ∃ c : ℤ → ℂ, ∀ θ : ℝ,
      trig k c θ = ((P.coeff r * Real.sin θ ^ r : ℝ) : ℂ) := by
    intro r hr
    obtain ⟨c, hc⟩ := hpow r
    obtain ⟨c', hc'⟩ := exists_trig_of_le hr c
    exact ⟨fun j => (P.coeff r : ℂ) * c' j, fun θ => by
      rw [← const_mul_trig, hc', hc, Complex.ofReal_mul]⟩
  choose! cs hcs using hmono
  refine ⟨fun j => ∑ r ∈ Finset.range (P.natDegree + 1), cs r j, fun θ => ?_⟩
  rw [LCBernsteinAux.trig_finset_sum, Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  exact hcs r (by have := Finset.mem_range.mp hr; omega) θ

/-- The Bernstein constant `C_B` of the plans (lower-core E10, master plan §3.4).  Any absolute
constant works; the route of E10 gives `25`.  It is an `abbrev`, so `C_B * x` and `25 * x` are
definitionally equal at reducible transparency. -/
abbrev C_B : ℝ := 25

theorem C_B_eq : C_B = 25 := rfl

/-- **Bernstein's inequality at the center** (E10 (b), `C_B = 25`): for a real polynomial `P`
with `natDegree P ≤ k` and `|P(x)| ≤ S` on `[-1,1]`, `|P'(0)| ≤ 25 · max k 1 · S`.
Route: `exists_trig_eq_poly_sin` with degree `max k 1`, then `bernstein_trig`;
`(P ∘ sin)'(0) = P'(sin 0) cos 0 = P'(0)` and `|P(sin θ)| ≤ S`. -/
theorem bernstein_center {k : ℕ} {S : ℝ} (P : ℝ[X]) (hP : P.natDegree ≤ k)
    (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ S) :
    |P.derivative.eval 0| ≤ 25 * max k 1 * S := by
  obtain ⟨c, hc⟩ := exists_trig_eq_poly_sin (k := max k 1) P (hP.trans (le_max_left _ _))
  have hfun : trig (max k 1) c = fun θ => ((P.eval (Real.sin θ) : ℝ) : ℂ) := funext hc
  have hbound : ∀ θ : ℝ, ‖trig (max k 1) c θ‖ ≤ S := by
    intro θ
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    exact hS _ ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  have hB := bernstein_trig c hbound
  have hder : HasDerivAt (fun θ : ℝ => ((P.eval (Real.sin θ) : ℝ) : ℂ))
      ((P.derivative.eval 0 : ℝ) : ℂ) 0 := by
    have := ((P.hasDerivAt (Real.sin 0)).comp 0 (Real.hasDerivAt_sin 0)).ofReal_comp
    simp only [Function.comp_def, Real.sin_zero, Real.cos_zero, mul_one] at this
    exact this
  rw [hfun, hder.deriv, Complex.norm_real, Real.norm_eq_abs] at hB
  exact hB

/-- `bernstein_center` for the derivative of the polynomial function `x ↦ P(x)`. -/
theorem bernstein_center_deriv {k : ℕ} {S : ℝ} (P : ℝ[X]) (hP : P.natDegree ≤ k)
    (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ S) :
    |deriv (fun x => P.eval x) 0| ≤ 25 * max k 1 * S := by
  rw [Polynomial.deriv]
  exact bernstein_center P hP hS

/-- `bernstein_center` for the linear coefficient `P.coeff 1 = P'(0)` (the form used twice by
`TCBernstein2`). -/
theorem bernstein_coeff_one {k : ℕ} {S : ℝ} (P : ℝ[X]) (hP : P.natDegree ≤ k)
    (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ S) :
    |P.coeff 1| ≤ 25 * max k 1 * S := by
  have h := bernstein_center P hP hS
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at h
  simpa using h

end
end Indefinite.LC
