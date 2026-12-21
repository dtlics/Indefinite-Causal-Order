import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Proposition 8, analytic inputs: Markov's inequality and roots-of-unity averages

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`, Section
"The cubic bound on a qubit" of the paper).  Everything here is about polynomials in one variable.

* `qc_markov_endpoint` : Markov's inequality `|p'(0)| ≤ 2 n² sup_{[0,1]} |p|` for a real polynomial
  of degree `≤ n` (`n ≥ 1`).  The paper applies Bernstein's inequality to a trigonometric
  polynomial in `x` (with `r = sin x`); we substitute `s = r²` and use Markov's inequality on
  `[0,1]` instead.  This gives the same `q² ε` term, with constant `8` instead of `2`.
* `qc_phase_filter` : averaging a polynomial in `z, z̄` over `z = r ω^k`, where `ω` is a primitive
  `N`-th root of unity and `N` exceeds the degree, keeps exactly the terms `z^a z̄^a`
  ("Average over φ").
* `qc_parseval`, `qc_linear_coeff_le` : Parseval on the circle `|z| = r` for families of
  polynomials ("Averaging the vector inside the norm after division by z picks out its linear
  coefficient").
* `qc_one_add_inv_pow_le` : `(1 + 1/q)^(q+1) ≤ 8` ("On |z| = 1/√q the right side is O(√ε)").
-/

namespace Indefinite
noncomputable section

namespace QCAnalysisAux

open Polynomial

/-- The polynomial `∑_{a ≤ n} p_a X^a`: its degree, its values and its derivative at `0`. -/
theorem exists_poly {n : ℕ} (hn : 1 ≤ n) (p : ℕ → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧
      (∀ s, P.eval s = ∑ a ∈ Finset.range (n + 1), p a * s ^ a) ∧
      (derivative P).eval 0 = p 1 := by
  refine ⟨∑ a ∈ Finset.range (n + 1), C (p a) * X ^ a, ?_, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun a ha =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  · intro s
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun a _ => by rw [eval_mul, eval_C, eval_pow, eval_X]
  · rw [← coeff_zero_eq_eval_zero, coeff_derivative, finsetSum_coeff,
      Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow, if_neg (show ¬(0 + 1 = b) by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- One half of Markov's inequality at the endpoint `0` of `[0,1]`, for `δ > 0`: the affine
change of variables `s = (1 - x)/2` and the Chebyshev bound `Q'(1) ≤ T_n'(1) = n²` for
`Q = P((1 - x)/2)/δ`, which is bounded by `1` on `[-1,1]`. -/
theorem markov_poly {n : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hbnd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ δ) :
    -(derivative P).eval 0 ≤ 2 * (n : ℝ) ^ 2 * δ := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ[X], L = C (-1 / 2) * X + C (1 / 2) := ⟨_, rfl⟩
  have hLdeg : L.natDegree ≤ 1 := by rw [hL]; exact natDegree_linear_le
  have hLeval : ∀ x : ℝ, L.eval x = -1 / 2 * x + 1 / 2 := fun x => by
    rw [hL, eval_add, eval_mul, eval_C, eval_X, eval_C]
  have hLder : derivative L = C (-1 / 2) := by
    rw [hL, derivative_add, derivative_C_mul_X, derivative_C, add_zero]
  have hQdeg : (C δ⁻¹ * P.comp L).degree ≤ n := by
    apply degree_le_of_natDegree_le
    calc (C δ⁻¹ * P.comp L).natDegree ≤ (P.comp L).natDegree := natDegree_C_mul_le _ _
      _ ≤ P.natDegree * L.natDegree := natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hP hLdeg
      _ = n := mul_one n
  have hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C δ⁻¹ * P.comp L).eval x| ≤ 1 := by
    intro x hx
    have hs : (-1 / 2 * x + 1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := hbnd _ hs
    rw [eval_mul, eval_C, eval_comp, hLeval, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    calc δ⁻¹ * |P.eval (-1 / 2 * x + 1 / 2)| ≤ δ⁻¹ * δ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
      _ = 1 := inv_mul_cancel₀ hδ.ne'
  have hL1 : L.eval 1 = 0 := by rw [hLeval]; norm_num
  have hcheb := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (le_refl (1 : ℝ)) hQdeg hQbnd
  simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, derivative_C_mul,
    derivative_comp, hLder, eval_mul, eval_C, eval_comp, hL1, Int.cast_natCast] at hcheb
  have key : 2 * δ * (δ⁻¹ * (-1 / 2 * (derivative P).eval 0)) = -(derivative P).eval 0 := by
    rw [show 2 * δ * (δ⁻¹ * (-1 / 2 * (derivative P).eval 0)) =
      -((δ * δ⁻¹) * (derivative P).eval 0) by ring, mul_inv_cancel₀ hδ.ne', one_mul]
  have h2 := mul_le_mul_of_nonneg_left hcheb (by positivity : (0 : ℝ) ≤ 2 * δ)
  linarith

end QCAnalysisAux

/-- **Markov's inequality at the endpoint `0` of `[0,1]`** (used in place of Bernstein's inequality
in the proof of Proposition 8).  If the real polynomial `s ↦ ∑_{a ≤ n} p_a s^a` (`n ≥ 1`) is bounded
by `δ` on `[0,1]`, then its derivative at `0`, which is `p_1`, is at most `2 n² δ` in absolute
value.  (Mathlib: `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` with
`k = 1` at the point `1`, after the affine change of variables `s = (1 - x)/2`.) -/
theorem qc_markov_endpoint {n : ℕ} (hn : 1 ≤ n) (p : ℕ → ℝ) (δ : ℝ)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, |∑ a ∈ Finset.range (n + 1), p a * s ^ a| ≤ δ) :
    |p 1| ≤ 2 * (n : ℝ) ^ 2 * δ := by
  obtain ⟨P, hPdeg, hPeval, hPder⟩ := QCAnalysisAux.exists_poly hn p
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := mul_pos two_pos (pow_pos hnpos 2)
  have hmain : ∀ ε : ℝ, 0 < ε → |p 1| ≤ 2 * (n : ℝ) ^ 2 * (δ + ε) := by
    intro ε hε
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hp 0 ⟨le_refl 0, zero_le_one⟩)
    have hbnd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ δ + ε := fun s hs => by
      rw [hPeval]; linarith [hp s hs]
    have hbnd' : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(-P).eval s| ≤ δ + ε := fun s hs => by
      rw [Polynomial.eval_neg, abs_neg]; exact hbnd s hs
    have h1 := QCAnalysisAux.markov_poly (n := n) P hPdeg (δ + ε) (by linarith) hbnd
    have h2 := QCAnalysisAux.markov_poly (n := n) (-P)
      (by rw [Polynomial.natDegree_neg]; exact hPdeg) (δ + ε) (by linarith) hbnd'
    rw [hPder] at h1
    rw [Polynomial.derivative_neg, Polynomial.eval_neg, hPder, neg_neg] at h2
    exact abs_le.mpr ⟨by linarith, h2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := hmain (ε / (2 * (n : ℝ) ^ 2)) (div_pos hε hn0)
  have he : 2 * (n : ℝ) ^ 2 * (ε / (2 * (n : ℝ) ^ 2)) = ε := mul_div_cancel₀ ε hn0.ne'
  calc |p 1| ≤ 2 * (n : ℝ) ^ 2 * (δ + ε / (2 * (n : ℝ) ^ 2)) := h
    _ = 2 * (n : ℝ) ^ 2 * δ + ε := by rw [mul_add, he]

/-- **Phase average.**  Averaging over the `N`-th roots of unity, with `z_k = r ω^k` and
`z̄_k = r ω̄^k`, keeps only the diagonal terms `z^a z̄^a = r^{2a}` of a polynomial in `z, z̄`
whose exponents are all `< N`. -/
theorem qc_phase_filter {n N : ℕ} (hN : n < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (r : ℝ)
    (c : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        c a b * ((r : ℂ) * ω ^ k) ^ a * ((r : ℂ) * star ω ^ k) ^ b =
      (N : ℂ) * ∑ a ∈ Finset.range (n + 1), c a a * (r : ℂ) ^ (2 * a) := by
  have hN0 : N ≠ 0 := by omega
  have hω0 : ω ≠ 0 := hω.ne_zero hN0
  have hstar : star ω = ω⁻¹ := (Complex.inv_eq_conj (hω.norm'_eq_one hN0)).symm
  have hgeom : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range N, (ω ^ a * star ω ^ b) ^ k = if a = b then (N : ℂ) else 0 := by
    intro a ha b hb
    have ha' : a < N := by rw [Finset.mem_range] at ha; omega
    have hb' : b < N := by rw [Finset.mem_range] at hb; omega
    rw [hstar, inv_pow]
    split_ifs with hab
    · subst hab
      rw [mul_inv_cancel₀ (pow_ne_zero _ hω0)]
      simp
    · have hx : ω ^ a * (ω ^ b)⁻¹ ≠ 1 := fun h =>
        hab (hω.pow_inj ha' hb' ((mul_inv_eq_one₀ (pow_ne_zero _ hω0)).mp h))
      have hxN : (ω ^ a * (ω ^ b)⁻¹) ^ N = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm b N, pow_mul,
          pow_mul, hω.pow_eq_one]
        simp
      rw [geom_sum_eq hx, hxN, sub_self, zero_div]
  have step1 : ∀ k ∈ Finset.range N,
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        c a b * ((r : ℂ) * ω ^ k) ^ a * ((r : ℂ) * star ω ^ k) ^ b =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        c a b * (r : ℂ) ^ (a + b) * (ω ^ a * star ω ^ b) ^ k := fun k _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have step2 : ∀ a ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range N, ∑ b ∈ Finset.range (n + 1),
        c a b * (r : ℂ) ^ (a + b) * (ω ^ a * star ω ^ b) ^ k =
      (N : ℂ) * (c a a * (r : ℂ) ^ (2 * a)) := by
    intro a ha
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · rw [← Finset.mul_sum, hgeom a ha a ha, if_pos rfl, two_mul]; ring
    · intro b hb hba
      rw [← Finset.mul_sum, hgeom a ha b hb, if_neg (Ne.symm hba), mul_zero]
    · intro h; exact absurd ha h
  rw [Finset.sum_congr rfl step1, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl step2

/-- **Parseval on a circle** for a finite family of polynomials of degree `≤ D < N`. -/
theorem qc_parseval {ι : Type*} [Fintype ι] {D N : ℕ} (hN : D < N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (r : ℝ) (g : ι → ℕ → ℂ) :
    ∑ k ∈ Finset.range N, ∑ i,
        ‖∑ n ∈ Finset.range (D + 1), g i n * ((r : ℂ) * ω ^ k) ^ n‖ ^ 2 =
      (N : ℝ) * ∑ i, ∑ n ∈ Finset.range (D + 1), r ^ (2 * n) * ‖g i n‖ ^ 2 := by
  have hms : ∀ z : ℂ, z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := fun z => Complex.mul_conj' z
  have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have key : ∀ i, ∑ k ∈ Finset.range N,
      ((‖∑ n ∈ Finset.range (D + 1), g i n * ((r : ℂ) * ω ^ k) ^ n‖ : ℝ) : ℂ) ^ 2 =
      (N : ℂ) * ∑ n ∈ Finset.range (D + 1), (r : ℂ) ^ (2 * n) * ((‖g i n‖ : ℝ) : ℂ) ^ 2 := by
    intro i
    have hterm : ∀ k ∈ Finset.range N,
        ((‖∑ n ∈ Finset.range (D + 1), g i n * ((r : ℂ) * ω ^ k) ^ n‖ : ℝ) : ℂ) ^ 2 =
        ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          g i a * star (g i b) * ((r : ℂ) * ω ^ k) ^ a * ((r : ℂ) * star ω ^ k) ^ b := by
      intro k _
      rw [← hms, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [star_mul', star_pow, hsr]
      ring
    calc _ = ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
            g i a * star (g i b) * ((r : ℂ) * ω ^ k) ^ a * ((r : ℂ) * star ω ^ k) ^ b :=
          Finset.sum_congr rfl hterm
      _ = (N : ℂ) * ∑ a ∈ Finset.range (D + 1), g i a * star (g i a) * (r : ℂ) ^ (2 * a) :=
          qc_phase_filter hN hω r (fun a b => g i a * star (g i b))
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hms]; ring
  have hC : ∑ k ∈ Finset.range N, ∑ i,
      ((‖∑ n ∈ Finset.range (D + 1), g i n * ((r : ℂ) * ω ^ k) ^ n‖ : ℝ) : ℂ) ^ 2 =
      (N : ℂ) * ∑ i, ∑ n ∈ Finset.range (D + 1), (r : ℂ) ^ (2 * n) * ((‖g i n‖ : ℝ) : ℂ) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => key i
  exact_mod_cast hC

/-- The linear coefficients of a family of polynomials are controlled by their mean square on the
circle `|z| = r` (a consequence of `qc_parseval`). -/
theorem qc_linear_coeff_le {ι : Type*} [Fintype ι] {D N : ℕ} (hD : 1 ≤ D) (hN : D < N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (r : ℝ) (g : ι → ℕ → ℂ) :
    (N : ℝ) * (r ^ 2 * ∑ i, ‖g i 1‖ ^ 2) ≤
      ∑ k ∈ Finset.range N, ∑ i,
        ‖∑ n ∈ Finset.range (D + 1), g i n * ((r : ℂ) * ω ^ k) ^ n‖ ^ 2 := by
  rw [qc_parseval hN hω r g]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (1 : ℕ) ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
  calc r ^ 2 * ‖g i 1‖ ^ 2 = r ^ (2 * 1) * ‖g i 1‖ ^ 2 := by norm_num
    _ ≤ ∑ n ∈ Finset.range (D + 1), r ^ (2 * n) * ‖g i n‖ ^ 2 :=
      Finset.single_le_sum (f := fun n => r ^ (2 * n) * ‖g i n‖ ^ 2)
        (fun n _ => mul_nonneg (by rw [pow_mul]; positivity) (by positivity)) h1

/-- `(1 + 1/q)^(q+1) ≤ 8` for `q ≥ 1`. -/
theorem qc_one_add_inv_pow_le {q : ℕ} (hq : 1 ≤ q) : (1 + 1 / (q : ℝ)) ^ (q + 1) ≤ 8 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have h0 : 0 ≤ 1 / (q : ℝ) := by positivity
  have h1 : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hqpos]; exact hq'
  have hle : 1 + 1 / (q : ℝ) ≤ Real.exp (1 / q) := by
    have := Real.add_one_le_exp (1 / (q : ℝ)); linarith
  -- `(1 + 1/q)^q ≤ e`
  have hexp : (1 + 1 / (q : ℝ)) ^ q ≤ Real.exp 1 := by
    calc (1 + 1 / (q : ℝ)) ^ q ≤ (Real.exp (1 / q)) ^ q :=
          pow_le_pow_left₀ (by linarith) hle q
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul, mul_one_div_cancel hqne]
  -- `e ≤ 4`, from `exp (-1/2) ≥ 1/2`
  have he : Real.exp 1 ≤ 4 := by
    have h5 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have h3 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h4 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 h5.le]
    have h6 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [h6]
    nlinarith
  calc (1 + 1 / (q : ℝ)) ^ (q + 1) = (1 + 1 / (q : ℝ)) ^ q * (1 + 1 / q) := pow_succ _ _
    _ ≤ Real.exp 1 * 2 := mul_le_mul hexp (by linarith) (by linarith) (Real.exp_pos 1).le
    _ ≤ 8 := by linarith

/-- Primitive roots of unity exist in `ℂ`. -/
theorem qc_exists_primitiveRoot {N : ℕ} (hN : 0 < N) : ∃ ω : ℂ, IsPrimitiveRoot ω N :=
  ⟨_, Complex.isPrimitiveRoot_exp N (Nat.pos_iff_ne_zero.mp hN)⟩

end
end Indefinite
