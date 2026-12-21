import Indefinite.Curves
import Indefinite.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equal response in the two directions, eq. (equal-response)

Let `T t` be a differentiable curve of operators `Fin d → Fin 2 × Fin d` whose restriction to
qubit inputs has the reflection shape at the basis `qubitCurve G t` for every `t`:
`T t * E = α t • R₊ + β t • R₋(U t)`.  The coefficients `α t, β t` need not be differentiable.
Only the identities

* `T(0,0)(1) + T(1,0)(1) = 0`,
* `(T(0,0)(1) - T(1,0)(1)) · ⟨1|Z_U|1⟩ = (T(0,1)(1) - T(1,1)(1)) · ⟨0|Z_U|1⟩`

(entries at control `c`, level `τ`, input level `1`) are used; they hold for every `t` and can be
differentiated at `t = 0`.  Since `⟨0|Z_U|1⟩ = -sin 2t` (resp. `-i sin 2t`) and
`⟨1|Z_U|1⟩ = -cos 2t`, the derivative `D` of `T` at `0` (resp. `i D`) satisfies the same two
equations in both directions:
`D(0,0)(1) = -D(1,0)(1) = T₀(0,1)(1) - T₀(1,1)(1)`.
This is the formal form of `⟨0|h = ⟨0|k = -2b` in the paper.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

variable {d : ℕ}

private theorem Response.qubitEmbed_apply (i : Fin d) (a : Fin 2) :
    qubitEmbed d i a = if (i : ℕ) = (a : ℕ) then 1 else 0 :=
  rfl

/-- Right multiplication by the qubit embedding selects the columns of the levels `0, 1`:
`(A * E) r a = A r (lvl a)`. -/
private theorem Response.mul_qubitEmbed_apply (hd : 2 ≤ d) {m : Type*} (A : Matrix m (Fin d) ℂ)
    (r : m) (a : Fin 2) : (A * qubitEmbed d) r a = A r (lvl hd a) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (lvl hd a)]
  · rw [Response.qubitEmbed_apply, if_pos (lvl_val hd a), mul_one]
  · intro i _ hi
    have hne : ¬ ((i : ℕ) = (a : ℕ)) := fun h => hi (Fin.ext (by rw [lvl_val]; exact h))
    rw [Response.qubitEmbed_apply, if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The two identities (with `α, β` eliminated) satisfied by an operator of reflection shape:
`T(0,0)(1) + T(1,0)(1) = 0` and
`(T(0,0)(1) - T(1,0)(1)) ⟨1|Z_U|1⟩ = (T(0,1)(1) - T(1,1)(1)) ⟨0|Z_U|1⟩`. -/
private theorem Response.shape_eqs (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    {T : Matrix (Fin 2 × Fin d) (Fin d) ℂ} (h : ReflShape d U T) :
    T (0, lvl hd 0) (lvl hd 1) + T (1, lvl hd 0) (lvl hd 1) = 0 ∧
      (T (0, lvl hd 0) (lvl hd 1) - T (1, lvl hd 0) (lvl hd 1)) * ZU d U (lvl hd 1) (lvl hd 1) =
        (T (0, lvl hd 1) (lvl hd 1) - T (1, lvl hd 1) (lvl hd 1)) *
          ZU d U (lvl hd 0) (lvl hd 1) := by
  obtain ⟨α, β, h⟩ := h
  have e : ∀ c τ : Fin 2, T (c, lvl hd τ) (lvl hd 1) =
      α * ((1 / 2 : ℂ) * qubitEmbed d (lvl hd τ) 1) +
        β * ((if c = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * ZU d U (lvl hd τ) (lvl hd 1)) := by
    intro c τ
    have h1 := congrArg (fun M : Matrix (Fin 2 × Fin d) (Fin 2) ℂ => M (c, lvl hd τ) 1) h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, reflKrausPlus, reflKrausMinus,
      Matrix.of_apply, Response.mul_qubitEmbed_apply hd] at h1
    exact h1
  have q0 : qubitEmbed d (lvl hd 0) 1 = 0 := by
    rw [Response.qubitEmbed_apply, if_neg (by rw [lvl_val]; decide)]
  have q1 : qubitEmbed d (lvl hd 1) 1 = 1 := by
    rw [Response.qubitEmbed_apply, if_pos (lvl_val hd 1)]
  have i0 : (if (0 : Fin 2) = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) = 1 / 2 := if_pos rfl
  have i1 : (if (1 : Fin 2) = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) = -(1 / 2) :=
    if_neg (by decide)
  rw [e 0 0, e 1 0, e 0 1, e 1 1, q0, q1, i0, i1]
  constructor <;> ring

/-- Differentiating the two identities at `0`. -/
private theorem Response.deriv_eqs {f00 f10 f01 f11 z01 z11 : ℝ → ℂ}
    {g00 g10 g01 g11 w01 w11 : ℂ}
    (h00 : HasDerivAt f00 g00 0) (h10 : HasDerivAt f10 g10 0) (h01 : HasDerivAt f01 g01 0)
    (h11 : HasDerivAt f11 g11 0) (hz01 : HasDerivAt z01 w01 0) (hz11 : HasDerivAt z11 w11 0)
    (hi : ∀ t, f00 t + f10 t = 0)
    (hii : ∀ t, (f00 t - f10 t) * z11 t = (f01 t - f11 t) * z01 t) :
    g00 + g10 = 0 ∧
      (g00 - g10) * z11 0 + (f00 0 - f10 0) * w11 =
        (g01 - g11) * z01 0 + (f01 0 - f11 0) * w01 := by
  constructor
  · have h1 : HasDerivAt (fun t => f00 t + f10 t) (g00 + g10) 0 := h00.fun_add h10
    have h3 : (fun t => f00 t + f10 t) = fun _ => (0 : ℂ) := funext hi
    rw [h3] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · have h1 : HasDerivAt (fun t => (f00 t - f10 t) * z11 t)
        ((g00 - g10) * z11 0 + (f00 0 - f10 0) * w11) 0 := (h00.fun_sub h10).fun_mul hz11
    have h2 : HasDerivAt (fun t => (f01 t - f11 t) * z01 t)
        ((g01 - g11) * z01 0 + (f01 0 - f11 0) * w01) 0 := (h01.fun_sub h11).fun_mul hz01
    have h3 : (fun t => (f00 t - f10 t) * z11 t) = fun t => (f01 t - f11 t) * z01 t :=
      funext hii
    rw [h3] at h1
    exact h1.unique h2

private theorem Response.hasDerivAt_neg_sin_two :
    HasDerivAt (fun t : ℝ => -((Real.sin (2 * t) : ℝ) : ℂ)) (-2) 0 := by
  have h := ((hasDerivAt_const_mul (x := (0 : ℝ)) (2 : ℝ)).sin).ofReal_comp.fun_neg
  convert h using 1
  rw [mul_zero, Real.cos_zero, one_mul, Complex.ofReal_ofNat]

private theorem Response.hasDerivAt_neg_cos_two :
    HasDerivAt (fun t : ℝ => -((Real.cos (2 * t) : ℝ) : ℂ)) 0 0 := by
  have h := ((hasDerivAt_const_mul (x := (0 : ℝ)) (2 : ℝ)).cos).ofReal_comp.fun_neg
  convert h using 1
  rw [mul_zero, Real.sin_zero, neg_zero, zero_mul, Complex.ofReal_zero, neg_zero]

private theorem Response.hasDerivAt_neg_I_sin_two :
    HasDerivAt (fun t : ℝ => -(Complex.I * ((Real.sin (2 * t) : ℝ) : ℂ)))
      (-(Complex.I * 2)) 0 := by
  have h := (((hasDerivAt_const_mul (x := (0 : ℝ)) (2 : ℝ)).sin).ofReal_comp.const_mul
    Complex.I).fun_neg
  convert h using 1
  rw [mul_zero, Real.cos_zero, one_mul, Complex.ofReal_ofNat]

/-- Response in the real direction. -/
theorem response_x (hd : 2 ≤ d) (T : ℝ → Matrix (Fin 2 × Fin d) (Fin d) ℂ)
    (D : Matrix (Fin 2 × Fin d) (Fin d) ℂ) (hT : HasMatDerivAt T D 0)
    (hshape : ∀ t, ReflShape d (qubitCurve Gx t) (T t)) :
    D (0, lvl hd 0) (lvl hd 1) = T 0 (0, lvl hd 1) (lvl hd 1) - T 0 (1, lvl hd 1) (lvl hd 1) ∧
      D (1, lvl hd 0) (lvl hd 1) =
        -(T 0 (0, lvl hd 1) (lvl hd 1) - T 0 (1, lvl hd 1) (lvl hd 1)) := by
  have hz01 : HasDerivAt (fun t => ZU d (qubitCurve Gx t) (lvl hd 0) (lvl hd 1)) (-2) 0 := by
    have e : (fun t => ZU d (qubitCurve Gx t) (lvl hd 0) (lvl hd 1)) =
        fun t : ℝ => -((Real.sin (2 * t) : ℝ) : ℂ) := funext (ZU_x_01 hd)
    rw [e]
    exact Response.hasDerivAt_neg_sin_two
  have hz11 : HasDerivAt (fun t => ZU d (qubitCurve Gx t) (lvl hd 1) (lvl hd 1)) 0 0 := by
    have e : (fun t => ZU d (qubitCurve Gx t) (lvl hd 1) (lvl hd 1)) =
        fun t : ℝ => -((Real.cos (2 * t) : ℝ) : ℂ) := funext (ZU_x_11 hd)
    rw [e]
    exact Response.hasDerivAt_neg_cos_two
  obtain ⟨h1, h2⟩ := Response.deriv_eqs (hT (0, lvl hd 0) (lvl hd 1))
    (hT (1, lvl hd 0) (lvl hd 1)) (hT (0, lvl hd 1) (lvl hd 1)) (hT (1, lvl hd 1) (lvl hd 1))
    hz01 hz11 (fun t => (Response.shape_eqs hd (hshape t)).1)
    (fun t => (Response.shape_eqs hd (hshape t)).2)
  rw [ZU_x_01 hd, ZU_x_11 hd] at h2
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero,
    Complex.ofReal_one] at h2
  constructor
  · linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

/-- Response in the imaginary direction (the derivative is `i • D`). -/
theorem response_y (hd : 2 ≤ d) (T : ℝ → Matrix (Fin 2 × Fin d) (Fin d) ℂ)
    (D : Matrix (Fin 2 × Fin d) (Fin d) ℂ) (hT : HasMatDerivAt T (Complex.I • D) 0)
    (hshape : ∀ t, ReflShape d (qubitCurve Gy t) (T t)) :
    D (0, lvl hd 0) (lvl hd 1) = T 0 (0, lvl hd 1) (lvl hd 1) - T 0 (1, lvl hd 1) (lvl hd 1) ∧
      D (1, lvl hd 0) (lvl hd 1) =
        -(T 0 (0, lvl hd 1) (lvl hd 1) - T 0 (1, lvl hd 1) (lvl hd 1)) := by
  have hz01 : HasDerivAt (fun t => ZU d (qubitCurve Gy t) (lvl hd 0) (lvl hd 1))
      (-(Complex.I * 2)) 0 := by
    have e : (fun t => ZU d (qubitCurve Gy t) (lvl hd 0) (lvl hd 1)) =
        fun t : ℝ => -(Complex.I * ((Real.sin (2 * t) : ℝ) : ℂ)) := funext (ZU_y_01 hd)
    rw [e]
    exact Response.hasDerivAt_neg_I_sin_two
  have hz11 : HasDerivAt (fun t => ZU d (qubitCurve Gy t) (lvl hd 1) (lvl hd 1)) 0 0 := by
    have e : (fun t => ZU d (qubitCurve Gy t) (lvl hd 1) (lvl hd 1)) =
        fun t : ℝ => -((Real.cos (2 * t) : ℝ) : ℂ) := funext (ZU_y_11 hd)
    rw [e]
    exact Response.hasDerivAt_neg_cos_two
  obtain ⟨h1, h2⟩ := Response.deriv_eqs (hT (0, lvl hd 0) (lvl hd 1))
    (hT (1, lvl hd 0) (lvl hd 1)) (hT (0, lvl hd 1) (lvl hd 1)) (hT (1, lvl hd 1) (lvl hd 1))
    hz01 hz11 (fun t => (Response.shape_eqs hd (hshape t)).1)
    (fun t => (Response.shape_eqs hd (hshape t)).2)
  rw [ZU_y_01 hd, ZU_y_11 hd] at h2
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero,
    Complex.ofReal_one] at h2
  constructor
  · refine mul_left_cancel₀ Complex.I_ne_zero ?_
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  · refine mul_left_cancel₀ Complex.I_ne_zero ?_
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

end
end Indefinite
