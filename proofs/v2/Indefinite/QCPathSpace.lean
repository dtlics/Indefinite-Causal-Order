import Indefinite.PathKraus

/-!
# Proposition 8: the Hilbert space of path-indexed vectors

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

A purified circuit is a family of vectors indexed by root-to-leaf paths (`Tree.Path`): the vector
`π ↦ T_π ψ` of `Tree.pathOp`.  We work with families `f : P → X → ℂ` for a finite index type `P`
and a finite fibre `X`, with

* `pinner f g = ∑_π ⟨f π, g π⟩` (conjugate-linear in `f`), `psq f = ∑_π ‖f π‖²`,
  `pnorm f = √(psq f)`, and `vsq v = ‖v‖²` for a single vector;
* `fib A f = (π ↦ A (f π))`, a matrix acting on every fibre (`X_C`, `⟨0|`, ... in the paper).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

section
variable {P X Y Z : Type*} [Fintype P] [Fintype X] [Fintype Y] [Fintype Z]

/-- Squared Euclidean norm of a vector. -/
def vsq (v : X → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

/-- Inner product of path-indexed families of vectors (conjugate-linear in the first slot). -/
def pinner (f g : P → X → ℂ) : ℂ := ∑ π, star (f π) ⬝ᵥ g π

/-- Squared norm of a path-indexed family. -/
def psq (f : P → X → ℂ) : ℝ := ∑ π, vsq (f π)

/-- Norm of a path-indexed family. -/
def pnorm (f : P → X → ℂ) : ℝ := Real.sqrt (psq f)

/-- A matrix acting on every fibre. -/
def fib (A : Matrix X Y ℂ) (f : P → Y → ℂ) : P → X → ℂ := fun π => A *ᵥ f π

theorem vsq_nonneg (v : X → ℂ) : 0 ≤ vsq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem psq_nonneg (f : P → X → ℂ) : 0 ≤ psq f :=
  Finset.sum_nonneg (fun _ _ => vsq_nonneg _)

theorem pnorm_nonneg (f : P → X → ℂ) : 0 ≤ pnorm f := Real.sqrt_nonneg _

theorem pnorm_sq (f : P → X → ℂ) : pnorm f ^ 2 = psq f := Real.sq_sqrt (psq_nonneg f)

/-- The inner product of a family with itself is its squared norm. -/
theorem pinner_self (f : P → X → ℂ) : pinner f f = (psq f : ℂ) := by
  simp only [pinner, psq, vsq, dotProduct, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun x _ => ?_))
  exact Complex.conj_mul' (f π x)

/-- Conjugate symmetry. -/
theorem pinner_conj (f g : P → X → ℂ) : star (pinner f g) = pinner g f := by
  simp only [pinner, star_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  exact (Matrix.star_dotProduct (g π) (f π)).symm

/-- Cauchy–Schwarz. -/
theorem norm_pinner_le (f g : P → X → ℂ) : ‖pinner f g‖ ≤ pnorm f * pnorm g := by
  have hsq : ∀ v : X → ℂ, Real.sqrt (vsq v) ^ 2 = vsq v := fun v => Real.sq_sqrt (vsq_nonneg v)
  have hstar : ∀ z : ℂ, ‖star z‖ = ‖z‖ := fun z => Complex.norm_conj z
  have h1 : ∀ π, ‖star (f π) ⬝ᵥ g π‖ ≤ Real.sqrt (vsq (f π)) * Real.sqrt (vsq (g π)) := by
    intro π
    calc ‖star (f π) ⬝ᵥ g π‖ = ‖∑ x, star (f π x) * g π x‖ := by
          simp only [dotProduct, Pi.star_apply]
      _ ≤ ∑ x, ‖star (f π x) * g π x‖ := norm_sum_le _ _
      _ = ∑ x, ‖f π x‖ * ‖g π x‖ := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [norm_mul, hstar]
      _ ≤ Real.sqrt (∑ x, ‖f π x‖ ^ 2) * Real.sqrt (∑ x, ‖g π x‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖f π x‖) (fun x => ‖g π x‖)
      _ = Real.sqrt (vsq (f π)) * Real.sqrt (vsq (g π)) := rfl
  calc ‖pinner f g‖ = ‖∑ π, star (f π) ⬝ᵥ g π‖ := rfl
    _ ≤ ∑ π, ‖star (f π) ⬝ᵥ g π‖ := norm_sum_le _ _
    _ ≤ ∑ π, Real.sqrt (vsq (f π)) * Real.sqrt (vsq (g π)) :=
        Finset.sum_le_sum (fun π _ => h1 π)
    _ ≤ Real.sqrt (∑ π, Real.sqrt (vsq (f π)) ^ 2) *
          Real.sqrt (∑ π, Real.sqrt (vsq (g π)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun π => Real.sqrt (vsq (f π)))
          (fun π => Real.sqrt (vsq (g π)))
    _ = pnorm f * pnorm g := by simp only [hsq, pnorm, psq]

/-- Additivity of `pinner` in the first slot (a private copy of `pinner_add_left`, which is stated
further below). -/
private theorem pinner_add_left_aux (f g h : P → X → ℂ) :
    pinner (f + g) h = pinner f h + pinner g h := by
  simp only [pinner, Pi.add_apply, star_add, add_dotProduct, Finset.sum_add_distrib]

/-- Additivity of `pinner` in the second slot (a private copy of `pinner_add_right`). -/
private theorem pinner_add_right_aux (f g h : P → X → ℂ) :
    pinner f (g + h) = pinner f g + pinner f h := by
  simp only [pinner, Pi.add_apply, dotProduct_add, Finset.sum_add_distrib]

/-- Triangle inequality. -/
theorem pnorm_add_le (f g : P → X → ℂ) : pnorm (f + g) ≤ pnorm f + pnorm g := by
  have hre : ∀ h : P → X → ℂ, psq h = (pinner h h).re := by
    intro h
    rw [pinner_self, Complex.ofReal_re]
  have hconj : (pinner g f).re = (pinner f g).re := by
    rw [← pinner_conj f g]
    exact Complex.conj_re (pinner f g)
  have hexp : psq (f + g) = psq f + psq g + 2 * (pinner f g).re := by
    rw [hre (f + g), hre f, hre g, pinner_add_left_aux, pinner_add_right_aux,
      pinner_add_right_aux]
    simp only [Complex.add_re]
    rw [hconj]
    ring
  have hcs : (pinner f g).re ≤ pnorm f * pnorm g :=
    (Complex.re_le_norm _).trans (norm_pinner_le f g)
  have hsq : psq (f + g) ≤ (pnorm f + pnorm g) ^ 2 := by
    rw [hexp, add_sq, pnorm_sq, pnorm_sq]
    linarith
  calc pnorm (f + g) = Real.sqrt (psq (f + g)) := rfl
    _ ≤ Real.sqrt ((pnorm f + pnorm g) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = pnorm f + pnorm g := Real.sqrt_sq (add_nonneg (pnorm_nonneg f) (pnorm_nonneg g))

theorem pnorm_sub_comm (f g : P → X → ℂ) : pnorm (f - g) = pnorm (g - f) := by
  rw [← neg_sub f g]
  simp only [pnorm, psq, vsq, Pi.neg_apply, norm_neg]

/-- A fibre matrix moves to the other slot as its adjoint. -/
theorem pinner_fib (A : Matrix X Y ℂ) (f : P → Y → ℂ) (g : P → X → ℂ) :
    pinner (fib A f) g = pinner f (fib Aᴴ g) := by
  simp only [pinner, fib]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- A fibrewise contraction does not increase the norm. -/
theorem psq_fib_le (A : Matrix X Y ℂ) (hA : ∀ v : Y → ℂ, vsq (A *ᵥ v) ≤ vsq v)
    (f : P → Y → ℂ) : psq (fib A f) ≤ psq f :=
  Finset.sum_le_sum (fun π _ => hA (f π))

/-! ### Linearity (sesquilinearity of `pinner`, linearity of `fib`) -/

theorem pinner_add_left (f g h : P → X → ℂ) : pinner (f + g) h = pinner f h + pinner g h := by
  simp only [pinner, Pi.add_apply, star_add, add_dotProduct, Finset.sum_add_distrib]

theorem pinner_add_right (f g h : P → X → ℂ) : pinner f (g + h) = pinner f g + pinner f h := by
  simp only [pinner, Pi.add_apply, dotProduct_add, Finset.sum_add_distrib]

theorem pinner_sub_left (f g h : P → X → ℂ) : pinner (f - g) h = pinner f h - pinner g h := by
  simp only [pinner, Pi.sub_apply, star_sub, sub_dotProduct, Finset.sum_sub_distrib]

theorem pinner_sub_right (f g h : P → X → ℂ) : pinner f (g - h) = pinner f g - pinner f h := by
  simp only [pinner, Pi.sub_apply, dotProduct_sub, Finset.sum_sub_distrib]

omit [Fintype P] [Fintype X] in
theorem fib_add (A : Matrix X Y ℂ) (f g : P → Y → ℂ) : fib A (f + g) = fib A f + fib A g := by
  funext π
  simp only [fib, Pi.add_apply, Matrix.mulVec_add]

omit [Fintype P] [Fintype X] in
theorem fib_sub (A : Matrix X Y ℂ) (f g : P → Y → ℂ) : fib A (f - g) = fib A f - fib A g := by
  funext π
  simp only [fib, Pi.sub_apply, Matrix.mulVec_sub]

omit [Fintype P] [Fintype X] in
theorem fib_fib (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) (f : P → Z → ℂ) :
    fib A (fib B f) = fib (A * B) f := by
  funext π
  simp only [fib, Matrix.mulVec_mulVec]

end

end
end Indefinite
