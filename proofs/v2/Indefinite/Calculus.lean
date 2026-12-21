import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Entrywise derivatives of matrix-valued curves

`HasMatDerivAt A A' t` says that every entry of `A : ℝ → Matrix m n ℂ` has, at `t`, the derivative
given by the corresponding entry of `A'`.  Products, sums, scalar multiples, conjugate transposes
and Kronecker products with a constant identity obey the usual rules.
-/

open Matrix
open scoped Kronecker

namespace Indefinite

variable {l m n p : Type*}

/-- Entrywise derivative of a matrix-valued function of one real variable. -/
def HasMatDerivAt (A : ℝ → Matrix m n ℂ) (A' : Matrix m n ℂ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t

theorem hasMatDerivAt_const (C : Matrix m n ℂ) (t : ℝ) :
    HasMatDerivAt (fun _ => C) 0 t := by
  intro i j
  show HasDerivAt (fun _ => C i j) 0 t
  exact hasDerivAt_const t (C i j)

theorem HasMatDerivAt.add {A B : ℝ → Matrix m n ℂ} {A' B' : Matrix m n ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) (hB : HasMatDerivAt B B' t) :
    HasMatDerivAt (fun s => A s + B s) (A' + B') t := by
  intro i j
  show HasDerivAt (fun s => A s i j + B s i j) (A' i j + B' i j) t
  exact (hA i j).fun_add (hB i j)

theorem HasMatDerivAt.sub {A B : ℝ → Matrix m n ℂ} {A' B' : Matrix m n ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) (hB : HasMatDerivAt B B' t) :
    HasMatDerivAt (fun s => A s - B s) (A' - B') t := by
  intro i j
  show HasDerivAt (fun s => A s i j - B s i j) (A' i j - B' i j) t
  exact (hA i j).fun_sub (hB i j)

theorem HasMatDerivAt.const_smul (c : ℂ) {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) :
    HasMatDerivAt (fun s => c • A s) (c • A') t := by
  intro i j
  show HasDerivAt (fun s => c * A s i j) (c * A' i j) t
  exact (hA i j).const_mul c

theorem HasMatDerivAt.smul {c : ℝ → ℂ} {c' : ℂ} {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ}
    {t : ℝ} (hc : HasDerivAt c c' t) (hA : HasMatDerivAt A A' t) :
    HasMatDerivAt (fun s => c s • A s) (c' • A t + c t • A') t := by
  intro i j
  show HasDerivAt (fun s => c s * A s i j) (c' * A t i j + c t * A' i j) t
  exact hc.fun_mul (hA i j)

theorem HasMatDerivAt.mul [Fintype n] {A : ℝ → Matrix l n ℂ} {B : ℝ → Matrix n m ℂ}
    {A' : Matrix l n ℂ} {B' : Matrix n m ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) (hB : HasMatDerivAt B B' t) :
    HasMatDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hA i k).fun_mul (hB k j))
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact h

theorem HasMatDerivAt.conjTranspose {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) :
    HasMatDerivAt (fun s => (A s)ᴴ) A'ᴴ t := by
  intro i j
  show HasDerivAt (fun s => star (A s j i)) (star (A' j i)) t
  exact (hA j i).star

theorem HasMatDerivAt.kronecker_one [DecidableEq p] {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ}
    {t : ℝ} (hA : HasMatDerivAt A A' t) :
    HasMatDerivAt (fun s => A s ⊗ₖ (1 : Matrix p p ℂ)) (A' ⊗ₖ (1 : Matrix p p ℂ)) t := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  show HasDerivAt (fun s => A s i j * (1 : Matrix p p ℂ) k l) (A' i j * (1 : Matrix p p ℂ) k l) t
  exact (hA i j).mul_const ((1 : Matrix p p ℂ) k l)

theorem HasMatDerivAt.mulVec [Fintype n] {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ}
    (hA : HasMatDerivAt A A' t) (v : n → ℂ) (i : m) :
    HasDerivAt (fun s => (A s *ᵥ v) i) ((A' *ᵥ v) i) t := by
  show HasDerivAt (fun s => ∑ j, A s i j * v j) (∑ j, A' i j * v j) t
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul_const (v j))

/-- If two functions agree everywhere and both are differentiable at `t`, their derivatives
agree. -/
theorem deriv_eq_of_forall_eq {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hfg : ∀ s, f s = g s)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) : f' = g' := by
  have hfg' : f = g := funext hfg
  subst hfg'
  exact hf.unique hg

end Indefinite
