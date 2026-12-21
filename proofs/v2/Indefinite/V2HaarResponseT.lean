import Indefinite.V2HaarResponseData
import Indefinite.V2HaarCompressTDefs
import Mathlib.Analysis.Matrix.Normed

/-!
Both the phase circuit and the literal common-sample insertion are linear
functionals of the joint compressed data. Their equality on finite designs
therefore passes to the continuous measurement.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

open Indefinite.LC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (p : ℝ)

theorem continuous_tInput : Continuous (tInput P S p) :=
  TC.TCInterfacesAux.continuous_final_of_continuous P (continuous_boxA2 S p 0 0 0)
    (continuous_boxB2 S) (basisInput S false)

theorem continuous_tChi (s : Fin P.L) : Continuous (tChi P S p s) :=
  continuous_runWith_insAt P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
    ((continuous_slotOp (R := Ref k) P (continuous_boxA2 S p 0 0 0)
      (continuous_boxB2 S) s).matrix_mul continuous_const) s (basisInput S false)

theorem continuous_tValue (t : TCoeff k P.L) : Continuous (tValue P S p t) :=
  continuous_finsetSum _ fun s _ => (continuous_tInput P S p).star.dotProduct
    (continuous_const.matrix_mulVec (continuous_tChi P S p s))

theorem tValue_mix (x y : TCoeff k P.L) (a b : ℝ) (θ : Theta2 k) :
    tValue P S p (a • x + b • y) θ = a • tValue P S p x θ + b • tValue P S p y θ := by
  simp only [tValue, Pi.add_apply, Pi.smul_apply, lift_add, Coeff.lift_smul_real,
    Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem mix_ET_re : MixLinear (fun t : TCoeff k P.L => (ET P S p t).re) := by
  intro x y a b
  dsimp only
  unfold ET
  rw [integral_mix (haar2 k) _ (continuous_tValue P S p) (tValue_mix P S p) x y a b,
    Complex.add_re, Complex.smul_re, Complex.smul_re]

private theorem mix_eq_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f g : E → ℝ) (hf : MixLinear f) (hg : MixLinear g) :
    Convex ℝ {x | f x = g x} ∧ IsClosed {x | f x = g x} := by
  refine ⟨?_, isClosed_eq (continuousOn_univ.mp (hf.concave.continuousOn isOpen_univ))
    (continuousOn_univ.mp (hg.concave.continuousOn isOpen_univ))⟩
  intro x hx y hy a b _ _ _
  change f x = g x at hx
  change f y = g y at hy
  change f (a • x + b • y) = g (a • x + b • y)
  rw [hf x y a b, hg x y a b, hx, hy]

/-- No assumption on the marking probability is needed for preservation of the equality.
Positivity and the strict upper bound enter only in its finite-design proof. -/
theorem transition_set :
    Convex ℝ {x : Coeff k P × TCoeff k P.L | Coeff.transition S p x.1 = (ET P S p x.2).re} ∧
    IsClosed {x : Coeff k P × TCoeff k P.L | Coeff.transition S p x.1 = (ET P S p x.2).re} := by
  have hf : MixLinear (fun x : Coeff k P × TCoeff k P.L => Coeff.transition S p x.1) :=
    fun x y a b => Coeff.mix_transition S p x.1 y.1 a b
  have hg : MixLinear (fun x : Coeff k P × TCoeff k P.L => (ET P S p x.2).re) :=
    fun x y a b => mix_ET_re P S p x.2 y.2 a b
  exact mix_eq_set (E := Coeff k P × TCoeff k P.L)
    (fun x => Coeff.transition S p x.1) (fun x => (ET P S p x.2).re) hf hg

end

end Indefinite.LApp.Haar
