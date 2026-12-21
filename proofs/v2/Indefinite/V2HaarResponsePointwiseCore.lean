import Indefinite.V2HaarResponseT

/-!
The exact circuit identities at a fixed tuple of hidden gates are linear
constraints on the joint measurement data. This includes the complete complex
phase, the cancellation of the intermediate overlap between V and G, and
the zero circuit term in the second order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

open Indefinite.LC

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuous_combination (f : E → ℂ)
    (h : ∀ x y : E, ∀ a b : ℝ, f (a • x + b • y) = a • f x + b • f y) : Continuous f := by
  let m : E →ₗ[ℝ] ℂ :=
    { toFun := f
      map_add' := fun x y => by simpa only [one_smul] using h x y 1 1
      map_smul' := fun a x => by
        change f (a • x) = a • f x
        simpa only [zero_smul, add_zero] using h x x a 0 }
  exact m.continuous_of_finiteDimensional

private theorem complex_identity (f g : E → ℂ)
    (hf : ∀ x y : E, ∀ a b : ℝ, f (a • x + b • y) = a • f x + b • f y)
    (hg : ∀ x y : E, ∀ a b : ℝ, g (a • x + b • y) = a • g x + b • g y) :
    Convex ℝ {x | f x = g x} ∧ IsClosed {x | f x = g x} := by
  refine ⟨?_, isClosed_eq (continuous_combination f hf) (continuous_combination g hg)⟩
  intro x hx y hy a b _ _ _
  change f x = g x at hx
  change f y = g y at hy
  change f (a • x + b • y) = g (a • x + b • y)
  rw [hf, hg, hx, hy]

end Linear

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (p : ℝ)

/-- The circuit term for order π evaluated at the supplied weighted derivative. -/
def circuit (π : Bool) (θ : Theta2 k) (d : OmegaOut2 P k → ℂ) : ℂ :=
  star (final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S π)) ⬝ᵥ
    (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ d)

private theorem circuit_mix (π : Bool) (θ : Theta2 k) (x y : OmegaOut2 P k → ℂ) (a b : ℝ) :
    circuit P S p π θ (a • x + b • y) = a • circuit P S p π θ x + b • circuit P S p π θ y := by
  simp only [circuit, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul]

/-- The same direct ordinary-call insertion occurs in the two nonzero circuit terms. -/
def Circuits (θ : Theta2 k) (x : Coeff k P) (t : TCoeff k P.L) : Prop :=
  circuit P S p false θ (x.DW S p θ) =
      Complex.I * ((p / (1 - p) : ℝ) : ℂ) * tValue P S p t θ ∧
  circuit P S p false θ (x.DVG S p θ) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * tValue P S p t θ ∧
  circuit P S p true θ (x.DU S p θ) = 0

theorem circuits_ofWeight (W : WeightData S p P) (hp0 : 0 ≤ p) (hp1 : p < 1) (θ : Theta2 k) :
    Circuits P S p θ (Coeff.ofWeight W) (tOfWeight W) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  refine ⟨phase_same_slot hp0 hp1 W θ, LC.table hp W θ, ?_⟩
  have hu := (LC.U_backward_data W hp).circuit_term_zero θ
  rw [LC.U_Dv_eq W hp θ] at hu
  exact hu

private theorem circuit_identity_set (π : Bool) (θ : Theta2 k)
    (d : Coeff k P → OmegaOut2 P k → ℂ)
    (hd : ∀ x y : Coeff k P, ∀ a b : ℝ, d (a • x + b • y) = a • d x + b • d y)
    (c : ℂ) :
    Convex ℝ {z : Coeff k P × TCoeff k P.L |
      circuit P S p π θ (d z.1) = c * tValue P S p z.2 θ} ∧
    IsClosed {z : Coeff k P × TCoeff k P.L |
      circuit P S p π θ (d z.1) = c * tValue P S p z.2 θ} := by
  refine complex_identity (E := Coeff k P × TCoeff k P.L)
    (fun z => circuit P S p π θ (d z.1)) (fun z => c * tValue P S p z.2 θ) ?_ ?_
  · intro x y a b
    simp only [Prod.fst_add, Prod.smul_fst, hd, circuit_mix]
  · intro x y a b
    simp only [Prod.snd_add, Prod.smul_snd, tValue_mix, mul_add, mul_smul_comm]

/-- All three circuit equalities are preserved jointly under closed convex combinations. -/
theorem circuits_set (θ : Theta2 k) :
    Convex ℝ {z : Coeff k P × TCoeff k P.L | Circuits P S p θ z.1 z.2} ∧
    IsClosed {z : Coeff k P × TCoeff k P.L | Circuits P S p θ z.1 z.2} := by
  have hw := circuit_identity_set P S p false θ (fun x => x.DW S p θ)
    (fun x y a b => Coeff.DW_mix S p x y a b θ) (Complex.I * ((p / (1 - p) : ℝ) : ℂ))
  have hv := circuit_identity_set P S p false θ (fun x => x.DVG S p θ)
    (fun x y a b => Coeff.DVG_mix S p x y a b θ) (Complex.I * (1 - (4 ^ k : ℂ)⁻¹))
  have hu := circuit_identity_set P S p true θ (fun x => x.DU S p θ)
    (fun x y a b => Coeff.DU_mix S p x y a b θ) 0
  simp only [zero_mul] at hu
  exact ⟨hw.1.inter (hv.1.inter hu.1), hw.2.inter (hv.2.inter hu.2)⟩

/-- Integrating the circuit identities keeps the entire complex correlation. -/
theorem circuit_integrals (x : Coeff k P) (t : TCoeff k P.L)
    (h : ∀ θ, Circuits P S p θ x t) :
    (∫ θ, circuit P S p false θ (x.DW S p θ) ∂(haar2 k)) =
      Complex.I * ((p / (1 - p) : ℝ) : ℂ) * ET P S p t ∧
    (∫ θ, circuit P S p false θ (x.DVG S p θ) ∂(haar2 k)) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * ET P S p t ∧
    (∫ θ, circuit P S p true θ (x.DU S p θ) ∂(haar2 k)) = 0 := by
  constructor
  · simp_rw [fun θ => (h θ).1]
    exact integral_const_mul _ _
  constructor
  · simp_rw [fun θ => (h θ).2.1]
    exact integral_const_mul _ _
  · simp_rw [fun θ => (h θ).2.2]
    exact integral_zero _ _

end

end Indefinite.LApp.Haar
