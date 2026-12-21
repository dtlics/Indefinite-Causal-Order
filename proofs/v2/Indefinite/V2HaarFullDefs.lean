import Indefinite.V2HaarHaarTests
import Indefinite.V2HaarClosedTests

/-!
Path-only tests of the manuscript. In a fixed input order the returned control
can be XORed by the fixed order bit. All three tests and both corrections act
on both returned-control values, so they can be evaluated before that XOR.
The sample instrument and all four derivative coefficients are unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Kronecker Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section

open LC

variable {k D : ℕ}

/-- Path-zero projector with the full identity on the returned control. -/
def ctrlPathProj (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (Ref k))

/-- Marked-path projector with the full identity on the returned control. -/
def ctrlBotProj (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (Ref k))

/-- The order determines the rotation on data, independently of the returned control. -/
def corr (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ wtCorrTarget S π θ) ⊗ₖ (1 : CMatrix (Ref k))

section Tests

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Compression of one record in the output and reference environments. -/
def sandwich (R : CMatrix (RefEnv2 P.L k)) (O : CMatrix (OmegaOut2 P k)) (T : Coeff k P) :
    Coeff k P :=
  (outRefOp P (Lab2 k) (Lab2 k) (ctrlBotProj S) * (Oᴴ * T.1 * O),
   outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) * (Oᴴ * T.2.1 * O),
   outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) * (Oᴴ * T.2.2.1 * O),
   (fun H => Rᴴ * T.2.2.2.1 H * R),
   (fun H => Rᴴ * T.2.2.2.2.1 H * R),
   (fun H => Rᴴ * T.2.2.2.2.2.1 H * R),
   (fun H => Rᴴ * T.2.2.2.2.2.2 H * R))

def cook (b : Fin P.L → Bool) (y : Inputs k P.L) : Coeff k P :=
  sandwich P S (rawRef b y.1) (rawOut P b y.1) (rawTests P S (weights b y))

/-- Common kernel for all four inequalities, including the sum over coins. -/
def kernel (a : ℝ) (x : Draws k P.L) : Coeff k P :=
  ∑ b : Fin P.L → Bool, cook P S b (inputs P.pattern a b x)

/-- Seven coefficients of the continuous measurement, in the order
`MW, Mfirst, Msecond, BL, BUsum, BVsum, BGsum`. -/
def tests (a : ℝ) (i₀ : TC.Dat k) : Coeff k P :=
  ∫ x, kernel P S a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)

/-- A choice of reference column has no effect on the measurement. -/
theorem tests_eq (a : ℝ) (i₀ i₁ : TC.Dat k) :
    tests P S a i₀ = tests P S a i₁ := by
  unfold tests
  rw [unitLaw_eq i₀ i₁]

end Tests

variable {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- The same path-only tests for a finite measurement. -/
def ofWeight {S : TC.Sectors k D} {p : ℝ} (W : LC.WeightData S p P) : Coeff k P :=
  (outRefOp P (Lab2 k) (Lab2 k) (ctrlBotProj S) *
    W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        lift P (envToRefEnv (wtMarkSignEnv s) * W.Jref s r) *
          (wtOutRegs P S).op2 .out (.slotOut s) (bellProj (TC.Dat k)),
   outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) *
    W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            W.Jref s r) * W.Jout t r * lift P (envToRefEnv (W.Est s t r))),
   outRefOp P (Lab2 k) (Lab2 k) (ctrlPathProj S) *
    W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
            W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r))),
   W.BL, W.BUsum, W.BVsum, W.BGsum)

variable (S : TC.Sectors k D) (p : ℝ)

/-- Corrected output in the specified order, at zero perturbation. -/
def corrected (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (π : Bool) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ *ᵥ
    final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S π)

/-- Real score of the weighted mark observable against the hidden gates. -/
def aStar (x : Coeff k P) : ℝ :=
  ∫ θ, (star (corrected S p P false θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.MW) *ᵥ corrected S p P false θ)).re ∂(haar2 k)

def normW (x : Coeff k P) : ℝ :=
  L2 (haar2 k) (fun θ => x.MW *ᵥ corrected S p P false θ) + L2 (haar2 k) (x.DW S p)

def normSecond (x : Coeff k P) : ℝ :=
  L2 (haar2 k) (fun θ => x.Msecond *ᵥ corrected S p P true θ) + L2 (haar2 k) (x.DU S p)

def normFirst (x : Coeff k P) : ℝ :=
  L2 (haar2 k) (fun θ => x.Mfirst *ᵥ corrected S p P false θ) + L2 (haar2 k) (x.DVG S p)

/-- Simultaneous lower score and upper norm bounds for one common measurement. -/
def Good (w u : ℝ) (x : Coeff k P) : Prop :=
  p / 2 ≤ aStar S p x ∧ normW S p x ≤ w ∧ normSecond S p x ≤ u ∧ normFirst S p x ≤ u

end
end Indefinite.LApp.Haar.Full
