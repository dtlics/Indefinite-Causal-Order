import Indefinite.V2HaarCompressCook

/-!
The input correlation uses the same masks and vectors as the seven tests.
Its compressed matrix is indexed by the slot at which the insertion occurs.
-/

set_option autoImplicit false
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar
open LC

noncomputable section

variable {k L D : ℕ}

abbrev TCoeff (k L : ℕ) := Fin L → CMatrix (RefEnv2 L k)

/-- The test for an unsampled ordinary input register at slot s. -/
def rawT (z : Weights k L) (s : Fin L) : CMatrix (RefEnv2 L k) :=
  (2 : ℂ) • (envToRefEnv (z.2.2.2 s) * Weights.jRef z s)

def cookT (b : Fin L → Bool) (y : Inputs k L) : TCoeff k L :=
  fun s => (rawRef b y.1)ᴴ * rawT (weights b y) s * rawRef b y.1

def kernelT (k : ℕ) (pat : Fin L → Bool) (a : ℝ) (x : Draws k L) : TCoeff k L :=
  ∑ b : Fin L → Bool, cookT b (inputs pat a b x)

section Correlation

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (p : ℝ)

def tInput (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false)

def tChi (s : Fin P.L) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
    (insAt P s (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
      liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)))
    (basisInput S false)

/-- The manuscript's T at fixed hidden rotations. -/
def tValue (t : TCoeff k P.L) (θ : Theta2 k) : ℂ :=
  ∑ s ∈ slotsA P,
    star (tInput P S p θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (t s)) *ᵥ tChi P S p s θ)

def ET (t : TCoeff k P.L) : ℂ :=
  ∫ θ, tValue P S p t θ ∂(haar2 k)

end Correlation

variable {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : TC.Sectors k D} {p : ℝ}

def tOfWeight (W : WeightData S p P) : TCoeff k P.L :=
  fun s => W.compressRefEnv fun r =>
    (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r)

theorem ET_tOfWeight (W : WeightData S p P) :
    ET P S p (tOfWeight W) = W.ET := rfl

end

end Indefinite.LApp.Haar
