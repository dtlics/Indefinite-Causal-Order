import Indefinite.V2HaarCoeff

/-!
Scores and norms of compressed weighted tests, defined without an outcome
space. For finite measurements the specialization is definitionally equal
to the original score and all three original norms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Coeff

noncomputable section

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p : ℝ)

/-- Corrected output in the specified order, at zero perturbation. -/
def corrected (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (π : Bool) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (wtCorr S π θ))ᴴ *ᵥ
    final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S π)

def DW (x : Coeff k P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ L : PIdx k, lift P (x.BL L) *ᵥ
    derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_w S p L θ) 0 (basisInput S false)

def DU (x : Coeff k P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (x.BUsum H) *ᵥ
    derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_u S p H θ) 0 (basisInput S true)

def DV (x : Coeff k P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (x.BVsum H) *ᵥ
    derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) 0 (dVB_v S H θ) (basisInput S false)

def DG (x : Coeff k P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ L : PIdx k, lift P (x.BGsum L) *ᵥ
    derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_g S p L θ) (dVB_g S L θ)
      (basisInput S false)

def DVG (x : Coeff k P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  x.DV S p θ + x.DG S p θ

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
  p / 2 ≤ x.aStar S p ∧ x.normW S p ≤ w ∧ x.normSecond S p ≤ u ∧ x.normFirst S p ≤ u

theorem good_ofWeight_iff (w u : ℝ) (W : LC.WeightData S p P) :
    Good S p w u (ofWeight W) ↔
      p / 2 ≤ W.aStar ∧ W.normW ≤ w ∧ W.normSecond ≤ u ∧ W.normFirst ≤ u := Iff.rfl

end

end Indefinite.LApp.Haar.Coeff
