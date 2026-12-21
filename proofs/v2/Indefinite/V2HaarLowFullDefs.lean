import Indefinite.LAppLemma9

/-!
# Tagged-pair test on target path zero

The requested order picks the returning unitary. Its inverse acts on the
target for both values of the returned control. The Pauli generator selects
target path zero and acts as the identity on the returned control. The
slot coefficients and the uncorrected derivative are those of the given
centered low-budget test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ}

def lowGenOut (S : TC.Sectors k D) (H : LC.PIdx k) : CMatrix (Fin 2 × Fin D) :=
  (1 : CMatrix (Fin 2)) ⊗ₖ S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)

def lowGen (S : TC.Sectors k D) (H : LC.PIdx k) :
    CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  lowGenOut S H ⊗ₖ (1 : CMatrix (LC.Ref k))

def lowCorrOut (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    CMatrix (Fin 2 × Fin D) :=
  (1 : CMatrix (Fin 2)) ⊗ₖ TC.lowPath0Rot S (TC.lowRetPair π θ)

def lowCorr (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  lowCorrOut S π θ ⊗ₖ (1 : CMatrix (LC.Ref k))

theorem lowCorrOut_unitary (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    lowCorrOut S π θ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [lowCorrOut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, TC.TCInterfacesAAux.lowPath0Rot_mul_conjTranspose,
    Matrix.one_kronecker_one]

theorem lowCorr_unitary (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    lowCorr S π θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × LC.Ref k) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff.mp (lowCorrOut_unitary S π θ)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [lowCorr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_kronecker_one]

theorem continuous_lowCorr (S : TC.Sectors k D) (π : Bool) :
    Continuous (lowCorr S π) := by
  have hret : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.lowRetPair π θ := by
    cases π
    · exact continuous_snd.snd
    · exact continuous_snd.fst
  exact TC.TCInterfacesAAux.continuous_kron_const (TC.TCInterfacesAAux.continuous_const_kron _
    ((TC.TCInterfacesAAux.continuous_lowPath0Rot S).comp hret)) _

/-- Used only to estimate the cost of restoring the second control block. -/
def wrongProj (k D : ℕ) (π : Bool) : CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((Matrix.single (LC.orderCtrl (!π)) (LC.orderCtrl (!π)) 1 : CMatrix (Fin 2)) ⊗ₖ
    (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (LC.Ref k))

variable {S : TC.Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
  (T : TC.LowTest2 S pA ηA pB ηB r P π)

def w (θ : LC.Theta1 k (TC.Dat k)) : LowOmegaOut P k (TC.Dat k) → ℂ :=
  (LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (lowCorr S π θ))ᴴ *ᵥ T.v θ

def Mtest (θ : LC.Theta1 k (TC.Dat k)) : CMatrix (LowOmegaOut P k (TC.Dat k)) :=
  ∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (lowGen S H.1) *
      LC.lift P (T.Bcoeff H θ)

def mean : ℝ :=
  ∫ θ, (star (w T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ)).re ∂LC.mu1 k (TC.Dat k)

def normM : ℝ :=
  LC.L2 (LC.mu1 k (TC.Dat k)) (fun θ => Mtest T θ *ᵥ w T θ)

def Mwrong (θ : LC.Theta1 k (TC.Dat k)) : CMatrix (LowOmegaOut P k (TC.Dat k)) :=
  ∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (TC.lowGen S (!π) H.1) *
      LC.lift P (T.Bcoeff H θ)

def wrongVec (θ : LC.Theta1 k (TC.Dat k)) : LowOmegaOut P k (TC.Dat k) → ℂ :=
  LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (wrongProj k D π) *ᵥ w T θ

abbrev wrongVector := wrongVec T

def wrongPt (θ : LC.Theta1 k (TC.Dat k)) : ℝ :=
  (star (w T θ) ⬝ᵥ (Mwrong T θ *ᵥ w T θ)).re

def wrongMean : ℝ := ∫ θ, wrongPt T θ ∂LC.mu1 k (TC.Dat k)

theorem continuous_w : Continuous (w T) :=
  (LC.continuous_outRefOp P (continuous_lowCorr S π)).matrix_conjTranspose.matrix_mulVec
    T.continuous_v

theorem continuous_Mtest : Continuous (Mtest T) :=
  continuous_finsetSum _ fun H _ =>
    continuous_const.matrix_mul
      (LC.continuous_lift P (continuous_finsetSum _ fun t _ => T.continuous_coeff H t))

theorem continuous_Mwrong : Continuous (Mwrong T) :=
  continuous_finsetSum _ fun H _ =>
    continuous_const.matrix_mul
      (LC.continuous_lift P (continuous_finsetSum _ fun t _ => T.continuous_coeff H t))

theorem continuous_wrongVector : Continuous (wrongVector T) :=
  continuous_const.matrix_mulVec (continuous_w T)

end
end Indefinite.LApp.LowFull
