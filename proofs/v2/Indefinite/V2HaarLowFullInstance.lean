import Indefinite.V2HaarLowFullParity

/-!
# Centered-test instance with the path-only generator

The return-slot derivatives, flow and slot coefficients come from the
original low-budget test. The path-only correction and generator satisfy
the same derivative and ideal-parity obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ} {S : TC.Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
  (T : TC.LowTest2 S pA ηA pB ηB r P π)

def signedMean : ℝ :=
  ∫ θ, (star (w T θ) ⬝ᵥ
    ((LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S) * Mtest T θ) *ᵥ
      w T θ)).re ∂LC.mu1 k (TC.Dat k)

variable (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
  (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
  (hr : r ∈ Set.Icc (0 : ℝ) 1)

def toBackwardData :
    LC.BackwardData S P π (LC.fam1 (TC.Dat k) S pA ηA pB ηB r hpA hηA hpB hηB hr)
      {H : LC.PIdx k // H ≠ 0} :=
  { T.toBackwardData hpA hηA hpB hηB hr with
    corr := lowCorr S π
    corr_unitary := lowCorr_unitary S π
    continuous_corr := continuous_lowCorr S π
    corr_outOnly := fun θ => ⟨lowCorrOut S π θ, rfl⟩
    gen := fun H => lowGen S H.1
    gen_isHermitian := fun H => lowGen_isHermitian S H.1
    gen_comm_Zh := fun H => lowGen_comm_Zh S H.1
    gen_outOnly := fun H => ⟨lowGenOut S H.1, rfl⟩
    hasDerivAt_corr := fun H θ i j => hasDerivAt_lowCorr_uFlowOf S π H.1 θ i j
    ideal_parity := fun θ => lowCorr_ideal_parity S hpA hηA hpB hηB hr π θ }

def toCenteredTestInstance : TC.CenteredTestInstance S P where
  π := π
  fam := LC.fam1 (TC.Dat k) S pA ηA pB ηB r hpA hηA hpB hηB hr
  𝒜 := {H : LC.PIdx k // H ≠ 0}
  back := toBackwardData T hpA hηA hpB hηB hr

@[simp] theorem toBackwardData_w (θ : LC.Theta1 k (TC.Dat k)) :
    (toBackwardData T hpA hηA hpB hηB hr).w θ = w T θ := rfl

@[simp] theorem toBackwardData_Mtest (θ : LC.Theta1 k (TC.Dat k)) :
    (toBackwardData T hpA hηA hpB hηB hr).Mtest θ = Mtest T θ := rfl

@[simp] theorem toBackwardData_Dv (θ : LC.Theta1 k (TC.Dat k)) :
    (toBackwardData T hpA hηA hpB hηB hr).Dv θ = T.Dv θ := rfl

@[simp] theorem toCenteredTestInstance_mean :
    (toCenteredTestInstance T hpA hηA hpB hηB hr).mean = signedMean T := rfl

@[simp] theorem toCenteredTestInstance_normM :
    (toCenteredTestInstance T hpA hηA hpB hηB hr).normM = normM T := rfl

@[simp] theorem toCenteredTestInstance_normD :
    (toCenteredTestInstance T hpA hηA hpB hηB hr).normD = T.normD := rfl

end
end Indefinite.LApp.LowFull
