import Indefinite.V2HaarSupplyAction
import Indefinite.V2HaarOutputs

/-!
# The sampled U derivative and the output coefficient
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

theorem derivUMap_pauli_eq_coeffSecond (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) :
    derivUMap P des a θ_val (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ) =
      coeffSecond P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a θ_val H := by
  rw [map_smul]
  rfl


end

end Indefinite.LApp.Sampled
