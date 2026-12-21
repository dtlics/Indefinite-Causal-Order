import Indefinite.V2HaarFullDefs
import Indefinite.LCAlignmentA

/-!
# The path-only U generator and second-order score

Both returned-control values receive the same path-zero Pauli action.
The score uses the correction on both control values.
-/

set_option autoImplicit false

open Matrix MeasureTheory QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section
open LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

def gen (S : TC.Sectors k D) (L : PIdx k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ alignRot S .zero (fun _ => pauli L)) ⊗ₖ (1 : CMatrix (Ref k))

def aSecond (S : TC.Sectors k D) (p : ℝ) (x : Coeff k P) : ℝ :=
  ∫ θ, (star (corrected S p P true θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.Msecond) *ᵥ
      corrected S p P true θ)).re ∂(haar2 k)

end
end Indefinite.LApp.Haar.Full
