import Indefinite.V2HaarFullDefs

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open Matrix MeasureTheory QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section
open LC

variable {D : ℕ}

/-- Returned-control projector, acting as the identity on every other register. -/
def signedControl (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (c : Fin 2) : CMatrix (OmegaOut2 P k) :=
  outRefOp P (Lab2 k) (Lab2 k) ((Matrix.single c c (1 : ℂ) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
    (1 : CMatrix (Ref k)))

end
end Indefinite.LApp.Haar.Full
