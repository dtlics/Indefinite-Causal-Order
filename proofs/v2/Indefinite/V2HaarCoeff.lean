import Indefinite.LCWeights

/-!
The seven compressed coefficients of the weighted tests.
The outcome space disappears after compression. This finite-dimensional space
therefore works for both atomic designs and continuous measurements.
-/

set_option autoImplicit false

open QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {D : ℕ}

/-- Output tests followed by the four Pauli-indexed derivative coefficients. -/
abbrev Coeff (k : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :=
  CMatrix (LC.OmegaOut2 P k) × CMatrix (LC.OmegaOut2 P k) × CMatrix (LC.OmegaOut2 P k) ×
  (LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)) × (LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)) ×
  (LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)) × (LC.PIdx k → CMatrix (LC.RefEnv2 P.L k))

namespace Coeff

variable {k : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

abbrev MW (x : Coeff k P) := x.1
abbrev Mfirst (x : Coeff k P) := x.2.1
abbrev Msecond (x : Coeff k P) := x.2.2.1
abbrev BL (x : Coeff k P) := x.2.2.2.1
abbrev BUsum (x : Coeff k P) := x.2.2.2.2.1
abbrev BVsum (x : Coeff k P) := x.2.2.2.2.2.1
abbrev BGsum (x : Coeff k P) := x.2.2.2.2.2.2

/-- Extract the actual compressed tests of a finite measurement. -/
def ofWeight {S : TC.Sectors k D} {p : ℝ} (W : LC.WeightData S p P) : Coeff k P :=
  (W.MW, W.Mfirst, W.Msecond, W.BL, W.BUsum, W.BVsum, W.BGsum)

end Coeff

end

end Indefinite.LApp.Haar
