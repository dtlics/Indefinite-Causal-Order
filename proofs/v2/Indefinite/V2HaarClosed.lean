import Indefinite.V2HaarClosedBounds
import Indefinite.V2HaarResponse

/-!
Joint closed convex tests, including the phase and order responses.
-/

set_option autoImplicit false

namespace Indefinite.LApp.Haar.Coeff

noncomputable section

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p ε w u : ℝ)

/-- The score, the three norms and all four responses can be passed to the limit
on exactly the same collection of coefficients. -/
theorem good_response_set :
    Convex ℝ {x : Coeff k P | Good S p w u x ∧ Response S p ε w u x} ∧
    IsClosed {x : Coeff k P | Good S p w u x ∧ Response S p ε w u x} :=
  ⟨(convex_good (P := P) S p w u).inter (convex_response S p ε w u),
    (isClosed_good (P := P) S p w u).inter (isClosed_response S p ε w u)⟩

end

end Indefinite.LApp.Haar.Coeff
