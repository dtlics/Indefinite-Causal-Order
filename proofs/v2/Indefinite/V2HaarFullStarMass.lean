import Indefinite.V2HaarFullSignedMass

/-!
# Wrong returned control in the W score

With the order-zero input the ideal control remains zero on every branch.
The data correction preserves the full control-one mass, so the unperturbed
family's error bound applies to this mass separately for each hidden gate.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
open Matrix QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section

open private signedControl_mass_eq from Indefinite.V2HaarFullSignedMass
open private LowFull.wrong_hermitian LowFull.wrong_idem from Indefinite.V2HaarLowFullMass

/-- The corrected order-zero output returns one with probability at most ε. -/
theorem star_wrong_mass_of_errOn {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    [NeZero D] {p ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hP : (LC.fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).ErrOn P ε)
    (θ : LC.Theta2 k) :
    ∑ ω, ‖(signedControl P k 1 *ᵥ corrected S p P false θ) ω‖ ^ 2 ≤ ε := by
  rw [corrected, signedControl_mass_eq]
  have hA := LC.boxA2_iso S hp (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num) 0 0 θ
  have hB := LC.boxB2_iso S θ
  exact LC.projector_test_norm_of_error (LC.refEmb S) hA hB
    (hP θ) (LC.basisInput_norm S false) (LowFull.wrongProj k D false)
    (LowFull.wrong_hermitian k D false) (LowFull.wrong_idem k D false)
    (LowFull.ideal_wrong_zero S false hA hB)

end
end Indefinite.LApp.Haar.Full
