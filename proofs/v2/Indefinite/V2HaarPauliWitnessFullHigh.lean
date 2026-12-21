import Indefinite.V2HaarPauliWitnessFullTransfer
import Indefinite.V2HaarFullSigned

/-!
# The backward bound with the path-only Pauli test

The comparison of the high-regime scores costs at most the square root
of the error times the unconditional observable norm. Together with the
low-regime construction, this gives one test with a positive signed mean
and both norm estimates on the entire purified circuit output.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


/-- The two high-regime signed means compare on the common Haar law. -/
theorem high_pauli_signed_loss : HighPauliSignedLoss := by
  intro k D _ P S HP hk hc i₀ ε _ I J hP
  exact LApp.Haar.Full.signed_loss P S HP hk LApp.lemma10Consts_lam_le_8 hc i₀ hP

/-- The high-range witness, including the final rotation and Pauli flow. -/
theorem full_pauli_high : FullPauliHighTarget :=
  full_high_of_signed_loss high_pauli_signed_loss

/-- Lemma 8 for mixed-unitary channels on every padded space with at least
6 · 2^k levels. The selected physical implementation, its mixed-unitary
family, the independent Haar pair, all nonidentity Pauli directions and
the path-zero observable refer to the same instance. -/
theorem backward_mixed_full_pauli : BackwardMixedFullPauliTarget :=
  backward_mixed_full_of_high full_pauli_high

end

end Indefinite.V2
