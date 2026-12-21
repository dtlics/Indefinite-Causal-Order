import Indefinite.V2HaarLemma17
import Indefinite.V2HaarResponse
import Indefinite.V2HaarCompressTransition
import Indefinite.V2HaarCentered

/-!
# Following the same bit in both orders

The weighted tests use one continuous Haar instrument. The phase comparison
and the two order estimates refer to the very same input correlation T.
They require only zero-bias accuracy. Reading the marks additionally uses
the error hypotheses of Lemma 17.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 600000

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

variable {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (he : HP.β = HP.b) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hc : P.CountLE HP.m HP.ℓ) (S : TC.Sectors k D) {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S HP.p ε) (i₀ : TC.Dat k) (hk : 2 ≤ k)

include he hc hP hk in
/-- All four response inequalities for the same compressed test. -/
theorem response :
    Coeff.Response S HP.p ε (lemma10C * Real.sqrt (HP.p * HP.b))
      (lemma10C * (HP.b * Real.sqrt HP.β)) (tests P S HP.a i₀) := by
  have hs := Coeff.isClosed_response (P := P) S HP.p ε
    (lemma10C * Real.sqrt (HP.p * HP.b)) (lemma10C * (HP.b * Real.sqrt HP.β))
  refine tests_mem_closed P S HP hk lemma10Consts_lam_le_8 hc i₀ hs ?_
  intro des
  obtain ⟨hw, hu, hv⟩ := Sampled.norm_bounds HP he P hc S des hk
  exact Coeff.response_ofWeight_norms _ HP.p_pos (lt_of_le_of_lt HP.p_le_half (by norm_num))
    hP hw hu hv

include he hc hP hk in
/-- The real expectation of the shared input test has a lower bound from
the marks and an upper bound from comparing the two orders. -/
theorem input_test_comparison
    (ha : HP.p / 2 ≤ (tests P S HP.a i₀).aStar S HP.p) :
    let t := (ET P S HP.p (inputTests P HP.a i₀)).re
    (1 - HP.p) * (1 / 2 - 2 * lemma10C * Real.sqrt (HP.b * ε / HP.p)) ≤ t ∧
    |t| ≤ (32 / 3) * (lemma10C * (HP.b * Real.sqrt HP.β)) * Real.sqrt ε := by
  have hr := response HP he P hc S hP i₀ hk
  have hp := LC.highP_mem_Icc HP
  have hk' : 2 ≤ 2 ^ k := by
    exact (by norm_num : 2 ≤ (2 : ℕ) ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  dsimp only
  rw [← transition_eq_ET P S HP hk lemma10Consts_lam_le_8 hc i₀]
  exact ⟨Coeff.transition_ge _ HP.p_pos (lt_of_le_of_lt HP.p_le_half (by norm_num))
      HP.b_pos.le (hP.nonneg hp) ha hr, Coeff.transition_abs_le _ hp hk' hr⟩

end
end Indefinite.LApp.Haar
