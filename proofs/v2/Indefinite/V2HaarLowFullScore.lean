import Indefinite.V2HaarLowFullScoreCore
import Indefinite.V2HaarLowFullSplit

/-!
# The low-range score with both returned control values

The returning correction and Pauli generator act on target path zero
for either value of the returned control. The projected state on the
opposite control is small under the path-zero accuracy hypothesis. Its
contribution costs at most its root mean square norm times the norm of
the full test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull

noncomputable section

variable {k D : ℕ} {S : TC.Sectors k D}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}

section Comparison

variable {pA ηA pB ηB r : ℝ} (T : TC.LowTest2 S pA ηA pB ηB r P π)

/-- The extra term is paired against the full tested vector. -/
theorem abs_wrongMean_le :
    |wrongMean T| ≤ LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) * normM T := by
  unfold wrongMean
  simp_rw [wrongPt_eq T]
  exact abs_integral_inner_le (LC.mu1 k (TC.Dat k)) (continuous_wrongVector T)
    ((continuous_Mtest T).matrix_mulVec (continuous_w T))

/-- Comparison before imposing any small-error assumption. -/
theorem mean_ge_sub_wrong_control :
    T.mean - LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) * normM T ≤ mean T := by
  rw [mean_eq T, sub_eq_add_neg]
  exact add_le_add le_rfl (abs_le.mp (abs_wrongMean_le T)).1

end Comparison

/-- On an equal-budget schedule, retain at least half the tagged-pair
score when the full path-zero generator is restored. -/
theorem mean_ge_full {b ε : ℝ}
    (T : TC.LowTest S (lowConsts9.δ / b) (lowConsts9.γ / b) P π)
    (hb : 1 ≤ b)
    (hsmall : ε ≤ c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2)
    (hmean : κLemma9 * (lowConsts9.δ / b) ≤ T.mean)
    (hM : normM T ≤ CLemma9 * Real.sqrt b)
    (hw : LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) ≤ Real.sqrt ε) :
    κLemma9 * (lowConsts9.δ / b) / 2 ≤ mean T := by
  have hbound : LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) * normM T ≤
      κLemma9 * (lowConsts9.δ / b) / 2 :=
    (mul_le_mul hw hM (LC.L2_nonneg _ _) (Real.sqrt_nonneg _)).trans
      (absorb_wrong_control hb hsmall)
  calc
    κLemma9 * (lowConsts9.δ / b) / 2 =
        κLemma9 * (lowConsts9.δ / b) - κLemma9 * (lowConsts9.δ / b) / 2 := by ring
    _ ≤ T.mean - LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) * normM T :=
        sub_le_sub hmean hbound
    _ ≤ mean T := mean_ge_sub_wrong_control T

end

end Indefinite.LApp.LowFull
