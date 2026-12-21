import Mathlib.Analysis.Matrix.Normed
import Indefinite.V2HaarResponseData
import Indefinite.V2HaarResponseArithmetic

/-!
The phase response, both order responses and the transfer between orders pass
simultaneously to the continuous measurement. The estimates below use those
actual scores to recover the high-regime bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

theorem MixLinear.constraint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (h : MixLinear f) (r : ℝ) :
    Convex ℝ {x | |f x| ≤ r} ∧ IsClosed {x | |f x| ≤ r} := by
  refine ⟨?_, isClosed_le (continuousOn_univ.mp
    (h.convex_abs.continuousOn isOpen_univ)) continuous_const⟩
  simpa only [Set.mem_univ, true_and] using h.convex_abs.convex_le r

namespace Coeff

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p ε w u : ℝ)

/-- A common closed convex constraint for the four responses. -/
theorem response_set :
    Convex ℝ {x : Coeff k P | Response S p ε w u x} ∧
      IsClosed {x : Coeff k P | Response S p ε w u x} := by
  have ha := ((mix_aStar (P := P) S p).sub_mul (mix_transition S p)
    (p / (1 - p))).constraint (E := Coeff k P) (2 * Real.sqrt ε * w)
  have hf := ((mix_aFirst (P := P) S p).sub_mul (mix_transition S p)
    (1 - 1 / (4 : ℝ) ^ k)).constraint (E := Coeff k P) (2 * u * Real.sqrt ε)
  have htr := ((mix_aFirst (P := P) S p).sub_mul (mix_aSecond S p)
    (1 - p)).constraint (E := Coeff k P) (4 * u * Real.sqrt ε)
  have hs := (mix_aSecond (P := P) S p).constraint (E := Coeff k P) (2 * u * Real.sqrt ε)
  exact ⟨ha.1.inter (hf.1.inter (htr.1.inter hs.1)), ha.2.inter (hf.2.inter (htr.2.inter hs.2))⟩

theorem convex_response : Convex ℝ {x : Coeff k P | Response S p ε w u x} :=
  (response_set S p ε w u).1

theorem isClosed_response : IsClosed {x : Coeff k P | Response S p ε w u x} :=
  (response_set S p ε w u).2

variable {S p ε w u} {C b : ℝ}

theorem transition_ge (x : Coeff k P) (hp0 : 0 < p) (hp1 : p < 1)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (ha : p / 2 ≤ x.aStar S p)
    (hr : Response S p ε (C * Real.sqrt (p * b)) u x) :
    (1 - p) * (1 / 2 - 2 * C * Real.sqrt (b * ε / p)) ≤ x.transition S p :=
  phase_scalar hp0 hp1 hb hε ha hr.1

theorem transition_abs_le (x : Coeff k P) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hk : 2 ≤ 2 ^ k) (hr : Response S p ε w u x) :
    |x.transition S p| ≤ (32 / 3) * u * Real.sqrt ε :=
  rotation_scalar hp (TC.three_quarters_le_one_sub_inv_four_pow hk)
    hr.2.1 hr.2.2.1 hr.2.2.2

/-- The second parity score is large under the small-error hypotheses.
Only the lower score and the first three responses enter its proof. -/
theorem a_second_ge_of_response (x : Coeff k P) (hk : 2 ≤ 2 ^ k)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (ha : p / 2 ≤ x.aStar S p) (hr : Response S p ε (C * Real.sqrt (p * b)) u x)
    (hphase : 2 * C * Real.sqrt (b * ε / p) ≤ 1 / 4)
    (hord : u * Real.sqrt ε ≤ 1 / 128) : (3 : ℝ) / 64 ≤ x.aSecond S p := by
  have ht := transition_ge x hp0 (by linarith) hb hε ha hr
  have hlo : (1 : ℝ) / 8 ≤ x.transition S p := by
    have hm := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - p by linarith)
      (show (1 : ℝ) / 4 ≤ 1 / 2 - 2 * C * Real.sqrt (b * ε / p) by linarith)
      (by norm_num) (by linarith)
    linarith only [ht, hm]
  exact second_scalar hp0 hp_half (TC.three_quarters_le_one_sub_inv_four_pow hk)
    hlo hr.2.1 hr.2.2.1 hord

/-- High-regime lower bound from the actual compressed tests and their responses. -/
theorem bound_of_response {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (x : Coeff k P) (hk : 2 ≤ 2 ^ k) (hC : 0 < C) (hε : 0 ≤ ε)
    (hg : Good S HP.p (C * Real.sqrt (HP.p * HP.b)) (C * (HP.b * Real.sqrt HP.β)) x)
    (hr : Response S HP.p ε (C * Real.sqrt (HP.p * HP.b)) (C * (HP.b * Real.sqrt HP.β)) x) :
    cs.δ / (64 * ((32 / 3) * C) ^ 2) / (HP.β * HP.b ^ 2) ≤ ε := by
  have hp1 : HP.p < 1 := by linarith [HP.p_le_half]
  have ht := transition_ge x HP.p_pos hp1 HP.b_pos.le hε hg.1 hr
  have hr' := transition_abs_le x ⟨HP.p_pos.le, hp1.le⟩ hk hr
  apply HP.h34_arith (by positivity) hε
  calc
    _ ≤ (1 - HP.p) * (1 / 2 - 2 * C * Real.sqrt (HP.b * ε / HP.p)) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith : 2 * C ≤ (32 / 3) * C)
          (Real.sqrt_nonneg _)) _) (sub_nonneg.mpr hp1.le)
    _ ≤ x.transition S HP.p := ht
    _ ≤ |x.transition S HP.p| := le_abs_self _
    _ ≤ (32 / 3) * (C * (HP.b * Real.sqrt HP.β)) * Real.sqrt ε := hr'
    _ = _ := by ring

end Coeff

end

end Indefinite.LApp.Haar
