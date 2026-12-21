import Indefinite.V2HaarFullMarkOutput
import Indefinite.V2HaarFullFacts

/-!
# The marked norm bound for finite measurements

The two sample rules share the marked test and derivative. The output
correction and the flag test keep both control values throughout.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section

variable {k D : ℕ}

private theorem scale_le {cs : TC.HighConsts} (hlam : cs.lam ≤ 1 / 768) :
    131 / Real.sqrt cs.lam ≤ 5 / cs.lam := by
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hs0 : 0 < Real.sqrt cs.lam := Real.sqrt_pos.2 hlam0
  rw [div_le_div_iff₀ hs0 hlam0]
  have hsq : (131 * Real.sqrt cs.lam) ^ 2 ≤ (5 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam0.le]
    linarith
  have h1 : 131 * Real.sqrt cs.lam ≤ 5 := by nlinarith [hsq, hs0]
  calc 131 * cs.lam = (131 * Real.sqrt cs.lam) * Real.sqrt cs.lam := by
        rw [mul_assoc, Real.mul_self_sqrt hlam0.le]
    _ ≤ 5 * Real.sqrt cs.lam := mul_le_mul_of_nonneg_right h1 hs0.le

private theorem bound_of_identifications (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (x : Coeff k P)
    (hM : x.MW = markTestBoth P S des HP.a)
    (hD : x.DW S HP.p = markDW P S des HP.a HP.p) :
    normW S HP.p x ≤ lemma10C * Real.sqrt (HP.p * HP.b) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB
    have := HP.ℓ_le_m
    have := hc.countA_le
    have := hc.countB_le
    omega
  have hOut : LC.L2 (LC.haar2 k)
      (fun θ => markTestBoth P S des HP.a *ᵥ corrected S HP.p P false θ) ≤
      (131 / Real.sqrt lemma10Consts.lam) * Real.sqrt (HP.p * HP.b) := by
    refine LC.L2_le_of_forall_le (LC.haar2 k) (by positivity [lemma10Consts.lam_pos]) ?_
    intro θ
    have h := outputBoth_pt_le P S des HP hL lemma10Consts_lam_le_768 θ _
      (corrOut_unitary S false θ)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq
  have hOut' := hOut.trans (mul_le_mul_of_nonneg_right
    (scale_le lemma10Consts_lam_le_768) (Real.sqrt_nonneg _))
  have hDeriv := derivW_le P S des HP hc lemma10Consts_lam_le_768
  rw [normW, hM, hD]
  refine (add_le_add hOut' hDeriv).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  norm_num [lemma10C, lemma10Consts]

/- The input weights use the same sampling rule on both lists. -/
theorem normW_bound {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    normW S HP.p (ofWeight (Sampled.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc)) ≤
      lemma10C * Real.sqrt (HP.p * HP.b) :=
  bound_of_identifications HP P hc S des _ (ofWeight_MW_eq P S HP des hk lemma10Consts_lam_le_8 hc)
    (funext fun θ => Sampled.highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ)

/- The input weights use the separate budgets for lists A and B. -/
theorem normW_bound_unequal {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    normW S HP.p (ofWeight (highWeightData P S HP des hk lemma10Consts_lam_le_8 hc)) ≤
      lemma10C * Real.sqrt (HP.p * HP.b) :=
  bound_of_identifications HP P hc S des _ (ofWeight_MW_eq_unequal P S HP des hk lemma10Consts_lam_le_8 hc)
    (funext fun θ => highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ)

end
end Indefinite.LApp.Haar.Full
