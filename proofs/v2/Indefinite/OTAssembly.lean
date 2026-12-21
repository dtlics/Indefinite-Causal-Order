import Indefinite.OTSemTest
import Indefinite.OTComplete
import Indefinite.OTSound
import Indefinite.OTCommonBasis

/-!
# Proposition 13 blueprint: assembly

For `d ≥ 2`, `0 < p ≤ 1`, boxes `(1-p) id + p A` and `(1-p) id + p B` with `A`, `B` mixtures of
measurements:
* the circuit `otTree d p` makes `m t ≤ C √d log d / p` calls (`otTree_budget`);
* its acceptance probability is `otBinom a m [T ≤ ·] 0` with `a = otAcc d r t ((A+B)/2-noise)`
  (`otRep_accept`);
* if `S(A,B) = 0` then `A = B = Δ_W` (`otMix_common_basis`), so `a ≥ 59λ/64`
  (`otAcc_complete`) and the circuit accepts with probability `≥ 2/3`;
* if `S(A,B) ≥ 1/4` then `C = (A+B)/2` has `S(C,C) ≥ 1/8` (`otMix_half_vis`), hence
  `Tr X_C² = d(1 - S(C,C)) ≤ 7d/8`, so `a ≤ Tr(Z ρ) ≤ 57λ/64` (`otClampTrace_le`,
  `otSound_total`) and the circuit accepts with probability `≤ 1/3`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory

namespace Indefinite
namespace OrdTest

noncomputable section

/-- `(1/2) (D + D) = D`. -/
private theorem half_smul_add_self {d : ℕ} (D : MatrixMap (Fin d) (Fin d)) :
    (1 / 2 : ℂ) • (D + D) = D := by
  rw [← two_smul ℂ D, smul_smul]
  norm_num

/-- The averaged channel of boxes `(1-p) id + p A` and `(1-p) id + p B` is
`(1-p) id + p (A+B)/2`. -/
theorem otHalfMap_comb {d : ℕ} {p : ℝ} {A B : MatrixMap (Fin d) (Fin d)} {I J : Type}
    [Fintype I] [Fintype J] (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hNA : MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • A)
    (hNB : MatrixMap.ofKraus KB = (1 - p) • LinearMap.id + p • B) :
    otHalfMap KA KB = (1 - p) • LinearMap.id + p • ((1 / 2 : ℂ) • (A + B)) := by
  unfold otHalfMap
  rw [hNA, hNB]
  refine LinearMap.ext fun X => ?_
  ext i j
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- One run accepts with a probability in `[0, 1]` (`ρ_N` is a state, `0 ≤ E ≤ 1`). -/
theorem otAcc_mem {d r t : ℕ} [NeZero d] [NeZero r] {I J : Type} [Fintype I] [Fintype J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    0 ≤ otAcc d r t (otHalfMap KA KB) ∧ otAcc d r t (otHalfMap KA KB) ≤ 1 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hσ : (otAddrState d r t (otHalfMap KA KB)).PosSemidef :=
    otAddrState_posSemidef d r t KA KB
  have htr : trace (otAddrState d r t (otHalfMap KA KB)) = 1 :=
    otAddrState_trace (otHalfMap KA KB) (otHalfMap_tp KA KB hKA hKB) hd hr t
  obtain ⟨h0, h1, -⟩ := otClampTrace_bounds (otZ_posSemidef (r := r) t).isHermitian hσ
  rw [htr, Complex.one_re] at h1
  exact ⟨h0, h1⟩

/-- The budget of `otTree d p`. -/
theorem otTree_budget {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((otRepBudget (otT d p) otReps : ℕ) : ℝ) ≤ otConst * Real.sqrt d * Real.log d / p := by
  rw [otRepBudget_eq]
  exact otBudget_le hd hp0 hp1

/-- Completeness of Proposition 13 for the circuit `otTree d p`. -/
theorem otTree_complete {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {μA μB : Measure (Matrix.unitaryGroup (Fin d) ℂ)} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] {A B : MatrixMap (Fin d) (Fin d)} (hA : OTMix μA A)
    (hB : OTMix μB B) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (hNA : MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • A)
    (hNB : MatrixMap.ofKraus KB = (1 - p) • LinearMap.id + p • B)
    (hvis : visibility A B = 0) :
    2 / 3 ≤ acceptProbability (otTree d p) KA KB hKA hKB := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨W, hAW, hBW⟩ := otMix_common_basis hA hB hvis
  have hN : otHalfMap KA KB =
      (1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ) := by
    rw [otHalfMap_comb KA KB hNA hNB, hAW, hBW,
      half_smul_add_self (dephasing (W : Matrix (Fin d) (Fin d) ℂ))]
  have hacc : 59 * otLam d / 64 ≤ otAcc d (otR d) (otT d p) (otHalfMap KA KB) := by
    rw [hN]
    exact otAcc_complete hd hp0 hp1 W
  obtain ⟨ha0, ha1⟩ := otAcc_mem (d := d) (r := otR d) (t := otT d p) KA KB hKA hKB
  have hl : 1 / 36 ≤ otLam d := (otLam_bounds hd).1
  have hlpos : 0 < otLam d := lt_of_lt_of_le (by norm_num) hl
  have hε : 0 < otLam d / 64 := div_pos hlpos (by norm_num)
  have key := otBinom_high (θ := 58 * otLam d / 64) ha0 ha1 hε (otReps_large hd)
    (by linarith)
  unfold otTree
  rw [otRep_accept]
  exact key

/-- Soundness of Proposition 13 for the circuit `otTree d p`. -/
theorem otTree_sound {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {μA μB : Measure (Matrix.unitaryGroup (Fin d) ℂ)} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] {A B : MatrixMap (Fin d) (Fin d)} (hA : OTMix μA A)
    (hB : OTMix μB B) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (hNA : MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • A)
    (hNB : MatrixMap.ofKraus KB = (1 - p) • LinearMap.id + p • B)
    (hvis : 1 / 4 ≤ visibility A B) :
    acceptProbability (otTree d p) KA KB hKA hKB ≤ 1 / 3 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hμC, hC⟩ := otMix_half hA hB
  haveI := hμC
  have hN : otHalfMap KA KB = (1 - p) • LinearMap.id + p • ((1 / 2 : ℂ) • (A + B)) :=
    otHalfMap_comb KA KB hNA hNB
  have hK : MatrixMap.ofKraus (otHalfKraus KA KB) =
      (1 - p) • LinearMap.id + p • ((1 / 2 : ℂ) • (A + B)) := by
    rw [← otHalfMap_eq_ofKraus, hN]
  obtain ⟨hC1, hCtp⟩ := otMix_unital_tp hC
  obtain ⟨hXpsd, hXle, hsw⟩ := otMix_cross_props hC
  have hX2 : (trace (otCross ((1 / 2 : ℂ) • (A + B)) * otCross ((1 / 2 : ℂ) • (A + B)))).re ≤
      7 / 8 * d := by
    rw [otMix_cross_trace hC hC, Fintype.card_fin]
    have h8 : 1 / 8 ≤ visibility ((1 / 2 : ℂ) • (A + B)) ((1 / 2 : ℂ) • (A + B)) := by
      have := otMix_half_vis hA hB
      linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hσ : (otAddrState d (otR d) (otT d p) (otHalfMap KA KB)).PosSemidef :=
    otAddrState_posSemidef d (otR d) (otT d p) KA KB
  have hZ := otSound_total hd hp0 hp1 ((1 / 2 : ℂ) • (A + B)) (otHalfKraus KA KB) hK hC1 hCtp
    hXpsd.isHermitian hXle hsw hX2
  rw [← hN] at hZ
  have hacc : otAcc d (otR d) (otT d p) (otHalfMap KA KB) ≤ 57 * otLam d / 64 :=
    (otClampTrace_le (otZ_posSemidef (r := otR d) (otT d p)) hσ).trans hZ
  obtain ⟨ha0, ha1⟩ := otAcc_mem (d := d) (r := otR d) (t := otT d p) KA KB hKA hKB
  have hl : 1 / 36 ≤ otLam d := (otLam_bounds hd).1
  have hlpos : 0 < otLam d := lt_of_lt_of_le (by norm_num) hl
  have hε : 0 < otLam d / 64 := div_pos hlpos (by norm_num)
  have key := otBinom_low (θ := 58 * otLam d / 64) ha0 ha1 hε (otReps_large hd)
    (by linarith)
  unfold otTree
  rw [otRep_accept]
  exact key

end

end OrdTest
end Indefinite
