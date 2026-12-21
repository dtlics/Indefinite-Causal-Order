import Indefinite.LAppDerivUSupport
import Indefinite.LCErrorTests

/-! # Sampled Bell count for general inputs

Apply the coherent single-register estimate to a singleton family. Homogeneity
removes the normalization condition on the vector supplied to the protocol.
-/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

section Count
variable {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)

def countCost (ψ : In × R → ℂ) : ℝ :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let rf (r : SampleSeq P.L des) := recFinal P des VA VB ψ r
  ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
    ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2

theorem countCost_smul (ψ : In × R → ℂ) (z : ℂ) :
    countCost P oL rL hoL hrL des HP VA VB (z • ψ) =
      ‖z‖ ^ 2 * countCost P oL rL hoL hrL des HP VA VB ψ := by
  simp only [countCost, recFinal, devFinal, LC.finalWith_smul, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

set_option maxHeartbeats 1000000 in
theorem countCost_normalized (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    countCost P oL rL hoL hrL des HP VA VB ψ ≤ 11000 * HP.b / cs.lam := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let rf (r : SampleSeq P.L des) := recFinal P des VA VB ψ r
  let ξ0 := CoherentSummand.ofPlain P R des VA VB hA hB ψ hψ
  have hcoh := coherent_counts_J P oL rL hoL hrL des HP hL (K := 40) (by norm_num) (by linarith)
    P.pattern (Y := .ref) (fun _ _ => ⟨by simp, by simp⟩) ({()} : Finset Unit) (fun _ => ξ0) (q := 0)
    (fun _ _ => by simp [ξ0, CoherentSummand.ofPlain])
  dsimp only at hcoh
  have hrf_sum : ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 = 1 := by
    let Q := recordLaw P des VA VB hA hB ψ hψ
    have hmass : ∀ r, ∑ ω, ‖rf r ω‖ ^ 2 = Q.mass r := fun r => by
      dsimp only [Q, recordLaw, rf, recFinal]
      rw [devLaw_mass P (sampleDevice P.L des) VA VB hA hB ψ hψ r, devMass]
    simp_rw [hmass]
    exact Q.sum_mass
  have hcoh' : ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
      ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (2304 / cs.lam + 1169568) * HP.b + 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) := by
    have heq : ∀ r, (∑ _a ∈ ({()} : Finset Unit), ξ0.vec r) = rf r := fun r => by
      simp [ξ0, rf, CoherentSummand.ofPlain_vec]
    simp_rw [heq, hrf_sum] at hcoh
    have hW : (({()} : Finset Unit).card : ℝ) * ∑ _a ∈ ({()} : Finset Unit), ξ0.normBound ^ 2 = 1 := by
      simp [ξ0, CoherentSummand.ofPlain]
    rw [hW] at hcoh
    linarith [show (2304 / cs.lam + 7488 * 40 + 870048 + 2304 * (0 : ℝ)) =
      2304 / cs.lam + 1169568 by ring,
      show -(40 / 32 : ℝ) * HP.b = -(5 / 4 : ℝ) * HP.b by ring]
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hlam_pos := cs.lam_pos
  refine hcoh'.trans ?_
  rw [show 11000 * HP.b / cs.lam = 11000 / cs.lam * HP.b by ring]
  have hinv : 160 ≤ 1 / cs.lam := (le_div_iff₀ hlam_pos).mpr (by linarith)
  have hexp_le : Real.exp (-(5 / 4 : ℝ) * HP.b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hconst : (1169568 + 70272 : ℝ) ≤ 8696 * (1 / cs.lam) := by linarith
  have heq : 11000 / cs.lam * HP.b = (2304 * (1 / cs.lam) + 8696 * (1 / cs.lam)) * HP.b := by ring
  rw [heq, show 2304 / cs.lam = 2304 * (1 / cs.lam) by ring]
  have hexp_b : 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) ≤ 70272 * HP.b := by nlinarith
  nlinarith

theorem countCost_le (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ) :
    countCost P oL rL hoL hrL des HP VA VB ψ ≤ 11000 * HP.b / cs.lam * ∑ x, ‖ψ x‖ ^ 2 := by
  let d := ∑ x, ‖ψ x‖ ^ 2
  by_cases hd : d = 0
  · have hzero : (0 : ℂ) • ψ = ψ := by
      funext x
      have h : ψ x = 0 := by
        by_contra h
        have : 0 < d := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, by positivity⟩
        exact this.ne hd.symm
      simp [h]
    have hc := countCost_smul P oL rL hoL hrL des HP VA VB ψ 0
    rw [hzero, norm_zero, zero_pow two_ne_zero, zero_mul] at hc
    change _ ≤ _ * d
    rw [hc, hd, mul_zero]
  · have hpos : 0 < d :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hd)
    let z : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹
    have hzn : ‖z‖ ^ 2 = d⁻¹ := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
    have hn : ∑ x, ‖(z • ψ) x‖ ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hzn, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hd
    have hu := countCost_normalized P oL rL hoL hrL des HP VA VB hL hlam hA hB (z • ψ) hn
    rw [countCost_smul, hzn, inv_mul_eq_div] at hu
    exact (div_le_iff₀ hpos).mp hu

end Count

theorem supInit_norm (S : TC.Sectors k D) (m : ℕ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ) :
    ∑ x, ‖supInitVec m (LC.basisInput S true) w x‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
  have hbasis : ∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2 = 1 :=
    LC.basisInput_norm S true
  rw [Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin D) × _ => _)]
  calc ∑ x : Fin 2 × Fin D, ∑ rs : LC.Ref k × SupRem k m,
          ‖supInitVec m (LC.basisInput S true) w (x, rs)‖ ^ 2
      = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ∑ s : SupRem k m,
          ‖supInitVec m (LC.basisInput S true) w (x, (r, s))‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    _ = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ‖LC.basisInput S true (x, r)‖ ^ 2 * ∑ s, ‖w s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
        · simp [supInitVec, mul_pow, ← Finset.mul_sum]
        · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp only [supInitVec, dif_neg hc, norm_zero, zero_pow two_ne_zero]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
    _ = (∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2) * ∑ s, ‖w s‖ ^ 2 := by
        rw [Fintype.sum_prod_type (f := fun y : (Fin 2 × Fin D) × LC.Ref k => ‖LC.basisInput S true y‖ ^ 2), Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hbasis, one_mul]

end
end Indefinite.LApp.Sampled.Reserve
