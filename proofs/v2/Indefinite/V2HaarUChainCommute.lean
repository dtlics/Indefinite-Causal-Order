import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarUSupport
import Indefinite.LAppDerivUReserve

/-! # Commuting the sampled insertion with the signed estimate -/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
open Indefinite.LApp.LAppDerivUVAAux hiding supA_liftSupRE_transJRef norm_transJRef_le_eight comm_envRegOp_transJ_Lt_uva

namespace Indefinite.LApp.Sampled
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}

open private envTensorOut_eq_noncommProd from Indefinite.LAppCoherent

open Classical in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem commute_Ct_signedLOut_uva (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (t : Fin P.L) (ht : P.pattern t = true) (g : TC.Dat k × TC.Dat k → ℂ)
    (r : SampleSeq P.L des) (rs : Fin P.L → SignedLRec des)
    (hsurv : ∀ s' : Fin P.L, (!P.pattern s' && decide (s' < t)) = false → ∀ b f, rs s' ≠ .survive b f) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    Commute
      ((8 : ℂ)⁻¹ • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
        ordSideOp P (LC.Ref k × SupRem k HP.m) k t))
      (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs) := by
  intro rL hrL mask
  let K (s' : Fin P.L) := signedLStepKraus des P.pattern HP.a (normSupplyM g) mask s' (fun j => (rs j).sample) (rs s')
  have hK1 : ∀ s' : Fin P.L, P.pattern s' = true → K s' = 1 := fun s' hs' => by
    have hm : mask s' = false := by simp [mask, hs']
    cases hrs : rs s' with
    | sampled _ _ => simp [K, hrs, signedLStepKraus]
    | discard => simp [K, hrs, signedLStepKraus, hm]
    | survive b f => exact absurd hrs (hsurv s' hm b f)
  -- Every factor at a slot other than t commutes with the sampled test at t.
  -- The factor at t is the identity, because it is a B slot.
  let A := Finset.univ.erase t
  have hKeq : K = fun j => if j ∈ A then K j else 1 := by
    funext j
    by_cases h : j = t
    · subst j; simp [A, hK1 t ht]
    · simp [A, h]
  change Commute _ (envTensorOut P (LC.Ref k × SupRem k HP.m) K)
  rw [hKeq, envTensorOut_eq_noncommProd,
    supA_liftSupRE_transJRef (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk)]
  refine Finset.noncommProd_commute _ _ _ _ fun j hj => ?_
  have htj : t ≠ j := (Finset.ne_of_mem_erase hj).symm
  refine Commute.smul_left (Commute.mul_left ?_ ?_) _
  · convert commute_Ji_envRegOp_of_ne P (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k))
      (rL.fst (β := SupRem k HP.m)) TC.Lens.Lawful.empty hrL.fst des P.pattern HP.a htj
      (D_addr := .ref) (by simp) ⟨by simp, by simp⟩ r (K j) using 1
    all_goals congr 1 <;> exact Subsingleton.elim _ _
  · exact envRegOp_commute htj _ _

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
open Classical in
theorem derivU_h_per_t_LHS_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (t : Fin P.L) (ht : P.pattern t = true) (g : TC.Dat k × TC.Dat k → ℂ)
    (dw : ({q : SampleSeq P.L des × (Fin P.L → SignedLRec des) //
        q.1 ∈ Good des P.pattern HP.T₀ 40 ∧ q.1 t = none ∧
        (fun j => (q.2 j).sample) = q.1 ∧
        ∀ s : Fin P.L, (!P.pattern s && decide (s < t)) = false → ∀ b f, q.2 s ≠ .survive b f}) →
      (TC.Dat k × TC.Dat k → ℂ) → ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) → ℝ)
    (hpair_bd : ∀ s g',
      let rL := uvRefDataLens k
      let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
      let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
        TC.Lens.Lawful.empty hrL.fst
      let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
      let C_t : CMatrix (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
        (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t s.1.1) *
          ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
      let w_vec (g0 : TC.Dat k × TC.Dat k → ℂ) :=
        ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
          (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g0)
      let rf (g0 : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
        LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g0)) r P.L
      ∑ ω, ‖((Ssum ℛ_s (.slotOut t) (signedLPosAddrs s.1.2) -
          Ssum ℛ_s (.slotOut t) (signedLNegAddrs s.1.2)) *ᵥ
        (C_t *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g') mask s.1.2 *ᵥ rf g' s.1.1))) ω‖ ^ 2 ≤
        ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g' p ∂((cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k)))) :
    let w_vec (g0 : TC.Dat k × TC.Dat k → ℂ) :=
      ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
        (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g0)
    let rf (g0 : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g0)) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let GoodR := @Finset.filter _ (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
      (Classical.decPred _) Finset.univ
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    let S_t := {q : SampleSeq P.L des × (Fin P.L → SignedLRec des) //
      q.1 ∈ Good des P.pattern HP.T₀ 40 ∧ q.1 t = none ∧
      (fun j => (q.2 j).sample) = q.1 ∧
      ∀ s : Fin P.L, mask s = false → ∀ b f, q.2 s ≠ .survive b f}
    let μP2 := (cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))
    ∑ r ∈ GoodR, (if r t = none then
          ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des HP.a t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
          else 0) ≤
        (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 *
          ∑ s : S_t, ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 := by
  classical
  intro w_vec rf rL hrL GoodR mask S_t μP2
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hn_pos : (0 : ℝ) < Fintype.card (TC.Dat k) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_eq : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  have hnb : (Fintype.card (TC.Dat k) : ℝ) ≤ HP.b := by rw [hn_eq]; exact HP.n_le_b
  have hm_eq : (HP.m : ℝ) = HP.b * (Fintype.card (TC.Dat k) : ℝ) ^ 2 := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [HP.hm, hn_eq, h4]; ring
  have hm_sq : Fintype.card (TC.Dat k) ^ 2 ≤ HP.m := by
    have h : ((Fintype.card (TC.Dat k) ^ 2 : ℕ) : ℝ) ≤ (HP.m : ℝ) := by
      rw [Nat.cast_pow, hm_eq]; nlinarith [HP.one_le_b, sq_nonneg (Fintype.card (TC.Dat k) : ℝ)]
    exact_mod_cast h
  have hL : P.L ≤ 2 * HP.m := by have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc HP.a * (P.L : ℝ) ≤ HP.a * (2 * HP.m : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hL) HP.a_pos.le
      _ = HP.a * (2 * (HP.b * 4 ^ k)) := by rw [HP.hm]
      _ = 2 * cs.lam * (2 : ℝ) ^ k := by rw [TC.HighParams.a, TC.HighParams.T₀, h4]; field_simp [HP.b_pos.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
    TC.Lens.Lawful.empty hrL.fst
  let C_t (r : SampleSeq P.L des) : CMatrix (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
    (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
      ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
  calc _ = ∑ r ∈ GoodR, if r t = none then
          (8 : ℝ) ^ 2 * ∑ ω, ‖(LtSample P (LC.Ref k × SupRem k HP.m)
            (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
            TC.Lens.Lawful.empty hrL.fst des HP.a (normSupplyM g) t r *ᵥ (C_t r *ᵥ rf g r)) ω‖ ^ 2
          else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrt : r t = none
        · rw [if_pos hrt, if_pos hrt]
          have hO_L : Commute (ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
              (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r)) := by
            rw [supA_liftSupRE_LtRef_eq_LtSample]
            exact commute_ordSideOp_LtSample (P := P) (R := LC.Ref k × SupRem k HP.m)
              (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k))
              (rL.fst (β := SupRem k HP.m)) TC.Lens.Lawful.empty hrL.fst des HP.a (normSupplyM g) t r
          have hcomm_CL : Commute (C_t r)
              (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r)) := by
            dsimp only [C_t]
            refine Commute.smul_left (Commute.mul_left ?_ hO_L) _
            rw [supA_liftSupRE_transJRef (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk),
              supA_liftSupRE_LtRef_eq_LtSample]
            convert commute_Ji_LtSample (P := P) (R := LC.Ref k × SupRem k HP.m)
              (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k))
              (rL.fst (β := SupRem k HP.m)) TC.Lens.Lawful.empty hrL.fst des HP.a (normSupplyM g) t r using 1
            all_goals congr 1 <;> exact Subsingleton.elim _ _
          have heq_v : supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r) =
            (8 : ℂ) • (LtSample P (LC.Ref k × SupRem k HP.m)
              (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
              TC.Lens.Lawful.empty hrL.fst des HP.a (normSupplyM g) t r *ᵥ (C_t r *ᵥ rf g r)) := by
            rw [← supA_liftSupRE_LtRef_eq_LtSample, supA_liftSupRE_mul]
            calc (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
                    supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r)) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)
                = (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
                    (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r) *
                      ordSideOp P (LC.Ref k × SupRem k HP.m) k t)) *ᵥ rf g r := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
                    (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *
                      supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r))) *ᵥ rf g r := by
                    rw [hO_L.eq]
              _ = ((8 : ℂ) • (C_t r * supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r))) *ᵥ rf g r := by
                    simp only [C_t, Matrix.smul_mul, smul_smul,
                      show (8 : ℂ) * 8⁻¹ = 1 by norm_num, one_smul, Matrix.mul_assoc]
              _ = (8 : ℂ) • (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                    (C_t r *ᵥ rf g r)) := by
                    rw [hcomm_CL.eq]; simp only [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
          rw [heq_v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by simp [Pi.smul_apply, mul_pow]
        · simp [hrt]
    _ ≤ (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ s : S_t, ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 := by
        rw [Finset.mul_sum]
        have hcomm_C_s : ∀ r rs, (∀ s' : Fin P.L, mask s' = false → ∀ b f, rs s' ≠ .survive b f) →
            Commute (C_t r) (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs) :=
          fun r rs hsurv => commute_Ct_signedLOut_uva P des HP t ht g r rs hsurv
        calc ∑ r ∈ GoodR, (if r t = none then (8 : ℝ) ^ 2 * _ else 0)
            ≤ ∑ r ∈ GoodR, (if r t = none then
                (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 *
                  ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
                    ∑ ω, ‖((Ssum ℛ_s (.slotOut t) (signedLPosAddrs rs) -
                        Ssum ℛ_s (.slotOut t) (signedLNegAddrs rs)) *ᵥ
                      (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs *ᵥ (C_t r *ᵥ rf g r))) ω‖ ^ 2
                else 0) := by
              refine Finset.sum_le_sum fun r _ => ?_
              split_ifs
              · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (normSq_LtSample_mulVec_le_signedL P (LC.Ref k × SupRem k HP.m)
                    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
                    TC.Lens.Lawful.empty hrL.fst des HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd
                    (normSupplyM_isHermitian g) (norm_normSupplyM_le_one g) t r (C_t r *ᵥ rf g r))
                  (by positivity)
              · exact le_rfl
          _ = ∑ s : S_t, (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 *
                ∑ ω, ‖((Ssum ℛ_s (.slotOut t) (signedLPosAddrs s.1.2) -
                    Ssum ℛ_s (.slotOut t) (signedLNegAddrs s.1.2)) *ᵥ
                  (C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1))) ω‖ ^ 2 := by
              have hdrop : ∀ (r : SampleSeq P.L des) (rs : Fin P.L → SignedLRec des),
                  (∃ s' : Fin P.L, mask s' = false ∧ ∃ b f, rs s' = .survive b f) →
                  signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs = 0 := fun r rs ⟨s', hms, b, f, hrs⟩ =>
                by
                  ext ω' ω; simp only [signedLOut, envTensorOut, Matrix.of_apply, Matrix.zero_apply]
                  split_ifs
                  · exact Finset.prod_eq_zero (Finset.mem_univ s') (by simp [signedLStepKraus, hms, hrs])
                  · rfl
              rw [show (∑ r ∈ GoodR, if r t = none then (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * _ else 0) =
                  ∑ r ∈ GoodR.filter (fun r => r t = none),
                    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des =>
                      (fun j => (rs j).sample) = r ∧ ∀ s', mask s' = false → ∀ b f, rs s' ≠ .survive b f),
                      (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 *
                        ∑ ω, ‖((Ssum ℛ_s (.slotOut t) (signedLPosAddrs rs) -
                            Ssum ℛ_s (.slotOut t) (signedLNegAddrs rs)) *ᵥ
                          (C_t r *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs *ᵥ rf g r))) ω‖ ^ 2 by
                rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]; symm
                calc _ = ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des =>
                          (fun j => (rs j).sample) = r ∧ ∀ s', mask s' = false → ∀ b f, rs s' ≠ .survive b f),
                        (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 *
                          ∑ ω, ‖((Ssum ℛ_s (.slotOut t) (signedLPosAddrs rs) -
                              Ssum ℛ_s (.slotOut t) (signedLNegAddrs rs)) *ᵥ
                            (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs *ᵥ (C_t r *ᵥ rf g r))) ω‖ ^ 2 :=
                      Finset.sum_congr rfl fun rs hrs => congrArg (fun x => (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * x)
                        (Finset.sum_congr rfl fun ω _ => by
                          refine congrArg (fun v : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ =>
                            ‖((Ssum ℛ_s (.slotOut t) (signedLPosAddrs rs) -
                                Ssum ℛ_s (.slotOut t) (signedLNegAddrs rs)) *ᵥ v) ω‖ ^ 2) ?_
                          rw [Matrix.mulVec_mulVec, (hcomm_C_s r rs (Finset.mem_filter.mp hrs).2.2).eq, ← Matrix.mulVec_mulVec])
                  _ = _ := Finset.sum_subset (fun rs hrs => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrs).2.1⟩)
                      fun rs hrs hnot => by
                        have hfail : ∃ s', mask s' = false ∧ ∃ b f, rs s' = .survive b f := by
                          by_contra hc'; push Not at hc'
                          exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrs).2, hc'⟩)
                        simp [hdrop r rs hfail]]
              rw [Finset.sum_sigma']
              refine Finset.sum_bij (fun p hp => ⟨(p.1, p.2),
                  ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1).2,
                   (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2,
                   (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1,
                   (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2⟩⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun p₁ _ p₂ _ h => by
                  have h12 : (p₁.1, p₁.2) = (p₂.1, p₂.2) := congrArg Subtype.val h
                  exact Sigma.ext (congrArg Prod.fst h12) (heq_of_eq (congrArg Prod.snd h12)))
                (fun s _ => ⟨⟨s.1.1, s.1.2⟩, Finset.mem_sigma.2
                  ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2.1⟩, s.2.2.1⟩,
                   Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2.2.2.1, s.2.2.2.2⟩⟩, rfl⟩)
                (fun _ _ => rfl)
          _ ≤ ∑ s : S_t, (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpair_bd s g) (by positivity)

end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp.Sampled
