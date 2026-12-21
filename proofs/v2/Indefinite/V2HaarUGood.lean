import Indefinite.V2HaarUPerSlot
import Indefinite.V2HaarReserve

/-! # Sum of the good-event contribution and the exponential tails

Exchange the finite sums over B slots and records before using the bound for
the sampled B filter. The bound requires the entire record distribution.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp.Sampled
open Indefinite.LApp.LAppDerivUVAAux
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}
open Classical in
set_option maxHeartbeats 4000000 in
/-- Good-event contribution summed over the B slots. -/
theorem derivU_h_good_and_tail_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k) :
    let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
      ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
        (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let goodPart (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
      4 * (max 1 ‖supplyM g‖) ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des HP.a t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
    Integrable goodPart (cgaussPi (TC.Dat k × TC.Dat k)) ∧
      ∫ g, goodPart g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤ (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
  classical
  intro w_vec rf rL hrL goodPart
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
  have hrf_cont : ∀ r : SampleSeq P.L des, Continuous fun g => rf g r := fun r => by
    have hw_cont : Continuous w_vec := continuous_pi fun x => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_finsetSum _ fun z _ =>
        continuous_const.mul ((continuous_finsetProd _ fun j _ => (continuous_apply j).pow _).div_const _))
    have hhist_cont : ∀ n : ℕ, Continuous fun g =>
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r n := fun n => by
      induction n with
      | zero =>
        refine continuous_pi fun ω => ?_
        simp only [supA_recHist, LC.historyWith_zero, LC.initVec]
        split_ifs
        · refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
          dsimp only [supInitVec]; split_ifs
          · exact continuous_const.mul ((continuous_apply _).comp hw_cont)
          · exact continuous_const
        · exact continuous_const
      | succ n ih =>
        by_cases hn : n < P.L
        · simp_rw [supA_recHist, LC.historyWith_succ P _ _ hn]
          exact continuous_pi fun ω => continuous_finsetSum _ fun ω₁ _ =>
            continuous_const.mul (continuous_finsetSum _ fun ω₂ _ =>
              continuous_const.mul ((continuous_apply ω₂).comp ih))
        · simp_rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih
    exact continuous_pi fun ω => continuous_finsetSum _ fun ω' _ =>
      continuous_const.mul ((continuous_apply ω').comp (hhist_cont P.L))
  have hnorm_w : ∀ g, ∑ x, ‖w_vec g x‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g := fun g => by
    have hdot : ∀ {α : Type} [Fintype α] (v : α → ℂ), (∑ x, ‖v x‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec, ← hdot]; rfl
  have hrf_mass : ∀ g, ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 =
      supplyDensity (c := TC.Dat k) (2 * HP.m) g := fun g => by
    set d := supplyDensity (c := TC.Dat k) (2 * HP.m) g
    by_cases hd : d = 0
    · have hw0 : w_vec g = 0 := funext fun x => by
        have h := hnorm_w g; rw [show supplyDensity (c := TC.Dat k) (2 * HP.m) g = d from rfl, hd] at h
        have hx : ‖w_vec g x‖ ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (f := fun y => ‖w_vec g y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans_eq h)
          (sq_nonneg _)
        simpa [sq_eq_zero_iff] using hx
      have hrf0 : ∀ r, rf g r = 0 := fun r => by
        have hh0 : ∀ n, supA_recHist P S des p h₀ θ HP.m (0 : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m) → ℂ) r n = 0 := fun n => by
          induction n with
          | zero => funext ω; simp [supA_recHist, LC.historyWith_zero, LC.initVec]
          | succ n ih =>
            by_cases hn : n < P.L
            · rw [supA_recHist, LC.historyWith_succ P _ _ hn, show LC.historyWith P _ 0 n = 0 from ih]; simp
            · rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih
        have hψ0 : supInitVec HP.m (LC.basisInput S true) (w_vec g) = 0 := by funext x; simp [supInitVec, hw0]
        simp [rf, hψ0, hh0 P.L]
      simp [hrf0, hd]
    · have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
      let wn := ((Real.sqrt d)⁻¹ : ℂ) • w_vec g
      have hwn : ∑ x, ‖wn x‖ ^ 2 = 1 := by
        simp_rw [wn, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
        rw [← Finset.mul_sum, hnorm_w g, show supplyDensity (c := TC.Dat k) (2 * HP.m) g = d from rfl,
          inv_mul_cancel₀ hd_pos.ne']
      obtain ⟨hsum_n, _⟩ := supA_bad_mass_le_exp_of_le P S des p h₀ θ hp HP hc wn hwn (by norm_num : (40 : ℝ) ≤ 40)
      have hsc : ∀ r, ∑ ω, ‖LC.finalWith P (fun j =>
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j)) *
              supA_slots P S p h₀ θ HP.m j) (supInitVec HP.m (LC.basisInput S true) wn) ω‖ ^ 2 =
          d⁻¹ * ∑ ω, ‖rf g r ω‖ ^ 2 := fun r => by
        have hinit : supInitVec HP.m (LC.basisInput S true) wn =
            ((Real.sqrt d)⁻¹ : ℂ) • supInitVec HP.m (LC.basisInput S true) (w_vec g) := by
          funext x; dsimp only [supInitVec, wn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        have hhist_smul : ∀ n, supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) wn) r n =
            ((Real.sqrt d)⁻¹ : ℂ) • supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r n := fun n => by
          induction n with
          | zero =>
            funext ω; simp only [supA_recHist, LC.historyWith_zero, LC.initVec, hinit, Pi.smul_apply, smul_eq_mul]
            split_ifs
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            · simp
          | succ n ih =>
            by_cases hn : n < P.L
            · rw [supA_recHist, supA_recHist, LC.historyWith_succ P _ _ hn, LC.historyWith_succ P _ _ hn,
                show LC.historyWith P _ _ n = _ from ih, Matrix.mulVec_smul, Matrix.mulVec_smul]
            · rw [supA_recHist, supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn),
                LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih
        rw [LC.finalWith_def, show LC.historyWith P _ _ P.L = _ from hhist_smul P.L, Matrix.mulVec_smul]
        simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le, ← Finset.mul_sum]; rfl
      simp_rw [hsc, ← Finset.mul_sum] at hsum_n
      calc ∑ r, ∑ ω, ‖rf g r ω‖ ^ 2
          = d * (d⁻¹ * ∑ r, ∑ ω, ‖rf g r ω‖ ^ 2) := by rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        _ = d := by rw [hsum_n, mul_one]
  -- Continuity and integrability of `goodPart` (wait: bounded + tail proved below).
  have hgood_cont : Continuous goodPart := by
    have hM_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => 4 * (max (1 : ℝ) ‖supplyM g‖) ^ 2 :=
      continuous_const.mul ((continuous_const.max continuous_supplyM_uva.norm).pow 2)
    refine hM_cont.mul (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun ω _ => (Continuous.norm ?_).pow 2)
    have hLt_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        supA_liftSupRE (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk) P (transJRef P rL hrL des HP.a t r *
          LtRef P rL hrL des HP.a (normSupplyM g) t r) := by
      let ℛ := uvRefEnvRegs P.L k
      have hLt_c : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          LtRef P rL hrL des HP.a (normSupplyM g) t r := by
        unfold LtRef; dsimp only
        refine continuous_finsetSum _ fun s _ => ?_
        have hU_c : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            Ui des P.pattern HP.a s r (normSupplyM g) :=
          continuous_matrix fun u v => by
            simp only [Ui, calibU, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
            exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
              (continuous_finsetSum _ fun y _ =>
                continuous_const.mul ((continuous_apply_apply y x).comp continuous_normSupplyM_uva)).mul continuous_const)
        have hsm : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp (P.pattern s) 1) *
              (TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (TC.Addr.slotIn s) (Ui des P.pattern HP.a s r (normSupplyM g)) *
              EstSample (TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL) des P.pattern HP.a s t r) := by
          refine continuous_matrix fun p q => ?_
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum _ fun a _ =>
            (continuous_finsetSum _ fun b _ =>
              (continuous_finsetSum _ fun c _ => continuous_const.mul continuous_const).mul
                (by simp only [TC.Regs.op1_apply]
                    cases hlk : ((TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens (.slotIn s)).link b a with
                    | none => simp only [Option.elim_none]; exact continuous_const
                    | some xy =>
                      simp only [Option.elim_some]
                      exact (continuous_apply_apply xy.1 xy.2).comp hU_c)).mul continuous_const
        exact hsm.const_smul (2 : ℂ)
      refine continuous_matrix fun ω₁ ω₂ => ?_
      simp only [supA_liftSupRE, Matrix.of_apply]; split_ifs
      · simp only [Matrix.mul_apply]
        exact continuous_finsetSum _ fun q _ => continuous_const.mul ((continuous_apply_apply q _).comp hLt_c)
      · exact continuous_const
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun ω' _ =>
      ((continuous_apply_apply ω ω').comp hLt_cont).mul
        (continuous_finsetSum _ fun ω'' _ => continuous_const.mul ((continuous_apply ω'').comp (hrf_cont r)))
  -- Constants matching `ReserveDirCoupling` / `signed_reserve_norm_b` / `product_reserve_norm_tail`.
  let C_u : ℝ := 4⁻¹ * (2 / cs.lam + 1)
  let C_dr : ℝ := 1
  let C_r : ℝ := 24
  let C_mat : ℝ := 2 * (C_dr + 3) * (C_u + 1)
  let A : ℝ := 2 * C_mat
  let C_tail : ℝ := 11 + C_r + 2
  let T : ℝ := A * reserveU0 ^ 3 * HP.b
  have hCu1 : 1 ≤ C_u := by
    have : (160 : ℝ) ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    dsimp [C_u]; linarith [show 2 / cs.lam = 2 * (1 / cs.lam) by ring]
  have hA_pos : 0 < A := by dsimp [A, C_mat, C_dr]; linarith
  have hA_le : A ≤ 9 / cs.lam := by
    have h1 : 20 ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    have : A = 8 / cs.lam + 20 := by dsimp [A, C_mat, C_dr, C_u]; ring
    linarith [show 9 / cs.lam = 8 / cs.lam + 1 / cs.lam by ring]
  -- Split `goodPart` at `T` per `t ∈ Bset`.
  let Bset := Finset.univ.filter (fun t : Fin P.L => P.pattern t = true)
  let GoodR := Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
    TC.Lens.Lawful.empty hrL.fst
  have hper_t : ∀ t ∈ Bset,
      ∃ (ft : (TC.Dat k × TC.Dat k → ℂ) → ℝ),
        (∀ g, 0 ≤ ft g) ∧
        (∀ g, 4 * (max 1 ‖supplyM g‖) ^ 2 *
            ∑ r ∈ GoodR, (if r t = none then
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des HP.a t r *
                    LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
              else 0) ≤
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * T ^ 2 *
            ∑ r ∈ GoodR, (if r t = none then
              (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des HP.a t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
              else 0) +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ft g) ∧
        Integrable ft (cgaussPi (TC.Dat k × TC.Dat k)) ∧
        ∫ g, ft g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
          7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) :=
    fun t htB => derivU_h_per_t_le P S des HP hk hc hlam hp h₀ θ t (Finset.mem_filter.mp htB).2 hrf_cont hnorm_w hrf_mass
  -- Sum over B before discarding the restriction to good records.
  choose ft hft0 hft_pt hft_ig hft_int using fun t : Bset => hper_t t.1 t.2
  have hgood_le : ∀ g, goodPart g ≤
      4 * (150 : ℝ) ^ 2 * T ^ 2 * (11000 * HP.b / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g +
      4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ t : Bset, ft t g := fun g => by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Bset)) fun t _ => hft_pt t g
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hLHS_eq : goodPart g = 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ t : Bset,
        ∑ r ∈ GoodR, (if r t.1 = none then
          ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t.1 r *
              LtRef P rL hrL des HP.a (normSupplyM g) t.1 r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t.1 *ᵥ rf g r)) ω‖ ^ 2
          else 0) := by
      dsimp only [goodPart]
      calc 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ r ∈ GoodR,
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
          = 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ r ∈ GoodR, ∑ t : Fin P.L,
              if P.pattern t = true then (if r t = none then
                ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r *
                    LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 else 0) else 0 := by
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => by
              by_cases h1 : P.pattern t = true <;> by_cases h2 : r t = none <;> simp [h1, h2]
        _ = 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ t ∈ Bset, ∑ r ∈ GoodR,
              if r t = none then
                ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r *
                    LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 else 0 := by
            congr 1; rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => by
              by_cases ht : P.pattern t = true
              · simp [ht]
              · simp [ht]
        _ = _ := by rw [← Finset.sum_coe_sort Bset]
    rw [hLHS_eq]; refine hsum.trans (add_le_add ?_ (le_of_eq (Finset.mul_sum _ _ _).symm))
    -- Sum over all records before applying the second-box count estimate.
    have hJ : ∑ t : Bset, ∑ r ∈ GoodR, (if r t.1 = none then
            (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t.1 r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t.1 *ᵥ rf g r)) ω‖ ^ 2
            else 0) ≤
        (8 : ℝ)⁻¹ ^ 2 * (11000 * HP.b / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g := by
      rw [Finset.sum_comm]
      calc ∑ r ∈ GoodR, ∑ t : Bset, _
          = (8 : ℝ)⁻¹ ^ 2 * ∑ r ∈ GoodR, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            exact Finset.sum_bij (fun t _ => t.1)
              (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp t.2).2, (Finset.mem_filter.mp ht).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun t ht => ⟨⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩, rfl⟩)
              (fun _ _ => rfl)
        _ ≤ (8 : ℝ)⁻¹ ^ 2 * ((11000 * HP.b / cs.lam) * ∑ x, ‖w_vec g x‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            refine le_trans ?_ (Indefinite.LApp.Sampled.derivU_h_bounded_le P S des HP hk hc hlam hp h₀ θ (w_vec g))
            exact Finset.sum_le_univ_sum_of_nonneg fun _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = _ := by rw [hnorm_w g, mul_assoc]
    have hcalc := mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 4 * 8 ^ 2 * 150 ^ 2 * T ^ 2 by positivity)
    refine hcalc.trans_eq ?_; ring
  have hsd_ig : Integrable (supplyDensity (c := TC.Dat k) (2 * HP.m)) (cgaussPi (TC.Dat k × TC.Dat k)) := by
    have h := (supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m))
    have h1 : Integrable (fun _ : TC.Dat k × TC.Dat k → ℂ => (1 : ℝ)) (supplyMeasure (c := TC.Dat k) (2 * HP.m)) := integrable_const 1
    rw [h, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
        integrable_withDensity_iff_integrable_smul' (continuous_supplyDensity _).measurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [ENNReal.toReal_ofReal (supplyDensity_nonneg _ _)] using h1
  have hdom_ig : Integrable (fun g => 4 * (150 : ℝ) ^ 2 * T ^ 2 * (11000 * HP.b / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g +
      4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ t : Bset, ft t g) (cgaussPi (TC.Dat k × TC.Dat k)) :=
    (hsd_ig.const_mul _).add ((integrable_finsetSum _ fun t _ => hft_ig t).const_mul _)
  have hgood_ig : Integrable goodPart (cgaussPi (TC.Dat k × TC.Dat k)) :=
    hdom_ig.mono' hgood_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (by dsimp [goodPart]; positivity)]; exact hgood_le g)
  refine ⟨hgood_ig, ?_⟩
  have hsd_int : ∫ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g ∂cgaussPi (TC.Dat k × TC.Dat k) = 1 := by
    have h := supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m)
    have h1 : ∫ _ : TC.Dat k × TC.Dat k → ℂ, (1 : ℝ) ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) = 1 := by simp
    rw [h, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
        integral_withDensity_eq_integral_toReal_smul (continuous_supplyDensity _).measurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [ENNReal.toReal_ofReal (supplyDensity_nonneg _ _)] using h1
  have h4exp : (4 : ℝ) ^ k * Real.exp (-(5 * (2 : ℝ) ^ k)) ≤ 1 := by
    set x : ℝ := (2 : ℝ) ^ k
    have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
    have h4x : (4 : ℝ) ^ k = x ^ 2 := by dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4x, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 5 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hs
    nlinarith
  have hBcard : (Bset.card : ℝ) ≤ HP.b * (4 : ℝ) ^ k := by
    rw [← HP.hm]; exact_mod_cast hc.countB_le.trans HP.ℓ_le_m
  have hsum_ft : ∫ g, ∑ t : Bset, ft t g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
      7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b * HP.b ^ 2 := by
    rw [integral_finsetSum _ fun t _ => hft_ig t]
    calc ∑ t : Bset, ∫ g, ft t g ∂cgaussPi (TC.Dat k × TC.Dat k)
        ≤ ∑ _t : Bset, 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun t _ => hft_int t
      _ = (Bset.card : ℝ) * (7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (HP.b * (4 : ℝ) ^ k) * (7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k))) :=
          mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ = 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b * HP.b ^ 2 * ((4 : ℝ) ^ k * Real.exp (-(5 * (2 : ℝ) ^ k))) := by ring
      _ ≤ 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b * HP.b ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h4exp (by
            have := HP.b_pos.le; have := hA_pos.le
            dsimp only [C_tail, C_r, reserveU0]; positivity)
      _ = _ := mul_one _
  calc ∫ g, goodPart g ∂cgaussPi (TC.Dat k × TC.Dat k)
      ≤ ∫ g, (4 * (150 : ℝ) ^ 2 * T ^ 2 * (11000 * HP.b / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ t : Bset, ft t g) ∂cgaussPi (TC.Dat k × TC.Dat k) :=
        integral_mono hgood_ig hdom_ig hgood_le
    _ = 4 * (150 : ℝ) ^ 2 * T ^ 2 * (11000 * HP.b / cs.lam) * 1 +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∫ g, ∑ t : Bset, ft t g ∂cgaussPi (TC.Dat k × TC.Dat k) := by
        rw [integral_add (hsd_ig.const_mul _) ((integrable_finsetSum _ fun t _ => hft_ig t).const_mul _),
          integral_const_mul, integral_const_mul, hsd_int]
    _ ≤ 4 * (150 : ℝ) ^ 2 * ((9 / cs.lam) * reserveU0 ^ 3 * HP.b) ^ 2 * (11000 * HP.b / cs.lam) +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (7 * C_tail * reserveU0 ^ 6 * (9 / cs.lam) ^ 2 * HP.b * HP.b ^ 2) := by
        have hT_le : T ≤ (9 / cs.lam) * reserveU0 ^ 3 * HP.b := by
          dsimp [T]; gcongr
          · exact HP.b_pos.le
          · dsimp only [reserveU0]; positivity
        have hA2 : A ^ 2 ≤ (9 / cs.lam) ^ 2 := pow_le_pow_left₀ hA_pos.le hA_le 2
        refine add_le_add ?_ ?_
        · rw [mul_one]; gcongr
          · exact div_nonneg (mul_nonneg (by norm_num) HP.b_pos.le) cs.lam_pos.le
          · exact mul_nonneg (mul_nonneg hA_pos.le (by dsimp only [reserveU0]; positivity)) HP.b_pos.le
        · exact mul_le_mul_of_nonneg_left (hsum_ft.trans (by
            gcongr; exact HP.b_pos.le)) (by positivity)
    _ ≤ (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
        have hlam1 : 1 ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
        have hpos : 0 ≤ HP.b * HP.b ^ 2 / cs.lam ^ 3 :=
          div_nonneg (mul_nonneg HP.b_pos.le (sq_nonneg _)) (pow_nonneg cs.lam_pos.le 3)
        have hlam2 : 1 / cs.lam ^ 2 ≤ 1 / cs.lam ^ 3 := by
          rw [show 1 / cs.lam ^ 3 = (1 / cs.lam) * (1 / cs.lam ^ 2) by ring]
          exact le_mul_of_one_le_left (by positivity) hlam1
        calc 4 * (150 : ℝ) ^ 2 * ((9 / cs.lam) * reserveU0 ^ 3 * HP.b) ^ 2 * (11000 * HP.b / cs.lam) +
              4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (7 * C_tail * reserveU0 ^ 6 * (9 / cs.lam) ^ 2 * HP.b * HP.b ^ 2)
            = (4 * 150 ^ 2 * 9 ^ 2 * reserveU0 ^ 6 * 11000) * (HP.b * HP.b ^ 2 / cs.lam ^ 3) +
              (4 * 8 ^ 2 * 150 ^ 2 * 7 * C_tail * reserveU0 ^ 6 * 9 ^ 2) * (HP.b * HP.b ^ 2 * (1 / cs.lam ^ 2)) := by ring
          _ ≤ (4 * 150 ^ 2 * 9 ^ 2 * reserveU0 ^ 6 * 11000) * (HP.b * HP.b ^ 2 / cs.lam ^ 3) +
              (4 * 8 ^ 2 * 150 ^ 2 * 7 * C_tail * reserveU0 ^ 6 * 9 ^ 2) * (HP.b * HP.b ^ 2 * (1 / cs.lam ^ 3)) := by
              gcongr; exact mul_nonneg HP.b_pos.le (sq_nonneg _)
          _ = (4 * 150 ^ 2 * 9 ^ 2 * reserveU0 ^ 6 * 11000 + 4 * 8 ^ 2 * 150 ^ 2 * 7 * C_tail * reserveU0 ^ 6 * 9 ^ 2) *
                (HP.b * HP.b ^ 2 / cs.lam ^ 3) := by ring
          _ ≤ (10 : ℝ) ^ 30 * (HP.b * HP.b ^ 2 / cs.lam ^ 3) :=
              mul_le_mul_of_nonneg_right (by norm_num [reserveU0, C_tail, C_r]) hpos
          _ = (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by ring

end DerivUHSqLe

end LAppDerivUVAAux

end DerivU

end

end Indefinite.LApp.Sampled
