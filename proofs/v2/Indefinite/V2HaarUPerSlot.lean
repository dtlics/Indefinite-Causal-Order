import Indefinite.LAppDerivUTail
import Indefinite.V2HaarUChainCommute
import Indefinite.V2HaarUChainGauss

/-! # A single B slot in the U derivative

The signed reserve bound applies after conditioning the measurement record and
commuting the sampled B input map past the earlier signed A slots.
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
/-- Decomposition and integrable tail bound for one B slot on the good event. -/
theorem derivU_h_per_t_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (t : Fin P.L) (ht : P.pattern t = true) :
    let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
      ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
        (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let GoodR := Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
    let C_u : ℝ := 4⁻¹ * (2 / cs.lam + 1)
    let C_dr : ℝ := 1
    let C_r : ℝ := 24
    let C_mat : ℝ := 2 * (C_dr + 3) * (C_u + 1)
    let A : ℝ := 2 * C_mat
    let C_tail : ℝ := 11 + C_r + 2
    let T : ℝ := A * reserveU0 ^ 3 * HP.b
    (∀ r : SampleSeq P.L des, Continuous fun g => rf g r) →
    (∀ g, ∑ x, ‖w_vec g x‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
    (∀ g, ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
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
        7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) := by
  classical
  intro w_vec rf rL hrL GoodR C_u C_dr C_r C_mat A C_tail T hrf_cont hnorm_w hrf_mass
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
  have hCu1 : 1 ≤ C_u := by
    have : (160 : ℝ) ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    dsimp [C_u]; linarith [show 2 / cs.lam = 2 * (1 / cs.lam) by ring]
  have hA_pos : 0 < A := by dsimp [A, C_mat, C_dr]; linarith
  have hA_le : A ≤ 9 / cs.lam := by
    have h1 : 20 ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    have : A = 8 / cs.lam + 20 := by dsimp [A, C_mat, C_dr, C_u]; ring
    linarith [show 9 / cs.lam = 8 / cs.lam + 1 / cs.lam by ring]
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
    TC.Lens.Lawful.empty hrL.fst
  let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
  have hmask : ∀ s, mask s = true → P.pattern s = false := fun s hs => by
    simp only [mask, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
  let S_t := {q : SampleSeq P.L des × (Fin P.L → SignedLRec des) //
    q.1 ∈ Good des P.pattern HP.T₀ 40 ∧ q.1 t = none ∧
    (fun j => (q.2 j).sample) = q.1 ∧
    ∀ s : Fin P.L, mask s = false → ∀ b f, q.2 s ≠ .survive b f}
  let C_t (r : SampleSeq P.L des) : CMatrix (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
    (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
      ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
  -- Apply the reserve law to each signed sample.
  choose Zs fZ dZ αs fα ξs dw dt hdw0 hdw_le hdw_cont hdt_cont hdt_eq hpair_bd hdw_int hdt_int hξ_le hcw_le using
    fun s : S_t => Indefinite.LApp.Sampled.LAppDerivUVAAux.supA_signedL_pair_to_gaussNu2 P S des HP hk hc hlam t ht s.1.1 s.1.2 s.2.2.2.2 (rf · s.1.1) (hrf_cont s.1.1)
  letI : ∀ s : S_t, Fintype (Zs s) := fZ
  letI : ∀ s : S_t, DecidableEq (Zs s) := dZ
  letI : ∀ s : S_t, Fintype (αs s) := fα
  -- Note: `ft g` is the tail integral of `max 1 ‖supplyM g‖² * ‖gaussDiff‖² * dt` over `{Y > T}`.
  let μP2 := (cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))
  let Yval (g : TC.Dat k × TC.Dat k → ℂ) (p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) : ℝ :=
    max 1 ‖supplyM g‖ * ‖gaussDiff p.1 p.2‖
  let ft (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
    ∑ s : S_t, ∫ p in {p | T < Yval g p}, Yval g p ^ 2 * dt s g p ∂μP2
  have hft_bound := derivU_h_ft_tail_bound P S des HP hk hc hlam hp h₀ θ t ht hnorm_w hrf_mass
    Zs αs ξs dw dt hdw0 hdw_le hdt_cont hdt_eq hdt_int hξ_le hcw_le
  -- Assemble bounded + tail bounds for `ft`!
  refine ⟨ft, fun g => Finset.sum_nonneg fun s _ => setIntegral_nonneg
      (measurableSet_lt measurable_const (measurable_const.mul continuous_gaussDiff_norm.measurable))
      fun p _ => mul_nonneg (sq_nonneg _) ((hdw0 s g p).trans (hdw_le s g p)),
    ?_, ?_, ?_⟩
  · intro g
    have hLHS_le := Indefinite.LApp.Sampled.LAppDerivUVAAux.derivU_h_per_t_LHS_le P S des HP hk hc hlam hp h₀ θ t ht g dw hpair_bd
    have hint_dt_sq : ∀ (s : S_t), Integrable (fun p => Yval g p ^ 2 * dt s g p) μP2 := fun s => by
      have hsum_eq : (fun p => Yval g p ^ 2 * dt s g p) = fun p =>
          max 1 ‖supplyM g‖ ^ 2 * ∑ a : αs s, ∑ z : Zs s,
            ‖gaussDiff p.1 p.2‖ ^ 2 * ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card p.1 p.2 *ᵥ ξs s g a) z‖ ^ 2 := by
        funext p; rw [hdt_eq s g p]; dsimp only [Yval]; rw [mul_pow, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [hsum_eq]; refine (integrable_finsetSum _ fun a _ => ?_).const_mul _
      have hi := LAppSignedLAAux.integrable_gaussT2_integrand
        (LAppSignedLAAux.gaussT2Integrable_smul_const
          (gaussTs2Integrable_norm_gaussDiff_sq (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card)
          (1 : Matrix (Zs s) (Zs s) ℂ)) (ξs s g a) (ξs s g a)
      refine (LAppSignedLAAux.integrable_complex_re' hi).congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, LAppSignedLAAux.re_star_dotProduct_self', Finset.mul_sum]; rfl
    have hint_dw_sq : ∀ (s : S_t), Integrable (fun p => Yval g p ^ 2 * dw s g p) μP2 := fun s =>
      (hint_dt_sq s).mono'
        ((((continuous_const.max (continuous_const : Continuous fun _ => ‖supplyM g‖)).mul
          continuous_gaussDiff_norm).pow 2).mul ((hdw_cont s).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hdw0 s g p))]
          exact mul_le_mul_of_nonneg_left (hdw_le s g p) (sq_nonneg _))
    have hint_dw : ∀ (s : S_t), Integrable (fun p => dw s g p) μP2 := fun s =>
      (integrable_finsetSum _ fun a _ =>
        integrable_normSq_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card (ξs s g a)).mono'
        ((hdw_cont s).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (hdw0 s g p)]; exact (hdw_le s g p).trans_eq (hdt_eq s g p))
    have hsplit_p : ∀ s : S_t,
        max 1 ‖supplyM g‖ ^ 2 * ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 ≤
          T ^ 2 * ∑ ω, ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 +
          ∫ p in {p | T < Yval g p}, Yval g p ^ 2 * dt s g p ∂μP2 := fun s => by
      have hY_eq : ∀ p, max 1 ‖supplyM g‖ ^ 2 * (‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p) = Yval g p ^ 2 * dw s g p :=
        fun p => by dsimp [Yval]; ring
      rw [← integral_const_mul]; simp_rw [hY_eq]
      have hmeas : MeasurableSet {p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) | T < Yval g p} :=
        measurableSet_lt measurable_const (measurable_const.mul continuous_gaussDiff_norm.measurable)
      have hsplit := integral_add_compl hmeas (hint_dw_sq s)
      rw [← hsplit, add_comm]
      refine add_le_add ?_ ?_
      · calc ∫ p in {p | T < Yval g p}ᶜ, Yval g p ^ 2 * dw s g p ∂μP2
            ≤ ∫ p in {p | T < Yval g p}ᶜ, T ^ 2 * dw s g p ∂μP2 :=
              setIntegral_mono_on (hint_dw_sq s).integrableOn ((hint_dw s).const_mul _).integrableOn hmeas.compl fun p hp =>
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [Yval]; positivity) (not_lt.mp (by simpa using hp)) 2) (hdw0 s g p)
          _ ≤ ∫ p, T ^ 2 * dw s g p ∂μP2 :=
              setIntegral_le_integral ((hint_dw s).const_mul _) (Filter.Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hdw0 s g p))
          _ = T ^ 2 * ∫ p, dw s g p ∂μP2 := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdw_int s g) (sq_nonneg _)
      · exact setIntegral_mono_on (hint_dw_sq s).integrableOn (hint_dt_sq s).integrableOn hmeas fun p _ =>
          mul_le_mul_of_nonneg_left (hdw_le s g p) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hLHS_le (by positivity)).trans ?_
    calc 4 * (max 1 ‖supplyM g‖) ^ 2 * ((8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ s : S_t, ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2)
        = 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ s : S_t, max 1 ‖supplyM g‖ ^ 2 * ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (T ^ 2 * ∑ s : S_t, ∑ ω,
            ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 + ft g) := by
          gcongr; rw [Finset.mul_sum, show ft g = ∑ s : S_t, ∫ p in {p | T < Yval g p}, Yval g p ^ 2 * dt s g p ∂μP2 from rfl, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun s _ => hsplit_p s
      _ = 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * T ^ 2 * ∑ s : S_t, ∑ ω,
            ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ft g := by ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hC_sub : ∀ s : S_t, ∑ ω, ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 ≤
              ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ (C_t s.1.1 *ᵥ rf g s.1.1)) ω‖ ^ 2 := fun s =>
            le_of_eq (Finset.sum_congr rfl fun ω _ => by
              refine congrArg (fun v : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ => ‖v ω‖ ^ 2) ?_
              rw [Matrix.mulVec_mulVec, (Indefinite.LApp.Sampled.LAppDerivUVAAux.commute_Ct_signedLOut_uva P des HP t ht g s.1.1 s.1.2 s.2.2.2.2).eq, ← Matrix.mulVec_mulVec])
          calc ∑ s : S_t, ∑ ω, ‖(C_t s.1.1 *ᵥ (signedLOut P _ des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2
              ≤ ∑ s : S_t, ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask s.1.2 *ᵥ (C_t s.1.1 *ᵥ rf g s.1.1)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun s _ => hC_sub s
            _ ≤ ∑ r ∈ GoodR, if r t = none then ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
                  ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask rs *ᵥ (C_t r *ᵥ rf g r)) ω‖ ^ 2 else 0 := by
                rw [← Finset.sum_filter]
                have hreindex : ∑ s : S_t, ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask s.1.2 *ᵥ (C_t s.1.1 *ᵥ rf g s.1.1)) ω‖ ^ 2 =
                    ∑ r ∈ GoodR.filter (fun r => r t = none),
                      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des =>
                        (fun j => (rs j).sample) = r ∧ ∀ s', mask s' = false → ∀ b f, rs s' ≠ .survive b f),
                        ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask rs *ᵥ (C_t r *ᵥ rf g r)) ω‖ ^ 2 := by
                  symm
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
                rw [hreindex]
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (fun rs hrs => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrs).2.1⟩)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∑ r ∈ GoodR, if r t = none then ∑ ω, ‖(C_t r *ᵥ rf g r) ω‖ ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun r _ => by
                  split_ifs
                  · exact sum_normSq_signedLOut_fiber _ _ des HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd
                      (normSupplyM_isHermitian g) (norm_normSupplyM_le_one g) mask r (C_t r *ᵥ rf g r)
                  · rfl
            _ = ∑ r ∈ GoodR, if r t = none then (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des HP.a t r) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun r _ => by
                  split_ifs
                  · simp only [C_t, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun ω _ => by simp [Pi.smul_apply, mul_pow]
                  · rfl
  · exact hft_bound.1
  · exact hft_bound.2


end DerivUHSqLe

end LAppDerivUVAAux

end DerivU

end

end Indefinite.LApp.Sampled
