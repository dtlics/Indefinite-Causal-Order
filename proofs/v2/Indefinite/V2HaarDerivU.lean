import Indefinite.V2HaarUIntegral
import Indefinite.V2HaarUGood
import Indefinite.V2HaarUChainBad
import Indefinite.V2HaarUStep

/-!
# Squared U derivative of the sampled order test

Both input lists use the coefficient `HP.a = cs.lam / (HP.b * 2^k)`.
The two filters in `transJRef` and `LtRef` are evaluated on the common record.
The second-box term is bounded after summing over all measurement records.
This yields `O(b³)` for the squared norm under the manuscript's common budget.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp.Sampled
open Indefinite.LApp.LAppDerivUVAAux
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
set_option maxHeartbeats 4000000 in
private theorem derivU_h_per_θ_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k) :
    ∫ U, ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k) ≤
      (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩

  classical
  obtain ⟨L₀, _, hL₀_w, hL₀_U⟩ := exists_supHist_supplyMaps P S p false h₀ θ
    (show countSide P false ≤ HP.m from hc.countA_le) (LC.basisInput S true) P.L le_rfl
  have h1 := Indefinite.LApp.Sampled.LAppDerivUVAAux.derivU_h_step1_le P S des HP hc h₀ θ L₀
    (fun U => by simpa only [if_pos rfl] using hL₀_U U)
  refine h1.trans ?_
  let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
    ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
  let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
    LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
  let rL := uvRefDataLens k
  let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
  let badPart (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
    4 * (max 1 ‖supplyM g‖) ^ 2 *
      ((8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
        Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * supplyDensity (c := TC.Dat k) (2 * HP.m) g)
  let goodPart (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
    4 * (max 1 ‖supplyM g‖) ^ 2 *
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des HP.a t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
  have hpt : ∀ g,
      ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P (derivUMap P des HP.a HP.a (supplyM g)) *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec g) y‖ ^ 2 ≤
      badPart g + goodPart g := fun g => by
    have h23 := Indefinite.LApp.Sampled.LAppDerivUVAAux.derivU_h_step23_le P S des HP hc hp h₀ θ L₀ hL₀_w g
    have hsplit : ∑ r : SampleSeq P.L des,
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des HP.a t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 =
        (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des HP.a t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2) +
        (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des HP.a t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
        (fun r => ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
            (transJRef P rL hrL des HP.a t r *
              LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2)).symm.trans (add_comm _ _)
    refine h23.trans ?_
    rw [hsplit, mul_add]
    refine add_le_add ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (Indefinite.LApp.Sampled.LAppDerivUVAAux.derivU_h_bad_le P S des HP hk hc hlam hp h₀ θ g) (by positivity)
  have hbad_int : ∫ g, badPart g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
      (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
    have hβb : HP.β ≤ HP.b := by
      have h1 : (HP.ℓ : ℝ) ≤ (HP.m : ℝ) := by exact_mod_cast HP.ℓ_le_m
      rw [HP.hℓ, HP.hm] at h1
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hsd2 := supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m)
    have hM_sq : Integrable (fun g => (max 1 ‖supplyM g‖) ^ 2) (supplyMeasure (c := TC.Dat k) (2 * HP.m)) := by
      refine ((integrable_const (1 : ℝ)).add (integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.m) 2)).mono'
        ((continuous_const.max continuous_norm_supplyM).pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          by_cases h1 : ‖supplyM g‖ ≤ 1
          · rw [max_eq_left h1]; nlinarith [sq_nonneg ‖supplyM g‖]
          · rw [max_eq_right (le_of_not_ge h1)]; linarith)
    have hM_le : ∫ g, (max 1 ‖supplyM g‖) ^ 2 ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) ≤ 1 + 72000 * HP.b := by
      have hdom := integral_mono hM_sq
        ((integrable_const (1 : ℝ)).add (integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.m) 2))
        (fun g => by
          dsimp only [Pi.add_apply]
          by_cases h1 : ‖supplyM g‖ ≤ 1
          · rw [max_eq_left h1]; nlinarith [sq_nonneg ‖supplyM g‖]
          · rw [max_eq_right (le_of_not_ge h1)]; linarith)
      simp_rw [Pi.add_apply] at hdom
      rw [integral_add (integrable_const _) (integrable_norm_supplyM_pow _ 2)] at hdom
      have hm2 : (2 * HP.m : ℝ) = (2 * HP.b) * (Fintype.card (TC.Dat k) : ℝ) ^ 2 := by
        have hcard : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
          have : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
          rw [this]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hcard, HP.hm]; ring
      have hsq_M := integral_sq_supplyM_le (c := TC.Dat k) (m := HP.m)
        (by have hcard : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
              have : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
              rw [this]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have : (Fintype.card (TC.Dat k) : ℝ) ^ 2 ≤ (HP.m : ℝ) := by
              rw [hcard, HP.hm]; nlinarith [HP.one_le_b, (show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity)]
            exact_mod_cast this)
      have h1 : ∫ _ : TC.Dat k × TC.Dat k → ℂ, (1 : ℝ) ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) = 1 := by simp
      rw [h1] at hdom
      calc _ ≤ 1 + 72000 * ((HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2) := hdom.trans (add_le_add le_rfl hsq_M)
        _ = 1 + 72000 * HP.b := by
            have hcard : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
              have : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
              rw [this]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [hcard, HP.hm]; field_simp [(by positivity : (0 : ℝ) < (4 : ℝ) ^ k).ne']
    have heq_int : ∫ g, (max 1 ‖supplyM g‖) ^ 2 * supplyDensity (c := TC.Dat k) (2 * HP.m) g ∂cgaussPi (TC.Dat k × TC.Dat k) =
        ∫ g, (max 1 ‖supplyM g‖) ^ 2 ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) := by
      rw [hsd2, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
            fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
          integral_withDensity_eq_integral_toReal_smul
            (continuous_supplyDensity _).measurable.ennreal_ofReal
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (supplyDensity_nonneg _ g), smul_eq_mul, mul_comm]
    calc ∫ g, badPart g ∂cgaussPi (TC.Dat k × TC.Dat k)
        = (4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) *
            ∫ g, (max 1 ‖supplyM g‖) ^ 2 * supplyDensity (c := TC.Dat k) (2 * HP.m) g ∂cgaussPi (TC.Dat k × TC.Dat k) := by
          rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp [badPart]; ring)
      _ ≤ (4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) *
            (1 + 72000 * HP.b) := by rw [heq_int]; exact mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ ≤ (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) :=
          (Indefinite.LApp.LAppDerivUVAAux.derivU_h_bad_const_le P HP hk hc hlam).trans (by
            have hΛ := cs.lam_pos
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβb (sq_nonneg _)) (by positivity))
  obtain ⟨hgood_ig, hgood_int⟩ := Indefinite.LApp.Sampled.LAppDerivUVAAux.derivU_h_good_and_tail_le P S des HP hk hc hlam hp h₀ θ
  have hbad_ig : Integrable badPart (cgaussPi (TC.Dat k × TC.Dat k)) := by
    have hsd2 := supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m)
    have hM_sq : Integrable (fun g => (max 1 ‖supplyM g‖) ^ 2) (supplyMeasure (c := TC.Dat k) (2 * HP.m)) := by
      refine ((integrable_const (1 : ℝ)).add (integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.m) 2)).mono'
        ((continuous_const.max continuous_norm_supplyM).pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          by_cases h1 : ‖supplyM g‖ ≤ 1
          · rw [max_eq_left h1]; nlinarith [sq_nonneg ‖supplyM g‖]
          · rw [max_eq_right (le_of_not_ge h1)]; linarith)
    rw [hsd2, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
        integrable_withDensity_iff_integrable_smul'
          (continuous_supplyDensity _).measurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hM_sq
    have hM_sd : Integrable (fun g => (max 1 ‖supplyM g‖) ^ 2 * supplyDensity (c := TC.Dat k) (2 * HP.m) g)
        (cgaussPi (TC.Dat k × TC.Dat k)) :=
      hM_sq.congr (Filter.Eventually.of_forall fun g => by
        dsimp only
        rw [ENNReal.toReal_ofReal (supplyDensity_nonneg _ g), smul_eq_mul, mul_comm])
    exact (hM_sd.const_mul (4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
      Real.exp (-(1 / 16 : ℝ) * 40 * HP.b))).congr (Filter.Eventually.of_forall fun g => by
        dsimp [badPart]; ring)
  have hL_ig : Integrable (fun g => ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P (derivUMap P des HP.a HP.a (supplyM g)) *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec g) y‖ ^ 2)
      (cgaussPi (TC.Dat k × TC.Dat k)) := by
    have hw_cont : Continuous w_vec := continuous_pi fun x => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_finsetSum _ fun z _ =>
        continuous_const.mul ((continuous_finsetProd _ fun j _ => (continuous_apply j).pow _).div_const _))
    have hd_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        derivUMap P des HP.a HP.a (supplyM g) :=
      (LinearMap.continuous_of_finiteDimensional (derivUMap P des HP.a HP.a)).comp
        LAppDerivUVAAux.continuous_supplyM_uva
    have hL_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        ∑ y, ‖(supplyIso (fun c_cnt =>
          LC.lift P (derivUMap P des HP.a HP.a (supplyM g)) *
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec g) y‖ ^ 2 := by
      refine continuous_finsetSum _ fun y _ => (Continuous.norm ?_).pow 2
      simp only [Matrix.mulVec, dotProduct, supplyIso, supplyIsoSector, Matrix.of_apply]
      refine continuous_finsetSum _ fun w _ => ?_
      split_ifs
      · refine Continuous.mul ?_ ((continuous_apply w).comp hw_cont)
        simp only [Matrix.mul_apply]
        refine continuous_finsetSum _ fun z _ => ?_
        have hlift : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            LC.lift P (derivUMap P des HP.a HP.a (supplyM g)) y.2.1 z := by
          simp only [LC.lift_apply]; split_ifs
          · exact (continuous_apply_apply _ _).comp hd_cont
          · exact continuous_const
        exact hlift.mul continuous_const
      · simpa only [zero_mul] using (continuous_const : Continuous fun _ : TC.Dat k × TC.Dat k → ℂ => (0 : ℂ))
    exact (hbad_ig.add hgood_ig).mono' hL_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact hpt g)
  calc ∫ g, _ ∂cgaussPi (TC.Dat k × TC.Dat k)
      ≤ ∫ g, (badPart g + goodPart g) ∂cgaussPi (TC.Dat k × TC.Dat k) := integral_mono hL_ig (hbad_ig.add hgood_ig) hpt
    _ = ∫ g, badPart g ∂cgaussPi (TC.Dat k × TC.Dat k) + ∫ g, goodPart g ∂cgaussPi (TC.Dat k × TC.Dat k) :=
        integral_add hbad_ig hgood_ig
    _ ≤ (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) + (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) :=
        add_le_add hbad_int hgood_int
    _ ≤ (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by
        have hpos : 0 ≤ HP.b * HP.b ^ 2 / cs.lam ^ 3 :=
          div_nonneg (mul_nonneg HP.b_pos.le (sq_nonneg _)) (pow_nonneg cs.lam_pos.le 3)
        have hnum : (10 : ℝ) ^ 20 + (10 : ℝ) ^ 30 ≤ (10 : ℝ) ^ 31 := by norm_num
        calc (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) + (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)
            = ((10 : ℝ) ^ 20 + (10 : ℝ) ^ 30) * (HP.b * HP.b ^ 2 / cs.lam ^ 3) := by ring
          _ ≤ (10 : ℝ) ^ 31 * (HP.b * HP.b ^ 2 / cs.lam ^ 3) := mul_le_mul_of_nonneg_right hnum hpos
          _ = (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) := by ring

/-- Squared derivative bound for one of the two U gates. -/
theorem derivU_h_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) :
    ∫ θ, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a HP.a H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.insAt P i
                  (LC.slotOp P (LC.Ref k)
                    ((((Complex.I * (LC.flowSign h₀ : ℂ)) •
                        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
                        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) :=
  derivU_h_sq_le_of_gate P S des HP (derivU_h_per_θ_le P S des HP hk hc hlam hp) h₀

/-- **Squared `L²` bound for `𝒟_U v_second`**:
`‖𝒟_U v_second‖₂² ≤ (10³² / λ³) (b³)`. -/
theorem derivU_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 32 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) :=
  derivU_sq_le_of_gate P S des HP (derivU_h_per_θ_le P S des HP hk hc hlam hp)

/-- **`derivU_le`**:
`‖𝒟_U v_second‖₂ ≤ (10¹⁶ / λ²) (b √b)`. Matches `LC.WeightData.DU` and `LC.L2 (LC.haar2 k)`
definitionally. -/
theorem derivU_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ θ, ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * (HP.b * Real.sqrt HP.b) := by
  refine (Real.sqrt_le_sqrt (derivU_sq_le P S des HP hk hc hlam hp)).trans ?_
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hlam1 : cs.lam ≤ 1 := by linarith
  have hb0 : 0 ≤ HP.b := HP.b_pos.le
  have hpow : (10 : ℝ) ^ 32 / cs.lam ^ 3 * (HP.b * HP.b ^ 2) ≤
      ((10 : ℝ) ^ 16 / cs.lam ^ 2 * (HP.b * Real.sqrt HP.b)) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hb0]
    have h1 : (10 : ℝ) ^ 32 = ((10 : ℝ) ^ 16) ^ 2 := by norm_num
    rw [h1]
    have h2 : 1 / cs.lam ^ 3 ≤ 1 / (cs.lam ^ 2) ^ 2 := by
      have hp3 : 0 < cs.lam ^ 3 := pow_pos hlam0 3
      have hp4 : 0 < (cs.lam ^ 2) ^ 2 := pow_pos (pow_pos hlam0 2) 2
      rw [div_le_div_iff₀ hp3 hp4]
      nlinarith [pow_nonneg hlam0.le 3]
    calc ((10 : ℝ) ^ 16) ^ 2 / cs.lam ^ 3 * (HP.b * HP.b ^ 2)
        = ((10 : ℝ) ^ 16) ^ 2 * (HP.b ^ 2 * HP.b) * (1 / cs.lam ^ 3) := by ring
      _ ≤ ((10 : ℝ) ^ 16) ^ 2 * (HP.b ^ 2 * HP.b) * (1 / (cs.lam ^ 2) ^ 2) := by
          gcongr
      _ = ((10 : ℝ) ^ 16) ^ 2 / (cs.lam ^ 2) ^ 2 * (HP.b ^ 2 * HP.b) := by ring
  exact (Real.sqrt_le_sqrt hpow).trans_eq (Real.sqrt_sq (by positivity))


/-- The equal-budget form, in the notation used for a pair of budgets. -/
theorem derivU_le_equal (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (hβ : HP.β = HP.b) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ θ, ∑ ω, ‖derivDU P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * (HP.b * Real.sqrt HP.β) := by
  rw [hβ]
  exact derivU_le P S des HP hk hc hlam hp

end DerivU

end

end Indefinite.LApp.Sampled
