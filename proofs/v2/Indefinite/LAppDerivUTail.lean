import Indefinite.LAppDerivUDrift
import Indefinite.LAppDerivUCommute
import Indefinite.LAppDerivUCoupling

/-! # The directional reserve coupling and its integrated tail bound -/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}
open Classical in
set_option maxHeartbeats 1000000 in
/-- Add the reserve excess over a set of at most m active slots. The other
prefix densities vanish, so they contribute no excess even on zero-mass records. -/
theorem reserveExcessNorm_masked_lintegral_le
    {c : Type} [Fintype c] [DecidableEq c] [Nonempty c]
    {L m : ℕ} {Rec : Fin L → Type} [∀ i, Fintype (Rec i)]
    {u : ℝ} (hm : Fintype.card c ^ 2 ≤ m) (hu : genU0 ≤ u)
    (P : (c × c → ℂ) → Records L Rec) (s : Finset (Fin L)) (hs : s.card ≤ m)
    (w : (i : Fin L) → (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ)
    (hw0 : ∀ i g pr h, 0 ≤ w i g pr h)
    (hwm : ∀ i pr, Measurable fun gh : (c × c → ℂ) × (c × c → ℂ) => w i gh.1 pr gh.2)
    (hP : ∀ r, Measurable fun g => (P g).mass r)
    (hoff : ∀ i, i ∉ s → ∀ g pr h, w i g pr h = 0)
    (hon : ∀ i, i ∈ s → ∀ g h, ∑ pr, w i g pr h ≤ reserveDensitySupply (c := c) m g h) :
    ∫⁻ g, ENNReal.ofReal ((P g).expect (fun r => ∑ i, reserveExcessNorm m u P i (w i) g r))
      ∂supplyMeasure (c := c) (2 * m) ≤
    ENNReal.ofReal (24 * ((m : ℝ) / Fintype.card c) * Real.exp (-(u * Fintype.card c / 12))) := by
  let E (i : Fin L) (g : c × c → ℂ) := (P g).expect (reserveExcessNorm m u P i (w i) g)
  have hE (i : Fin L) (g : c × c → ℂ) : 0 ≤ E i g :=
    (P g).expect_nonneg fun r => reserveExcessNorm_nonneg m u P i (hw0 i) g r
  have hEm (i : Fin L) : Measurable (E i) := by
    unfold E Records.expect
    exact Finset.measurable_sum _ fun r _ =>
      (hP r).mul (measurable_reserveExcessNorm m u P i (hwm i) hP r)
  calc
    _ = ∫⁻ g, ∑ i ∈ s, ENNReal.ofReal (E i g) ∂supplyMeasure (c := c) (2 * m) := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have he : (P g).expect (fun r => ∑ i, reserveExcessNorm m u P i (w i) g r) =
          ∑ i, E i g := by
        simp only [E, Records.expect, Finset.mul_sum]
        exact Finset.sum_comm
      change ENNReal.ofReal ((P g).expect (fun r => ∑ i, reserveExcessNorm m u P i (w i) g r)) =
        ∑ i ∈ s, ENNReal.ofReal (E i g)
      rw [he, ENNReal.ofReal_sum_of_nonneg (fun i _ => hE i g)]
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
      simp [E, Records.expect, reserveExcessNorm, hoff i hi]
    _ = ∑ i ∈ s, ∫⁻ g, ENNReal.ofReal (E i g) ∂supplyMeasure (c := c) (2 * m) :=
      lintegral_finsetSum _ fun i _ => (hEm i).ennreal_ofReal
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12))) :=
      Finset.sum_le_sum fun i hi => reserve_excess_lintegral_le hm hu P i (hw0 i) (hon i hi) (hwm i) hP
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        _ ≤ (m : ℝ) * ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
        _ = _ := by ring

open Classical in
set_option maxHeartbeats 16000000 in
/-- Measure-theoretic tail bound for `ft` in `derivU_h_per_t_le`. -/
theorem derivU_h_ft_tail_bound (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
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
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
      TC.Lens.Lawful.empty hrL.fst
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    let S_t := {q : SampleSeq P.L des × (Fin P.L → SignedLRec des) //
      q.1 ∈ Good des P.pattern HP.T₀ 40 ∧ q.1 t = none ∧
      (fun j => (q.2 j).sample) = q.1 ∧
      ∀ s : Fin P.L, mask s = false → ∀ b f, q.2 s ≠ .survive b f}
    let C_u : ℝ := 4⁻¹ * (2 / cs.lam + 1)
    let C_dr : ℝ := 1
    let C_r : ℝ := 24
    let C_mat : ℝ := 2 * (C_dr + 3) * (C_u + 1)
    let A : ℝ := 2 * C_mat
    let C_tail : ℝ := 11 + C_r + 2
    let T : ℝ := A * reserveU0 ^ 3 * HP.b
    let μP2 := (cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))
    let Yval (g : TC.Dat k × TC.Dat k → ℂ) (q : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) : ℝ :=
      max 1 ‖supplyM g‖ * ‖gaussDiff q.1 q.2‖
    (∀ g, ∑ x, ‖w_vec g x‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
    (∀ g, ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
    ∀ (Zs : S_t → Type) [∀ s, Fintype (Zs s)] [∀ s, DecidableEq (Zs s)]
      (αs : S_t → Type) [∀ s, Fintype (αs s)]
      (ξs : (s : S_t) → (TC.Dat k × TC.Dat k → ℂ) → αs s →
        Zs s × TensorPowerProfile (TC.Dat k × TC.Dat k) (signedLPosAddrs s.1.2).card ×
          TensorPowerProfile (TC.Dat k × TC.Dat k) (signedLNegAddrs s.1.2).card → ℂ)
      (dw dt : S_t → (TC.Dat k × TC.Dat k → ℂ) →
        (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) → ℝ),
      (∀ s g q, 0 ≤ dw s g q) →
      (∀ s g q, dw s g q ≤ dt s g q) →
      (∀ s, Continuous fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) => dt s gp.1 gp.2) →
      (∀ s g q, dt s g q = ∑ a : αs s, ∑ z : Zs s,
        ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card q.1 q.2 *ᵥ ξs s g a) z‖ ^ 2) →
      (∀ s g, ∫ q, dt s g q ∂μP2 = ∑ a : αs s, ∑ i, ‖ξs s g a i‖ ^ 2) →
      (∀ s g, ∑ a : αs s, ∑ i, ‖ξs s g a i‖ ^ 2 ≤
        ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ω‖ ^ 2) →
      (∀ s g (w : TC.Dat k → ℂ), star w ⬝ᵥ w = 1 → ∀ K₁ K₂ : ℕ,
        ∑ a : αs s, res_countWeight2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card w K₁ K₂ (ξs s g a) ≤
          (star (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ⬝ᵥ
            ((regCountProj ℛ_s (signedLPosAddrs s.1.2) w K₁ * regCountProj ℛ_s (signedLNegAddrs s.1.2) w K₂) *ᵥ
              (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1))).re) →
      let ft (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
        ∑ s : S_t, ∫ q in {q | T < Yval g q}, Yval g q ^ 2 * dt s g q ∂μP2
      Integrable ft (cgaussPi (TC.Dat k × TC.Dat k)) ∧
      ∫ g, ft g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
        7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) := by
  classical
  intro w_vec rf rL hrL ℛ_s mask S_t C_u C_dr C_r C_mat A C_tail T μP2 Yval
    hnorm_w hrf_mass Zs _ _ αs _ ξs dw dt hdw0 hdw_le hdt_cont hdt_eq hdt_int hξ_le hcw_le ft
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
  have hmask : ∀ s, mask s = true → P.pattern s = false := fun s hs => by
    simp only [mask, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
  -- Build the joint probability measure `μ_t` on `Ω_t := Option S_t × (c×c→ℂ) × ((c×c→ℂ)×(c×c→ℂ))`.
  let Ω_t := Option S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ))
  let sum_dt (g : TC.Dat k × TC.Dat k → ℂ) : ℝ := ∑ s : S_t, ∫ p, dt s g p ∂μP2
  have hsum_dt_le : ∀ g, sum_dt g ≤ supplyDensity (c := TC.Dat k) (2 * HP.m) g := fun g => by
    calc sum_dt g
        ≤ ∑ s : S_t, ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ω‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => (hdt_int s g).trans_le (hξ_le s g)
      _ ≤ ∑ r : SampleSeq P.L des,
            ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
              ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs *ᵥ rf g r) ω‖ ^ 2 := by
          let emb : S_t → (r : SampleSeq P.L des) × {rs : Fin P.L → SignedLRec des // (fun j => (rs j).sample) = r} :=
            fun s => ⟨s.1.1, ⟨s.1.2, s.2.2.2.1⟩⟩
          have hinj : Function.Injective emb := fun s₁ s₂ h => Subtype.ext (Prod.ext (congrArg Sigma.fst h)
            (by rcases s₁ with ⟨⟨r₁, rs₁⟩, _⟩; rcases s₂ with ⟨⟨r₂, rs₂⟩, _⟩
                have hr : r₁ = r₂ := congrArg Sigma.fst h; subst hr
                exact congrArg (fun z => z.2.1) h))
          calc _ = ∑ q ∈ Finset.univ.image emb, ∑ ω,
                    ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask q.2.1 *ᵥ rf g q.1) ω‖ ^ 2 := by
                  rw [Finset.sum_image fun _ _ _ _ h => hinj h]
            _ ≤ ∑ q : (r : SampleSeq P.L des) × {rs : Fin P.L → SignedLRec des // (fun j => (rs j).sample) = r},
                  ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask q.2.1 *ᵥ rf g q.1) ω‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ = _ := by
                rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [← Finset.sum_coe_sort (s := Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r))]
                exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
      _ = ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 :=
          Finset.sum_congr rfl fun r _ =>
            sum_normSq_signedLOut_fiber P (LC.Ref k × SupRem k HP.m) des HP.a HP.a_pos.le cs.lam_pos.le
              (by linarith) hbd (normSupplyM_isHermitian g) (norm_normSupplyM_le_one g) mask r (rf g r)
      _ = supplyDensity (c := TC.Dat k) (2 * HP.m) g := hrf_mass g
  have hsum_dt_meas : Measurable sum_dt := by
    refine Finset.measurable_sum _ fun s _ => ?_
    have heq : (fun g => ∫ p, dt s g p ∂μP2) = fun g => ∑ a : αs s, ∑ i, ‖ξs s g a i‖ ^ 2 :=
      funext fun g => hdt_int s g
    -- Actually `∫ p, dt s g p ∂μP2` is directly measurable from joint continuity!
    exact (hdt_cont s).stronglyMeasurable.integral_prod_right'.measurable
  letI : MeasurableSpace S_t := ⊤
  haveI : MeasurableSingletonClass S_t := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace S_t := ⟨fun _ => trivial⟩
  letI : MeasurableSpace (Option S_t) := ⊤
  haveI : MeasurableSingletonClass (Option S_t) := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace (Option S_t) := ⟨fun _ => trivial⟩
  let ν_good : Measure Ω_t :=
    (((Measure.count : Measure S_t).prod ((cgaussPi (TC.Dat k × TC.Dat k)).prod μP2)).withDensity
      fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)).map
      fun q => (some q.1, q.2.1, q.2.2)
  let ν_pad : Measure Ω_t :=
    ((supplyMeasure (c := TC.Dat k) (2 * HP.m)).withDensity
      fun g => ENNReal.ofReal (1 - sum_dt g / supplyDensity (c := TC.Dat k) (2 * HP.m) g)).map
      fun g => (none, g, (0, 0))
  let μ_t : Measure Ω_t := ν_good + ν_pad
  have hmap_t : μ_t.map (fun ω => ω.2.1) = supplyMeasure (c := TC.Dat k) (2 * HP.m) := by
    have hm_21 : Measurable (fun ω : Ω_t => ω.2.1) := measurable_fst.comp measurable_snd
    have hm_some_pair : Measurable (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) :=
      ((Measurable.of_discrete (f := (some : S_t → Option S_t))).comp measurable_fst).prodMk measurable_snd
    have hm_none : Measurable (fun g : TC.Dat k × TC.Dat k → ℂ =>
        ((none, g, (0, 0)) : Ω_t)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    rw [show μ_t = ν_good + ν_pad from rfl,
      Measure.map_add _ _ hm_21, Measure.map_map hm_21 hm_some_pair, Measure.map_map hm_21 hm_none]
    rw [show (fun ω : Ω_t => ω.2.1) ∘ (fun g : TC.Dat k × TC.Dat k → ℂ =>
        ((none, g, (0, 0)) : Ω_t)) = id from rfl, Measure.map_id]
    have hsd : supplyMeasure (c := TC.Dat k) (2 * HP.m) =
        (cgaussPi (TC.Dat k × TC.Dat k)).withDensity
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) :=
      supplyMeasure_eq_withDensity _
    rw [hsd]
    ext E hE
    rw [Measure.add_apply, Measure.map_apply (hm_21.comp hm_some_pair) hE]
    have hE_good : MeasurableSet {q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) | q.2.1 ∈ E} :=
      (measurable_fst.comp measurable_snd) hE
    have hdt_meas_s : ∀ s : S_t, Measurable (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        ENNReal.ofReal (dt s gp.1 gp.2)) := fun s => (hdt_cont s).measurable.ennreal_ofReal
    have hdt_meas : Measurable (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        ENNReal.ofReal (dt q.1 q.2.1 q.2.2)) :=
      measurable_from_prod_countable_right hdt_meas_s
    dsimp only [Set.preimage, Function.comp_def]
    rw [withDensity_apply _ hE_good, withDensity_apply _ hE, withDensity_apply _ hE]
    have h1 : ∫⁻ q in {q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) | q.2.1 ∈ E},
          ENNReal.ofReal (dt q.1 q.2.1 q.2.2) ∂((Measure.count : Measure S_t).prod ((cgaussPi (TC.Dat k × TC.Dat k)).prod μP2)) =
        ∫⁻ g in E, ENNReal.ofReal (sum_dt g) ∂cgaussPi (TC.Dat k × TC.Dat k) := by
      rw [← lintegral_indicator hE_good]
      rw [lintegral_prod _ (hdt_meas.indicator hE_good).aemeasurable]
      rw [lintegral_count]
      have hgp_meas : ∀ s : S_t, Measurable (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
          Set.indicator {q | q.2.1 ∈ E} (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)) (s, gp)) := fun s =>
        (hdt_meas.indicator hE_good).comp (measurable_const.prodMk measurable_id)
      refine Eq.trans (tsum_congr fun s => lintegral_prod _ (hgp_meas s).aemeasurable) ?_
      have hswap : ∑' s : S_t, ∫⁻ g, ∫⁻ p, Set.indicator {q | q.2.1 ∈ E} (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)) (s, g, p) ∂μP2 ∂cgaussPi (TC.Dat k × TC.Dat k) =
          ∫⁻ g, ∑' s : S_t, ∫⁻ p, Set.indicator {q | q.2.1 ∈ E} (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)) (s, g, p) ∂μP2 ∂cgaussPi (TC.Dat k × TC.Dat k) :=
        (lintegral_tsum fun s => ((hgp_meas s).lintegral_prod_right').aemeasurable).symm
      rw [hswap, ← lintegral_indicator hE]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      by_cases hg : g ∈ E
      · rw [Set.indicator_of_mem hg, tsum_fintype]
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => integral_nonneg fun p => (hdw0 s g p).trans (hdw_le s g p)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (by
          have hi : Integrable (fun p => dt s g p) μP2 := by
            rw [show (fun p => dt s g p) = fun p => ∑ a : αs s, ∑ z : Zs s,
                ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card p.1 p.2 *ᵥ ξs s g a) z‖ ^ 2
              from funext (hdt_eq s g)]
            exact integrable_finset_sum _ fun a _ =>
              res_integrable_normSq_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card (ξs s g a)
          exact hi) (Filter.Eventually.of_forall fun p => (hdw0 s g p).trans (hdw_le s g p))]
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp [hg]
      · rw [Set.indicator_of_notMem hg]
        simp [hg]
    have h2 : ∫⁻ g in E, ENNReal.ofReal (1 - sum_dt g / supplyDensity (c := TC.Dat k) (2 * HP.m) g)
          ∂(cgaussPi (TC.Dat k × TC.Dat k)).withDensity (fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g)) =
        ∫⁻ g in E, ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g - sum_dt g) ∂cgaussPi (TC.Dat k × TC.Dat k) := by
      have hmden := (continuous_supplyDensity (c := TC.Dat k) (2 * HP.m)).measurable
      have hmpad : Measurable (fun g => ENNReal.ofReal
          (1 - sum_dt g / supplyDensity (c := TC.Dat k) (2 * HP.m) g)) :=
        (measurable_const.sub (hsum_dt_meas.div hmden)).ennreal_ofReal
      rw [setLIntegral_withDensity_eq_setLIntegral_mul (cgaussPi (TC.Dat k × TC.Dat k))
        hmden.ennreal_ofReal hmpad hE]
      refine lintegral_congr fun g => ?_
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (supplyDensity_nonneg _ g)]
      apply congrArg ENNReal.ofReal
      by_cases hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0
      · have hs0 : sum_dt g = 0 := le_antisymm ((hsum_dt_le g).trans_eq hd)
          (Finset.sum_nonneg fun s _ => integral_nonneg fun p => (hdw0 s g p).trans (hdw_le s g p))
        simp [hd, hs0]
      · rw [mul_sub, mul_one, mul_div_cancel₀ _ hd]
    have h12 := congrArg₂ (· + ·) h1 h2
    refine h12.trans ?_
    dsimp only
    rw [← lintegral_add_left hsum_dt_meas.ennreal_ofReal]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change ENNReal.ofReal (sum_dt g) + ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g - sum_dt g) = _
    rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun s _ => integral_nonneg fun p => (hdw0 s g p).trans (hdw_le s g p))
      (sub_nonneg.mpr (hsum_dt_le g)), add_comm, sub_add_cancel]
  haveI : IsFiniteMeasure μ_t := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure (TC.Dat k × TC.Dat k → ℂ) => m Set.univ) hmap_t
    dsimp only at h
    rw [Measure.map_apply (show Measurable (fun ω : Ω_t => ω.2.1) from measurable_fst.comp measurable_snd) MeasurableSet.univ, Set.preimage_univ] at h
    rw [h]; exact measure_lt_top _ _
  let G_t : Set Ω_t := {ω | ω.1.isSome}
  have hGt_meas : MeasurableSet G_t := by
    change MeasurableSet ((fun ω : Ω_t => ω.1) ⁻¹' {o : Option S_t | o.isSome})
    exact (MeasurableSet.of_discrete).preimage measurable_fst
  let Y_t (ω : Ω_t) : ℝ := max 1 ‖supplyM ω.2.1‖ * ‖gaussDiff ω.2.2.1 ω.2.2.2‖
  have hYt_meas : Measurable Y_t :=
    ((continuous_const.max continuous_norm_supplyM).measurable.comp (measurable_fst.comp measurable_snd)).mul
      (continuous_gaussDiff_norm.measurable.comp (measurable_snd.comp measurable_snd))
  -- Build the `ReserveDirCoupling` for every `u ≥ reserveU0` and `z ∈ sphereNet (TC.Dat k)`.
  have htail_t : ∀ u : ℝ, reserveU0 ≤ u →
      μ_t.real ({ω | A * u ^ 3 * HP.b < Y_t ω} ∩ G_t) ≤ C_tail * Real.exp (-(u * Fintype.card (TC.Dat k) / 204)) := fun u hu => by
    have hu1 : 1 ≤ u := le_trans (by norm_num [reserveU0]) hu
    have hu_gen : genU0 ≤ u := genU0_le_reserveU0.trans hu
    have hmb : (HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2 = HP.b := by
      rw [hm_eq]; field_simp [hn_pos.ne']
    rw [show A * u ^ 3 * HP.b = 2 * C_mat * u ^ 3 * ((HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2) by
      rw [hmb]]
    refine product_reserve_norm_tail (c := TC.Dat k) (μ := μ_t) (g := fun ω => ω.2.1)
      (G := G_t) (Y_signed := fun ω => ‖gaussDiff ω.2.2.1 ω.2.2.2‖)
      (C_mat := C_mat) (C_tail := 11 + C_r) (measurable_fst.comp measurable_snd) hm_sq hmap_t hu
      (by dsimp [C_mat, C_dr]; linarith [hCu1]) ?_
    have hsr : Real.sqrt HP.m / Fintype.card (TC.Dat k) = Real.sqrt HP.b := by
      rw [hm_eq, Real.sqrt_mul HP.b_pos.le, Real.sqrt_sq hn_pos.le, mul_div_cancel_right₀ _ hn_pos.ne']
    rw [hsr]
    simp only [gaussDiff, Complex.ofReal_inv, Complex.ofReal_natCast]
    refine signed_reserve_norm_b (c := TC.Dat k) (μ := μ_t) (C_dr := C_dr) (C_r := C_r)
      (D_pos := fun ω => gaussD ω.2.2.1) (D_neg := fun ω => gaussD ω.2.2.2)
      (fun ω => (gaussD_posSemidef ω.2.2.1).isHermitian) (fun ω => (gaussD_posSemidef ω.2.2.2).isHermitian)
      G_t hnb hm_eq hu hCu1 (by norm_num [C_dr]) (by norm_num [C_r]) fun z hz => ?_
    have hz_norm : ‖z‖ = 1 := norm_of_mem_sphereNet hz
    let w_dir : TC.Dat k → ℂ := star (WithLp.ofLp z)
    have hw_dir : star w_dir ⬝ᵥ w_dir = 1 := by
      simp only [w_dir, dotProduct, Pi.star_apply, star_star]
      have h1 : (∑ x, (WithLp.ofLp z x) * star (WithLp.ofLp z x)) = ((∑ x, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, ← EuclideanSpace.norm_sq_eq, hz_norm]; norm_num
    have hψ_sup : ∀ (g : TC.Dat k × TC.Dat k → ℂ) (x : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m)),
        x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩ ∨ supInitVec HP.m (LC.basisInput S true)
          (((Real.sqrt (supplyDensity (c := TC.Dat k) (2 * HP.m) g))⁻¹ : ℂ) • w_vec g) x = 0 := fun g x => by
      dsimp only [supInitVec]
      by_cases h0 : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩
      · exact Or.inl h0
      · exact Or.inr (dif_neg h0)
    have hψ_norm : ∀ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g ≠ 0 →
        ∑ x, ‖supInitVec HP.m (LC.basisInput S true)
          (((Real.sqrt (supplyDensity (c := TC.Dat k) (2 * HP.m) g))⁻¹ : ℂ) • w_vec g) x‖ ^ 2 = 1 := fun g hd => by
      let d := supplyDensity (c := TC.Dat k) (2 * HP.m) g
      let wn := ((Real.sqrt d)⁻¹ : ℂ) • w_vec g
      have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
      have hw_norm : ∑ x, ‖w_vec g x‖ ^ 2 = d := hnorm_w g
      change ∑ x, ‖supInitVec HP.m (LC.basisInput S true) wn x‖ ^ 2 = 1
      have hwn' : ∑ r, ‖wn r‖ ^ 2 = 1 := by
        simp_rw [wn, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
          ← Finset.mul_sum, hw_norm, inv_mul_cancel₀ hd_pos.ne']
      have hbasis : ∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2 = 1 :=
        LC.basisInput_norm S true
      rw [Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin D) × _ => _)]
      calc ∑ x : Fin 2 × Fin D, ∑ rs : LC.Ref k × SupRem k HP.m,
              ‖supInitVec HP.m (LC.basisInput S true) wn (x, rs)‖ ^ 2
          = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ∑ s : SupRem k HP.m,
              ‖supInitVec HP.m (LC.basisInput S true) wn (x, (r, s))‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
        _ = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ‖LC.basisInput S true (x, r)‖ ^ 2 * ∑ s, ‖wn s‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨0, Nat.succ_pos HP.m⟩]
            · simp [supInitVec, norm_mul, mul_pow, ← Finset.mul_sum]
            · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp only [supInitVec, dif_neg hc, norm_zero, zero_pow two_ne_zero]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
        _ = (∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2) * ∑ s, ‖wn s‖ ^ 2 := by
            rw [Fintype.sum_prod_type (f := fun y : (Fin 2 × Fin D) × LC.Ref k => ‖LC.basisInput S true y‖ ^ 2), Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        _ = 1 := by rw [hbasis, hwn', one_mul]
    let P_g (g : TC.Dat k × TC.Dat k → ℂ) : Records P.L (fun _ => SignedLDirRec des) :=
      if hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0 then
        Records.ofMass (fun rd => if rd = fun _ => .discard then 1 else 0)
          (fun rd => by
            change 0 ≤ (if rd = fun _ => .discard then (1 : ℝ) else 0)
            split_ifs <;> norm_num) (by simp)
      else
        supA_dir_law P S des p h₀ θ HP.m hp hc.countA_le HP.a HP.a_pos.le cs.lam_pos.le
          (by linarith only [hlam]) hbd (normSupplyM_isHermitian g) (norm_normSupplyM_le_one g) mask hw_dir
          (supInitVec HP.m (LC.basisInput S true)
            (((Real.sqrt (supplyDensity (c := TC.Dat k) (2 * HP.m) g))⁻¹ : ℂ) • w_vec g))
          (hψ_sup g) (hψ_norm g hd)
    let w_past (i : Fin P.L) (g : TC.Dat k × TC.Dat k → ℂ)
        (pr : PrefixSeq (fun _ : Fin P.L => SignedLDirRec des) i) (h_g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
      if mask i then
        reserveDensity (c := TC.Dat k)
          (X := fun _ : Fin HP.m => (Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
          (fun (c : Fin HP.m) q =>
            supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
              (supInitVec HP.m (LC.basisInput S true) (w_vec g)) (extPrefixRec i pr) i.1
              (q.1.1, (q.1.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2)) h_g
      else 0
    have hdir_lin : ∀ g (hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g ≠ 0) rd,
        ∑ ω, ‖supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
            (supInitVec HP.m (LC.basisInput S true) (((Real.sqrt (supplyDensity (c := TC.Dat k) (2 * HP.m) g))⁻¹ : ℂ) • w_vec g)) rd P.L ω‖ ^ 2 =
          (supplyDensity (c := TC.Dat k) (2 * HP.m) g)⁻¹ *
            ∑ ω, ‖supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
              (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd P.L ω‖ ^ 2 := fun g hd rd => by
      have hd_pos : 0 < supplyDensity (c := TC.Dat k) (2 * HP.m) g :=
        lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
      have hinit : supInitVec HP.m (LC.basisInput S true) (((Real.sqrt (supplyDensity (c := TC.Dat k) (2 * HP.m) g))⁻¹ : ℂ) • w_vec g) =
          ((Real.sqrt (supplyDensity (c := TC.Dat k) (2 * HP.m) g))⁻¹ : ℂ) •
            supInitVec HP.m (LC.basisInput S true) (w_vec g) := by
        funext x; dsimp only [supInitVec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      rw [hinit]
      unfold supA_dir_recHist
      rw [LC.historyWith_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
    have hdir_raw : ∀ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g ≠ 0 → ∀ rd,
        (P_g g).mass rd = (supplyDensity (c := TC.Dat k) (2 * HP.m) g)⁻¹ *
          ∑ ω, ‖supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
            (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd P.L ω‖ ^ 2 := fun g hd rd => by
      simp only [P_g, dif_neg hd, supA_dir_law, Records.mass_ofMass]
      exact hdir_lin g hd rd
    have hdir_mass : ∀ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g ≠ 0 → ∀ rd,
        (P_g g).mass rd = (∑ ω, ‖(LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
            (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd P.L) ω‖ ^ 2) /
          supplyDensity (c := TC.Dat k) (2 * HP.m) g := fun g hd rd => by
      rw [hdir_raw g hd rd, supA_postOp_normSq P HP.m, div_eq_mul_inv, mul_comm]
    have hw_vec_cont : Continuous w_vec := by
      refine continuous_pi fun x => ?_
      dsimp only [w_vec, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun y _ => continuous_const.mul
        (continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_gaussQ (2 * HP.m) q))
    have hψ_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        supInitVec HP.m (LC.basisInput S true) (w_vec g) := continuous_pi fun x => by
      dsimp only [supInitVec]; split_ifs
      · exact continuous_const.mul ((continuous_apply _).comp hw_vec_cont)
      · exact continuous_const
    have hdir_cont : ∀ rd n, Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
          (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd n := fun rd n =>
      continuous_supA_dir_recHist_normSupplyM P S des p h₀ θ HP.m HP.a HP.a_pos.le cs.lam_pos.le
        (by linarith only [hlam]) hbd mask w_dir _ hψ_cont rd n
    have hP_meas : ∀ rd, Measurable fun g => (P_g g).mass rd := fun rd => by
      have heq : (fun g => (P_g g).mass rd) = fun g =>
          if supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0 then
            (if rd = fun _ => .discard then (1 : ℝ) else 0)
          else
            (supplyDensity (c := TC.Dat k) (2 * HP.m) g)⁻¹ *
              ∑ ω, ‖supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
                (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd P.L ω‖ ^ 2 := by
        funext g
        by_cases hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0
        · simp only [P_g, dif_pos hd, Records.mass_ofMass, if_pos hd]
        · rw [if_neg hd]
          exact hdir_raw g hd rd
      rw [heq]
      have hden := (continuous_supplyDensity (c := TC.Dat k) (2 * HP.m)).measurable
      refine Measurable.ite (hden (MeasurableSet.singleton 0)) measurable_const ?_
      exact hden.inv.mul
        (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp (hdir_cont rd P.L)).norm.pow 2).measurable
    have hw_past_nonneg : ∀ i g pr h_g, 0 ≤ w_past i g pr h_g := by
      intro i g pr h_g
      dsimp only [w_past]
      split_ifs
      · exact reserveDensity_nonneg _ _
      · exact le_rfl
    have hw_past_meas : ∀ i pr, Measurable fun gh : (TC.Dat k × TC.Dat k → ℂ) ×
        (TC.Dat k × TC.Dat k → ℂ) => w_past i gh.1 pr gh.2 := by
      intro i pr
      by_cases hm_i : mask i = true
      · simp only [w_past, if_pos hm_i, reserveDensity]
        apply Continuous.measurable
        refine continuous_finsetSum _ fun c _ => ?_
        refine continuous_reserveDensity1_joint (c := TC.Dat k)
          (X := (Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
          (2 * HP.m - c.1) HP.m (by have := c.2; omega)
          (fun g q => supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
            (supInitVec HP.m (LC.basisInput S true) (w_vec g)) (extPrefixRec i pr) i.1
            (q.1.1, (q.1.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2)) ?_
        refine continuous_pi fun q => ?_
        exact (continuous_apply _).comp (hdir_cont (extPrefixRec i pr) i.1)
      · simp only [w_past, if_neg hm_i]
        exact measurable_const
    have hr_past_nonneg : ∀ i g rd, 0 ≤ reserveExcessNorm HP.m u P_g i (w_past i) g rd :=
      fun i => reserveExcessNorm_nonneg HP.m u P_g i (w_past := w_past i) (hw_past_nonneg i)
    have hr_past_meas : ∀ i rd, Measurable fun g => reserveExcessNorm HP.m u P_g i (w_past i) g rd :=
      fun i => measurable_reserveExcessNorm HP.m u P_g i (w_past := w_past i) (hw_past_meas i) hP_meas
    -- At zero supply density, the only record with positive mass is the all-discard record.
    -- The formula also gives zero for prefixes outside the support of the law.
    have hdiscard_ce : ∀ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0 →
        ∀ i (f : (Fin P.L → SignedLDirRec des) → ℝ), f (fun _ => .discard) = 0 →
        ∀ rd, (P_g g).condExp i f rd = 0 := by
      intro g hd i f hf rd
      unfold Records.condExp
      refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun rd' _ => ?_))
      by_cases hr : rd' ∈ Records.prefixSet (Rec := fun _ => SignedLDirRec des) i.1 rd
      · rw [Set.indicator_of_mem hr]
        by_cases heq : rd' = fun _ => .discard
        · rw [heq, hf, mul_zero]
        · simp only [P_g, dif_pos hd, Records.mass_ofMass, if_neg heq, zero_mul]
      · exact Set.indicator_of_notMem hr _
    refine ⟨{
      L := P.L
      Rec := fun _ => SignedLDirRec des
      fintypeRec := fun _ => inferInstance
      P := P_g
      G_dir := {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40}
      X_pos := fun i => dirXPos des i
      X_neg := fun i => dirXNeg des i
      R := fun i g rd => reserveExcessNorm HP.m u P_g i (w_past i) g rd
      hP_meas := hP_meas
      hXp_ad := fun i r₁ r₂ h => by simp only [dirXPos, h i le_rfl]
      hXn_ad := fun i r₁ r₂ h => by simp only [dirXNeg, h i le_rfl]
      hXp0 := fun i rd => by dsimp only [dirXPos]; split_ifs <;> norm_num
      hXn0 := fun i rd => by dsimp only [dirXNeg]; split_ifs <;> norm_num
      hXle := fun i rd => by rw [dirXPos_add_dirXNeg]; split_ifs <;> norm_num
      hub := ?_
      hR0 := hr_past_nonneg
      hR_meas := hr_past_meas
      hdrift := ?_
      hR_exp := ?_
      hcouple := ?_
    }⟩
    · intro g
      by_cases hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0
      · have hsum : ∀ rd, (∑ i : Fin P.L, (P_g g).condExp i
            (fun r' => dirXPos des i r' + dirXNeg des i r') rd) = 0 := fun rd =>
          Finset.sum_eq_zero fun i _ => hdiscard_ce g hd i
            (fun r' => dirXPos des i r' + dirXNeg des i r') (by simp [dirXPos, dirXNeg]) rd
        have hC0 : 0 ≤ C_u * u * ((HP.m : ℝ) / Fintype.card (TC.Dat k)) :=
          mul_nonneg (mul_nonneg (zero_le_one.trans hCu1) (zero_le_one.trans hu1))
            (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        simp only [hsum, not_lt_of_ge hC0]
        simp
      · have hubg : (P_g g).law.toOuterMeasure
            ({rd | C_u * u * ((HP.m : ℝ) / Fintype.card (TC.Dat k)) <
              ∑ i, (P_g g).condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd} ∩
             {rd | (fun j => (rd j).sample) ∈ GoodList des P.pattern HP.a .v}) ≤
            ENNReal.ofReal (2 * Real.exp (-(u * ((HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2) / 102))) := by
          simp only [P_g, dif_neg hd]
          exact supA_dir_hub P S des HP hc hlam hp h₀ θ (normSupplyM_isHermitian g)
            (norm_normSupplyM_le_one g) mask hmask hz_norm _ (hψ_sup g) (hψ_norm g hd) hu1
        refine (measure_mono ?_).trans hubg
        exact fun rd hrd => ⟨hrd.1, good_subset_goodList_v des P.pattern HP hL hlam hrd.2⟩
    · intro i g rd
      by_cases hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0
      · rw [hdiscard_ce g hd i (fun r' => dirXPos des i r' - dirXNeg des i r')
            (by simp [dirXPos, dirXNeg]) rd, abs_zero,
          hdiscard_ce g hd i (fun r' => dirXPos des i r' + dirXNeg des i r')
            (by simp [dirXPos, dirXNeg]) rd, mul_zero, zero_add]
        exact div_nonneg (mul_nonneg (mul_nonneg zero_le_one (Nat.cast_nonneg _))
          (hr_past_nonneg i g rd)) (Real.sqrt_nonneg _)
      · have heq_hist := supA_dir_recHist_congr P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
          (supInitVec HP.m (LC.basisInput S true) (w_vec g)) i.1
          (r₁ := extPrefixRec i (restrictPrefix i rd)) (r₂ := rd)
          (fun j hj => by simp only [extPrefixRec, dif_pos hj, restrictPrefix])
        simp only [C_dr, one_mul, P_g, dif_neg hd, reserveExcessNorm, w_past, heq_hist]
        exact supA_dir_reserve_drift P S des HP hc hlam hp h₀ θ (normSupplyM_isHermitian g)
          (norm_normSupplyM_le_one g) mask hmask hz_norm g hd (u := u) (zero_le_one.trans hu1) i rd
    · let active := Finset.univ.filter (fun i : Fin P.L => mask i = true)
      have hcard : active.card ≤ HP.m := by
        apply le_trans _ hc.countA_le
        change active.card ≤ (Finset.univ.filter (fun i : Fin P.L => P.pattern i = false)).card
        refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hmask i (Finset.mem_filter.mp hi).2
      refine reserveExcessNorm_masked_lintegral_le hm_sq hu_gen P_g active hcard w_past
        hw_past_nonneg hw_past_meas hP_meas ?_ ?_
      · intro i hi g pr h
        have hi' : ¬mask i = true := fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
        simp only [w_past, if_neg hi']
      · intro i hi g h
        have hi' : mask i = true := (Finset.mem_filter.mp hi).2
        simp only [w_past, if_pos hi']
        exact supA_dir_reserveDensity_sum_le P S des p h₀ θ HP.m hp hc.countA_le HP.a HP.a_pos.le
          cs.lam_pos.le (by linarith only [hlam]) hbd (normSupplyM_isHermitian g)
          (norm_normSupplyM_le_one g) mask hw_dir g h i
    · exact derivU_h_per_t_hcouple P S des HP hc hp h₀ θ t Zs αs ξs dt ν_good ν_pad u z P_g
        cs.lam_pos.le hlam hbd hrf_mass rfl rfl hGt_meas (fun s g q => (hdw0 s g q).trans (hdw_le s g q))
        hdt_cont hdt_eq hξ_le hcw_le hw_dir hP_meas hdir_mass hsum_dt_le

  exact derivU_h_ft_intonelli_le P des HP t Zs αs ξs dt ν_good ν_pad hA_pos rfl rfl
    (fun s g q => (hdw0 s g q).trans (hdw_le s g q)) hdt_cont hdt_eq htail_t



end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp
