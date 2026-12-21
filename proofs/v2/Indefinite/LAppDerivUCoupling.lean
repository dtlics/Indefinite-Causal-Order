import Indefinite.LAppDerivUReserve

/-! # Comparison of a coupled direction with the product law -/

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
set_option maxHeartbeats 4000000 in
/-- Coupling tail field `hcouple` for `derivU_h_ft_tail_bound`. -/
theorem derivU_h_per_t_hcouple (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (t : Fin P.L) :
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
    let μP2 := (cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))
    let Ω_t := Option S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ))
    ∀ (Zs : S_t → Type) [∀ s, Fintype (Zs s)] [∀ s, DecidableEq (Zs s)]
      (αs : S_t → Type) [∀ s, Fintype (αs s)]
      (ξs : (s : S_t) → (TC.Dat k × TC.Dat k → ℂ) → αs s →
        Zs s × TensorPowerProfile (TC.Dat k × TC.Dat k) (signedLPosAddrs s.1.2).card ×
          TensorPowerProfile (TC.Dat k × TC.Dat k) (signedLNegAddrs s.1.2).card → ℂ)
      (dt : S_t → (TC.Dat k × TC.Dat k → ℂ) →
        (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) → ℝ)
      [MeasurableSpace S_t] [DiscreteMeasurableSpace S_t]
      [MeasurableSpace (Option S_t)] [DiscreteMeasurableSpace (Option S_t)]
      (ν_good ν_pad : Measure Ω_t)
      (u : ℝ) (z : EuclideanSpace ℂ (TC.Dat k))
      (P_g : (TC.Dat k × TC.Dat k → ℂ) → Records P.L (fun _ => SignedLDirRec des)),
      let w_dir : TC.Dat k → ℂ := star (WithLp.ofLp z)
      let μ_t : Measure Ω_t := ν_good + ν_pad
      let G_t : Set Ω_t := {ω | ω.1.isSome}
      0 ≤ cs.lam →
      cs.lam ≤ 1 / 160 →
      HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k →
      (∀ g, ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
      ν_good = (((Measure.count : Measure S_t).prod ((cgaussPi (TC.Dat k × TC.Dat k)).prod μP2)).withDensity
          fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)).map (fun q => (some q.1, q.2.1, q.2.2)) →
      ν_pad = ((supplyMeasure (c := TC.Dat k) (2 * HP.m)).withDensity
          fun g => ENNReal.ofReal (1 - (∑ s : S_t, ∫ p, dt s g p ∂μP2) / supplyDensity (c := TC.Dat k) (2 * HP.m) g)).map
          (fun g => (none, g, (0, 0))) →
      MeasurableSet G_t →
      (∀ s g q, 0 ≤ dt s g q) →
      (∀ s, Continuous fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) => dt s gp.1 gp.2) →
      (∀ s g q, dt s g q = ∑ a : αs s, ∑ z' : Zs s,
        ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card q.1 q.2 *ᵥ ξs s g a) z'‖ ^ 2) →
      (∀ s g, ∑ a : αs s, ∑ i, ‖ξs s g a i‖ ^ 2 ≤
        ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ω‖ ^ 2) →
      (∀ s g (w : TC.Dat k → ℂ), star w ⬝ᵥ w = 1 → ∀ K₁ K₂ : ℕ,
        ∑ a : αs s, res_countWeight2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card w K₁ K₂ (ξs s g a) ≤
          (star (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ⬝ᵥ
            ((regCountProj ℛ_s (signedLPosAddrs s.1.2) w K₁ * regCountProj ℛ_s (signedLNegAddrs s.1.2) w K₂) *ᵥ
              (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1))).re) →
      star w_dir ⬝ᵥ w_dir = 1 →
      (∀ rd, Measurable fun g => (P_g g).mass rd) →
      (∀ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g ≠ 0 → ∀ rd,
        (P_g g).mass rd = (∑ ω, ‖(LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          supA_dir_recHist P S des p h₀ θ HP.m HP.a (normSupplyM g) mask w_dir
            (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd P.L) ω‖ ^ 2) /
          supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
      (∀ g, ∑ s : S_t, ∫ p, dt s g p ∂μP2 ≤ supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
      μ_t.real ({ω | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt HP.m +
            2 * (C_u * u * Real.sqrt HP.m) < |reQuad ((gaussD ω.2.2.1)ᵀ - (gaussD ω.2.2.2)ᵀ) z|} ∩ G_t) ≤
        (∫⁻ g, ((P_g g).law.toOuterMeasure
            ({rd | 2 * C_u * u * ((HP.m : ℝ) / Fintype.card (TC.Dat k)) <
                ∑ i, (dirXPos des i rd + dirXNeg des i rd)} ∩
              {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40}) +
            (P_g g).law.toOuterMeasure
            ({rd | (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt HP.m <
                |∑ i, (dirXPos des i rd - dirXNeg des i rd)|} ∩
              {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40}))
            ∂supplyMeasure (c := TC.Dat k) (2 * HP.m)).toReal +
          4 * Real.exp
            (-(min ((C_u * u * Real.sqrt HP.m) ^ 2 /
              ((Fintype.card (TC.Dat k) : ℝ) + 2 * C_u * u * ((HP.m : ℝ) / Fintype.card (TC.Dat k))))
              (C_u * u * Real.sqrt HP.m) / 4)) := by
  classical
  intro w_vec rf rL hrL ℛ_s mask S_t C_u C_dr μP2 Ω_t Zs _ _ αs _ ξs dt _ _ _ _ ν_good ν_pad u z P_g w_dir μ_t G_t
    hlam0 hlam hbd hrf_mass hν_g hν_p hGt_meas hdt0 hdt_cont hdt_eq hξ_le hcw_le hw_dir hP_meas hdir_lin hsum_dt_le
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hn_eq : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  have hmask : ∀ s, mask s = true → P.pattern s = false := fun s hs => by
    simp only [mask, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
  have hlam_pos : 0 < cs.lam := cs.lam_pos
  let B_tot : ℝ := 2 * C_u * u * ((HP.m : ℝ) / Fintype.card (TC.Dat k))
  let B_diff : ℝ := (C_u + C_dr * (C_u + 1)) * u ^ 2 * Real.sqrt HP.m
  let t_gam : ℝ := C_u * u * Real.sqrt HP.m
  let G_dir : Set (Fin P.L → SignedLDirRec des) :=
    {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40}
  let E_p : Set ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    {p | B_diff + 2 * t_gam < |gaussDirVar w_dir p.1 - gaussDirVar w_dir p.2|}
  have hEp_meas : MeasurableSet E_p := by
    have hc_var : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => gaussDirVar w_dir g := by
      exact continuous_gaussDirVar w_dir
    exact measurableSet_lt measurable_const (((hc_var.comp continuous_fst).sub (hc_var.comp continuous_snd)).abs).measurable
  have hreQuad_eq : ∀ p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ),
      reQuad ((gaussD p.1)ᵀ - (gaussD p.2)ᵀ) z = gaussDirVar w_dir p.1 - gaussDirVar w_dir p.2 := fun p => by
    have hsub : reQuad ((gaussD p.1)ᵀ - (gaussD p.2)ᵀ) z =
        reQuad (gaussD p.1)ᵀ z - reQuad (gaussD p.2)ᵀ z := by
      simp only [reQuad, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [hsub, reQuad_transpose_gaussD, reQuad_transpose_gaussD]
  have hdir_sum : ∀ rd : Fin P.L → SignedLDirRec des,
      (∑ i : Fin P.L, (dirXPos des i rd + dirXNeg des i rd) = (signedLHitPos rd : ℝ) + signedLHitNeg rd) ∧
      (∑ i : Fin P.L, (dirXPos des i rd - dirXNeg des i rd) = (signedLHitPos rd : ℝ) - signedLHitNeg rd) := fun rd => by
    have hp_eq : ∑ i : Fin P.L, dirXPos des i rd = (signedLHitPos rd : ℝ) := by
      unfold signedLHitPos; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold dirXPos; cases rd i with
      | sampled _ _ => simp
      | discard => simp
      | survMiss _ _ => simp
      | survHit b f => fin_cases b <;> fin_cases f <;> simp
    have hn_eq : ∑ i : Fin P.L, dirXNeg des i rd = (signedLHitNeg rd : ℝ) := by
      unfold signedLHitNeg; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold dirXNeg; cases rd i with
      | sampled _ _ => simp
      | discard => simp
      | survMiss _ _ => simp
      | survHit b f => fin_cases b <;> fin_cases f <;> simp
    exact ⟨by rw [Finset.sum_add_distrib, hp_eq, hn_eq], by rw [Finset.sum_sub_distrib, hp_eq, hn_eq]⟩
  let E_tot_d : Set (Fin P.L → SignedLDirRec des) :=
    {rd | B_tot < ∑ i, (dirXPos des i rd + dirXNeg des i rd)} ∩ G_dir
  let E_diff_d : Set (Fin P.L → SignedLDirRec des) :=
    {rd | B_diff < |∑ i, (dirXPos des i rd - dirXNeg des i rd)|} ∩ G_dir
  have hCupos : 0 < C_u := by dsimp [C_u]; positivity
  have hlaw_filter : ∀ g (E : Set (Fin P.L → SignedLDirRec des)) [DecidablePred (· ∈ E)],
      (P_g g).law.toOuterMeasure E =
        ENNReal.ofReal (∑ rd ∈ Finset.univ.filter (· ∈ E), (P_g g).mass rd) := fun g E _ => by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg fun rd _ => (P_g g).mass_nonneg rd,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun rd _ => ?_
    by_cases hr : rd ∈ E
    · rw [Set.indicator_of_mem hr, if_pos hr, Records.ofReal_mass]
    · rw [Set.indicator_of_notMem hr, if_neg hr]
  have hsample : ∀ (s : S_t) (rd : Fin P.L → SignedLDirRec des),
      (fun j => (rd j).toSignedL) = s.1.2 → (fun j => (rd j).sample) = s.1.1 := fun s rd hr => by
    rw [← s.2.2.2.1, ← hr]
    funext j
    change (rd j).sample = (rd j).toSignedL.sample
    cases rd j <;> rfl
  have hpt_g : ∀ g : TC.Dat k × TC.Dat k → ℂ,
      ∑ s : S_t, ∫⁻ p in E_p, ENNReal.ofReal (dt s g p) ∂μP2 ≤
        ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) *
          ((P_g g).law.toOuterMeasure E_tot_d + (P_g g).law.toOuterMeasure E_diff_d +
            ENNReal.ofReal (4 * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)) t_gam / 4)))) := fun g => by
    have hpt_total : ∑ s : S_t, ∫⁻ p in E_p, ENNReal.ofReal (dt s g p) ∂μP2 ≤
        ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hsum_dt_le g))
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ => integral_nonneg (hdt0 s g)]
      refine Finset.sum_le_sum fun s _ => ?_
      have hi : Integrable (fun p => dt s g p) μP2 := by
        simp_rw [hdt_eq s g]
        exact integrable_finsetSum _ fun a _ =>
          res_integrable_normSq_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card (ξs s g a)
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (hdt0 s g))]
      exact setLIntegral_le_lintegral E_p _
    by_cases hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g = 0
    · exact hpt_total.trans (by rw [hd, ENNReal.ofReal_zero, zero_mul])
    by_cases hu : 0 ≤ u
    · let S_all := Σ s : S_t, αs s
      have hmix := gaussNu2_mixture_diff_tail (c := TC.Dat k) (S := S_all) Set.univ
        (fun q => (signedLPosAddrs q.1.1.2).card) (fun q => (signedLNegAddrs q.1.1.2).card)
        (fun q => Zs q.1) hw_dir (fun q => ξs q.1 g q.2)
        (B_tot := B_tot) (B_diff := B_diff) (t_gam := t_gam)
        (by dsimp [B_tot]; positivity) (by dsimp [B_diff, C_dr]; positivity) (by dsimp [t_gam]; positivity)
      simp only [Set.mem_univ, if_true] at hmix
      have hLHS_eq : ∑ s : S_t, ∫⁻ p in E_p, ENNReal.ofReal (dt s g p) ∂μP2 =
          ENNReal.ofReal (∑ q : S_all,
            (res_gaussNu2 (signedLPosAddrs q.1.1.2).card (signedLNegAddrs q.1.1.2).card (ξs q.1 g q.2)).real E_p) := by
        rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg fun s _ =>
          Finset.sum_nonneg fun a _ => measureReal_nonneg]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => measureReal_nonneg]
        have hdt_l : ∀ p, ENNReal.ofReal (dt s g p) =
            ∑ a : αs s, ENNReal.ofReal (∑ z : Zs s, ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card p.1 p.2 *ᵥ ξs s g a) z‖ ^ 2) := fun p => by
          rw [hdt_eq s g p, ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
        simp_rw [hdt_l]
        rw [lintegral_finsetSum _ fun a _ => (by
          have hc : Continuous fun p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
              ∑ z : Zs s, ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card p.1 p.2 *ᵥ ξs s g a) z‖ ^ 2 := by
            refine continuous_finsetSum _ fun z _ => (Continuous.norm ?_).pow 2
            simp only [Matrix.mulVec, dotProduct, res_gaussBra2, Matrix.of_apply]
            refine continuous_finsetSum _ fun j _ => ?_
            split_ifs
            · exact ((Complex.continuous_conj.comp (continuous_gaussQ _ j.2.1)).comp continuous_fst).mul
                ((Complex.continuous_conj.comp (continuous_gaussQ _ j.2.2)).comp continuous_snd) |>.mul continuous_const
            · exact continuous_const
          exact hc.measurable.ennreal_ofReal)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          res_gaussNu2, withDensity_apply _ hEp_meas]
      have hcw_mass : ∀ (s : S_t) (K₁ K₂ : ℕ),
          ∑ a : αs s, res_countWeight2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card w_dir K₁ K₂ (ξs s g a) ≤
            supplyDensity (c := TC.Dat k) (2 * HP.m) g *
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                  (fun j => (rd j).toSignedL) = s.1.2 ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
                (P_g g).mass rd := fun s K₁ K₂ => by
        calc _ ≤ (star (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ⬝ᵥ
                  ((regCountProj ℛ_s (signedLPosAddrs s.1.2) w_dir K₁ *
                    regCountProj ℛ_s (signedLNegAddrs s.1.2) w_dir K₂) *ᵥ
                    (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1))).re :=
              hcw_le s g w_dir hw_dir K₁ K₂
          _ = ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                  (fun j => (rd j).toSignedL) = s.1.2 ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
                ∑ ω, ‖(signedLDirOut P (LC.Ref k × SupRem k HP.m) des w_dir rd *ᵥ
                  (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 :=
              regCountProj_signedLOut_eq_sum_signedLDirOut P (LC.Ref k × SupRem k HP.m)
                TC.Lens.empty (rL.fst (β := SupRem k HP.m)) TC.Lens.Lawful.empty hrL.fst
                des HP.a (normSupplyM g) mask hmask hw_dir s.1.2 K₁ K₂ (rf g s.1.1)
          _ = supplyDensity (c := TC.Dat k) (2 * HP.m) g *
                ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                    (fun j => (rd j).toSignedL) = s.1.2 ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
                  (P_g g).mass rd := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rd hrd => ?_
              obtain ⟨hr_to, _, _⟩ := (Finset.mem_filter.mp hrd).2
              have hr_samp := hsample s rd hr_to
              have heq1 := supA_dir_recHist_normSq_eq_signedLDirOut P S des p h₀ θ HP.m HP.a
                (normSupplyM g) mask w_dir (supInitVec HP.m (LC.basisInput S true) (w_vec g)) rd
              rw [hr_to, hr_samp] at heq1
              rw [heq1, hdir_lin g hd rd, supA_postOp_normSq P HP.m, mul_div_cancel₀ _ hd]
      have hsum_ev : ∀ (pred : ℕ → ℕ → Prop) [DecidablePred fun q : ℕ × ℕ => pred q.1 q.2]
          (E_d : Set (Fin P.L → SignedLDirRec des)) [DecidablePred (· ∈ E_d)]
          (hinc : ∀ (s : S_t) (K₁ K₂ : ℕ), pred K₁ K₂ →
            ∀ rd, (fun j => (rd j).toSignedL) = s.1.2 → signedLHitPos rd = K₁ → signedLHitNeg rd = K₂ → rd ∈ E_d),
          ∑ q : S_all, ∑ K₁ ∈ Finset.range ((signedLPosAddrs q.1.1.2).card + 1),
              ∑ K₂ ∈ Finset.range ((signedLNegAddrs q.1.1.2).card + 1),
                (if pred K₁ K₂ then res_countWeight2 (signedLPosAddrs q.1.1.2).card (signedLNegAddrs q.1.1.2).card w_dir K₁ K₂ (ξs q.1 g q.2) else 0) ≤
            supplyDensity (c := TC.Dat k) (2 * HP.m) g * ((P_g g).law.toOuterMeasure E_d).toReal := fun pred _ E_d _ hinc => by
        rw [Fintype.sum_sigma]
        have hstep1 : ∑ s : S_t, ∑ a : αs s, ∑ K₁ ∈ Finset.range ((signedLPosAddrs s.1.2).card + 1),
              ∑ K₂ ∈ Finset.range ((signedLNegAddrs s.1.2).card + 1),
                (if pred K₁ K₂ then res_countWeight2 _ _ w_dir K₁ K₂ (ξs s g a) else 0) ≤
            supplyDensity (c := TC.Dat k) (2 * HP.m) g *
              ∑ s : S_t, ∑ K₁ ∈ Finset.range ((signedLPosAddrs s.1.2).card + 1),
                ∑ K₂ ∈ Finset.range ((signedLNegAddrs s.1.2).card + 1),
                  if pred K₁ K₂ then
                    ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                      (fun j => (rd j).toSignedL) = s.1.2 ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
                      (P_g g).mass rd
                  else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := αs s))]
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun K₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun K₂ _ => ?_
          by_cases hp' : pred K₁ K₂
          · simp only [if_pos hp']; exact hcw_mass s K₁ K₂
          · simp [hp']
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (supplyDensity_nonneg _ g))
        have hlaw_eq : ((P_g g).law.toOuterMeasure E_d).toReal =
            ∑ rd ∈ Finset.univ.filter (· ∈ E_d), (P_g g).mass rd := by
          rw [hlaw_filter, ENNReal.toReal_ofReal (Finset.sum_nonneg fun rd _ => (P_g g).mass_nonneg rd)]
        rw [hlaw_eq]
        have hdisj_sum : ∀ (s : S_t),
            ∑ K₁ ∈ Finset.range ((signedLPosAddrs s.1.2).card + 1),
              ∑ K₂ ∈ Finset.range ((signedLNegAddrs s.1.2).card + 1),
                (if pred K₁ K₂ then
                  ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                    (fun j => (rd j).toSignedL) = s.1.2 ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
                    (P_g g).mass rd
                else 0) ≤
            ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
              (fun j => (rd j).toSignedL) = s.1.2 ∧ rd ∈ E_d), (P_g g).mass rd := fun s => by
          calc _ ≤ ∑ K₁ ∈ Finset.range ((signedLPosAddrs s.1.2).card + 1),
                  ∑ K₂ ∈ Finset.range ((signedLNegAddrs s.1.2).card + 1),
                    ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                      (fun j => (rd j).toSignedL) = s.1.2 ∧ rd ∈ E_d ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
                      (P_g g).mass rd :=
                Finset.sum_le_sum fun K₁ _ => Finset.sum_le_sum fun K₂ _ => by
                  by_cases hp' : pred K₁ K₂
                  · simp only [if_pos hp']
                    exact Finset.sum_le_sum_of_subset_of_nonneg
                      (fun rd hrd => by
                        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hrd).2
                        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hinc s K₁ K₂ hp' rd h1 h2 h3, h2, h3⟩)
                      (fun _ _ _ => (P_g g).mass_nonneg _)
                  · simp only [if_neg hp']
                    exact Finset.sum_nonneg fun _ _ => (P_g g).mass_nonneg _
            _ ≤ ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                  (fun j => (rd j).toSignedL) = s.1.2 ∧ rd ∈ E_d), (P_g g).mass rd := by
                simp_rw [Finset.sum_filter]
                simp_rw [Finset.sum_comm (s := Finset.range ((signedLNegAddrs s.1.2).card + 1))]
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun rd _ => ?_
                by_cases hr : (fun j => (rd j).toSignedL) = s.1.2
                · by_cases he : rd ∈ E_d
                  · simp only [hr, he, true_and, if_true]
                    calc _ ≤ ∑ k ∈ Finset.range ((signedLPosAddrs s.1.2).card + 1),
                            if signedLHitPos rd = k then (P_g g).mass rd else 0 := by
                              refine Finset.sum_le_sum fun k _ => ?_
                              by_cases hk : signedLHitPos rd = k
                              · simp only [hk, true_and, if_true, Finset.sum_ite_eq]
                                split <;> first | exact le_rfl | exact (P_g g).mass_nonneg rd
                              · simp [hk]
                      _ ≤ _ := by
                        rw [Finset.sum_ite_eq]
                        split <;> first | exact le_rfl | exact (P_g g).mass_nonneg rd
                  · simp [he]
                · simp [hr]
        calc ∑ s : S_t, _ ≤ ∑ s : S_t, ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                (fun j => (rd j).toSignedL) = s.1.2 ∧ rd ∈ E_d), (P_g g).mass rd :=
              Finset.sum_le_sum fun s _ => hdisj_sum s
          _ = ∑ rd ∈ Finset.univ.biUnion (fun s : S_t => Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                (fun j => (rd j).toSignedL) = s.1.2 ∧ rd ∈ E_d)), (P_g g).mass rd :=
              (Finset.sum_biUnion fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun rd h1 h2 => by
                have he2 : s₁.1.2 = s₂.1.2 := (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1
                have he1 : s₁.1.1 = s₂.1.1 := (hsample s₁ rd (Finset.mem_filter.mp h1).2.1).symm.trans
                  (hsample s₂ rd (Finset.mem_filter.mp h2).2.1)
                exact hne (Subtype.ext (Prod.ext he1 he2))).symm
          _ ≤ ∑ rd ∈ Finset.univ.filter (· ∈ E_d), (P_g g).mass rd :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun rd hrd => by
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hrd ⊢
                obtain ⟨_, _, h2⟩ := hrd; exact h2)
                (fun _ _ _ => (P_g g).mass_nonneg _)
      have hT1 := hsum_ev (fun K₁ K₂ => B_tot < (K₁ : ℝ) + K₂) E_tot_d fun s K₁ K₂ hlt rd hr_to hK1 hK2 => by
        refine ⟨by rw [Set.mem_setOf_eq, (hdir_sum rd).1, hK1, hK2]; exact hlt, ?_⟩
        have hr_s := hsample s rd hr_to
        change (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40; rw [hr_s]; exact s.2.1
      have hT2 := hsum_ev (fun K₁ K₂ => B_diff < |(K₁ : ℝ) - K₂|) E_diff_d fun s K₁ K₂ hlt rd hr_to hK1 hK2 => by
        refine ⟨by rw [Set.mem_setOf_eq, (hdir_sum rd).2, hK1, hK2]; exact hlt, ?_⟩
        have hr_s := hsample s rd hr_to
        change (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40; rw [hr_s]; exact s.2.1
      have hT3 : ∑ q : S_all, ∑ i, ‖ξs q.1 g q.2 i‖ ^ 2 ≤ supplyDensity (c := TC.Dat k) (2 * HP.m) g := by
        rw [Fintype.sum_sigma]
        calc ∑ s : S_t, ∑ a : αs s, ∑ i, ‖ξs s g a i‖ ^ 2
            ≤ ∑ s : S_t, ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1) ω‖ ^ 2 :=
              Finset.sum_le_sum fun s _ => hξ_le s g
          _ ≤ supplyDensity (c := TC.Dat k) (2 * HP.m) g := by
              calc _ ≤ ∑ r : SampleSeq P.L des, ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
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
                    Finset.sum_congr rfl fun r _ => sum_normSq_signedLOut_fiber _ _ des HP.a HP.a_pos.le hlam0
                      (by linarith) hbd (normSupplyM_isHermitian g) (norm_normSupplyM_le_one g) mask r (rf g r)
                _ = supplyDensity (c := TC.Dat k) (2 * HP.m) g := hrf_mass g
      have hfin_eq : ∀ E_d, ENNReal.ofReal (((P_g g).law.toOuterMeasure E_d).toReal) = (P_g g).law.toOuterMeasure E_d := fun E_d =>
        ENNReal.ofReal_toReal (((P_g g).toOuterMeasure_le_one E_d).trans_lt (by norm_num)).ne
      rw [hLHS_eq]
      refine (ENNReal.ofReal_le_ofReal (hmix.trans (add_le_add (add_le_add hT1 hT2)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT3 (by norm_num)) (Real.exp_pos _).le)))).trans_eq ?_
      rw [show supplyDensity (c := TC.Dat k) (2 * HP.m) g * ((P_g g).law.toOuterMeasure E_tot_d).toReal +
            supplyDensity (c := TC.Dat k) (2 * HP.m) g * ((P_g g).law.toOuterMeasure E_diff_d).toReal +
            4 * supplyDensity (c := TC.Dat k) (2 * HP.m) g *
              Real.exp (-(min (t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)) t_gam / 4)) =
          supplyDensity (c := TC.Dat k) (2 * HP.m) g *
            (((P_g g).law.toOuterMeasure E_tot_d).toReal + ((P_g g).law.toOuterMeasure E_diff_d).toReal +
              4 * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)) t_gam / 4))) by ring,
        ENNReal.ofReal_mul (supplyDensity_nonneg _ g),
        ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity),
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hfin_eq, hfin_eq]
    · -- For negative u the exponential error alone dominates the total mass.
      have ht : t_gam ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hCupos.le (not_le.mp hu).le)
          (Real.sqrt_nonneg _)
      let a := t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)
      have hm : min a t_gam ≤ 0 := (min_le_right _ _).trans ht
      have h4 : (1 : ℝ) ≤ 4 * Real.exp (-(min a t_gam / 4)) := by
        have h1 : 1 ≤ Real.exp (-(min a t_gam / 4)) := by
          rw [← Real.exp_zero, Real.exp_le_exp]; linarith
        linarith
      have h4' := ENNReal.ofReal_le_ofReal h4
      rw [ENNReal.ofReal_one] at h4'
      refine hpt_total.trans ?_
      exact (mul_one _).symm.le.trans (mul_le_mul_right (h4'.trans le_add_self) _)
  have hLHS_m : μ_t ({ω | B_diff + 2 * t_gam < |reQuad ((gaussD ω.2.2.1)ᵀ - (gaussD ω.2.2.2)ᵀ) z|} ∩ G_t) =
      ∫⁻ g, ∑ s : S_t, ∫⁻ p in E_p, ENNReal.ofReal (dt s g p) ∂μP2 ∂cgaussPi (TC.Dat k × TC.Dat k) := by
    have heq_set : {ω : Ω_t | B_diff + 2 * t_gam < |reQuad ((gaussD ω.2.2.1)ᵀ - (gaussD ω.2.2.2)ᵀ) z|} ∩ G_t =
        {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true} := by
      ext ω; simp [E_p, G_t, hreQuad_eq]
    rw [heq_set]
    have hm_some : Measurable (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) :=
      ((Measurable.of_discrete (f := (some : S_t → Option S_t))).comp measurable_fst).prodMk measurable_snd
    have hm_none : Measurable (fun g : TC.Dat k × TC.Dat k → ℂ => ((none, g, (0, 0)) : Ω_t)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hS_meas : MeasurableSet {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true} :=
      (hEp_meas.preimage (measurable_snd.comp measurable_snd)).inter hGt_meas
    have hpre_meas : MeasurableSet ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true}) :=
      hm_some hS_meas
    have hpad0 : ν_pad {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true} = 0 := by
      rw [hν_p, Measure.map_apply hm_none hS_meas]
      have : (fun g : TC.Dat k × TC.Dat k → ℂ => ((none, g, (0, 0)) : Ω_t)) ⁻¹' {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true} = ∅ := by
        ext g
        change ((0, 0) ∈ E_p ∧ false = true) ↔ False
        simp
      simp [this]
    have hind_m : Measurable (Set.indicator ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true})
        (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2))) :=
      (measurable_from_prod_countable_right fun s => (hdt_cont s).measurable.ennreal_ofReal).indicator hpre_meas
    have hslice_m : ∀ s : S_t, Measurable (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        Set.indicator ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
          (some q.1, q.2.1, q.2.2)) ⁻¹' {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true})
          (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)) (s, gp)) := fun s =>
      hind_m.comp (measurable_const.prodMk measurable_id)
    rw [show μ_t = ν_good + ν_pad from rfl, Measure.add_apply, hpad0, add_zero,
      hν_g, Measure.map_apply hm_some hS_meas, withDensity_apply _ hpre_meas]
    rw [← lintegral_indicator hpre_meas,
      lintegral_prod _ hind_m.aemeasurable, lintegral_count]
    refine Eq.trans (tsum_congr fun s => lintegral_prod _ (hslice_m s).aemeasurable) ?_
    rw [← lintegral_tsum fun s => (hslice_m s).lintegral_prod_right'.aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [tsum_fintype]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← lintegral_indicator hEp_meas]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    let B := (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' {ω : Ω_t | ω.2.2 ∈ E_p ∧ ω.1.isSome = true}
    by_cases hp : p ∈ E_p
    · have h : (s, g, p) ∈ B := ⟨hp, rfl⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hp]
    · have h : (s, g, p) ∉ B := fun h' => hp h'.1
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hp]
  have hlaw_meas : ∀ E_d : Set (Fin P.L → SignedLDirRec des),
      Measurable fun g => (P_g g).law.toOuterMeasure E_d := fun E_d => by
    have : (fun g => (P_g g).law.toOuterMeasure E_d) = fun g =>
        ENNReal.ofReal (∑ rd ∈ Finset.univ.filter (· ∈ E_d), (P_g g).mass rd) := funext fun g => by
      exact hlaw_filter g E_d
    rw [this]; exact (Finset.measurable_sum _ fun rd _ => hP_meas rd).ennreal_ofReal
  have hbound_enn : μ_t ({ω | B_diff + 2 * t_gam < |reQuad ((gaussD ω.2.2.1)ᵀ - (gaussD ω.2.2.2)ᵀ) z|} ∩ G_t) ≤
      (∫⁻ g, ((P_g g).law.toOuterMeasure E_tot_d + (P_g g).law.toOuterMeasure E_diff_d)
        ∂supplyMeasure (c := TC.Dat k) (2 * HP.m)) +
      ENNReal.ofReal (4 * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)) t_gam / 4))) := by
    rw [hLHS_m]
    calc _ ≤ ∫⁻ g, ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) *
            ((P_g g).law.toOuterMeasure E_tot_d + (P_g g).law.toOuterMeasure E_diff_d +
              ENNReal.ofReal (4 * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)) t_gam / 4))))
            ∂cgaussPi (TC.Dat k × TC.Dat k) := lintegral_mono hpt_g
      _ = ∫⁻ g, ((P_g g).law.toOuterMeasure E_tot_d + (P_g g).law.toOuterMeasure E_diff_d +
            ENNReal.ofReal (4 * Real.exp (-(min (t_gam ^ 2 / ((Fintype.card (TC.Dat k) : ℝ) + B_tot)) t_gam / 4))))
            ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) := by
          have hsd : supplyMeasure (c := TC.Dat k) (2 * HP.m) =
              (cgaussPi (TC.Dat k × TC.Dat k)).withDensity
                fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) :=
            supplyMeasure_eq_withDensity _
          rw [hsd]
          exact (lintegral_withDensity_eq_lintegral_mul (cgaussPi (TC.Dat k × TC.Dat k))
            (continuous_supplyDensity (2 * HP.m)).measurable.ennreal_ofReal
            (((hlaw_meas E_tot_d).add (hlaw_meas E_diff_d)).add measurable_const)).symm
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hrhs_fin : ∫⁻ g, ((P_g g).law.toOuterMeasure E_tot_d + (P_g g).law.toOuterMeasure E_diff_d)
      ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) ≠ ⊤ := by
    refine ne_of_lt ((lintegral_mono fun g => add_le_add
      ((P_g g).toOuterMeasure_le_one E_tot_d)
      ((P_g g).toOuterMeasure_le_one E_diff_d)).trans_lt ?_)
    rw [lintegral_const, measure_univ, mul_one]; norm_num
  rw [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hrhs_fin, ENNReal.ofReal_ne_top⟩) hbound_enn).trans_eq
    (by rw [ENNReal.toReal_add hrhs_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)])


end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp
