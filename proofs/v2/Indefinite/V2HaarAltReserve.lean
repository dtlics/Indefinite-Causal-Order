import Indefinite.V2HaarAltSupply
import Indefinite.V2HaarAltHistory
import Indefinite.V2HaarSampled

/-!
Input budget for the counter run with the sampled inverse at B. The estimate is
averaged over records and the Gaussian supply, as required before the reserve tail
estimate is integrated. No bound on arbitrary vectors at a fixed record is used.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp.Sampled
open Indefinite.LApp.LAppDerivUVAAux
noncomputable section
variable {k D : ℕ}

set_option maxHeartbeats 3200000 in
/-- Transfer ordinary coherent counting to the recorded Gaussian supply experiment. -/
theorem alt_sum_J_ord_le
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k) :
    let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
      ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
        (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let F (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
      ∑ r : SampleSeq P.L des, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
    Integrable F (cgaussPi (TC.Dat k × TC.Dat k)) ∧
      (∫ g, F g ∂cgaussPi (TC.Dat k × TC.Dat k)) ≤ 11000 / cs.lam * HP.b := by
  intro w_vec rf rL hrL F
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  obtain ⟨L₀, _, hL₀_w, hL₀_U⟩ := exists_supHist_supplyMaps P S p false h₀ θ
    (show countSide P false ≤ HP.m from hc.countA_le) (LC.basisInput S true) P.L le_rfl
  let B (r : SampleSeq P.L des) :=
    Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none)
  let M (r : SampleSeq P.L des) (t : Fin P.L) := transJRef P rL hrL des HP.a t r
  let A (r : SampleSeq P.L des) (t : Fin P.L) :=
    M r t * (envRegOpRE t (ordPairOp (k := k) (P.pattern t) 1) * devOutRef (LC.Ref k) P.L des r)
  let L (r : SampleSeq P.L des) (t : Fin P.L) (d : Fin (HP.m + 1)) :=
    LC.lift P (A r t) * (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ d)
  let G (r : SampleSeq P.L des) (t : Fin P.L) (g : TC.Dat k × TC.Dat k → ℂ) :=
    ∑ y, ‖(supplyIso (L r t) *ᵥ w_vec g) y‖ ^ 2
  let H (r : SampleSeq P.L des) (t : Fin P.L) (U : LC.U (LC.Bits k)) :=
    ∑ x, ‖supplyHist (L r t) (U : CMatrix (TC.Dat k)) x‖ ^ 2
  have hF : F = fun g => ∑ r, ∑ t ∈ B r, G r t g := by
    funext g
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
      alt_reindex_record P S des HP h₀ θ L₀ hL₀_w (w_vec g) (M r t) r t
  have hG : ∀ r t, Integrable (G r t) (cgaussPi (TC.Dat k × TC.Dat k)) :=
    fun r t => integrable_supplyIso (L r t)
  have hH : ∀ r t, Integrable (H r t) (QIT.unitaryHaarMeasure (a := LC.Bits k)) :=
    fun r t => integrable_supplyHist (L r t)
  have heq : ∀ r t, (∫ g, G r t g ∂cgaussPi (TC.Dat k × TC.Dat k)) =
      ∫ U, H r t U ∂QIT.unitaryHaarMeasure (a := LC.Bits k) :=
    fun r t => integral_supplyIso_eq_integral_supplyHist (L r t)
  have hplain : ∀ U, ∑ r, ∑ t ∈ B r, H r t U ≤ 11000 / cs.lam * HP.b := by
    intro U
    let oL := TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)
    let hoL : oL.Lawful := TC.Lens.Lawful.empty
    let VA := LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)
    let VB := LC.boxB2 S θ
    have hL : P.L ≤ 2 * HP.m := by
      have := P.countA_add_countB
      have := HP.ℓ_le_m
      have := hc.countA_le
      have := hc.countB_le
      omega
    have hL₀ : supplyHist L₀ (U : CMatrix (TC.Dat k)) =
        LC.history P VA VB (LC.basisInput S true) P.L := by
      simpa only [if_pos rfl] using hL₀_U U
    have hcoh := alt_plain_J_ord_le P oL rL hoL hrL des HP hL hlam VA VB
      (LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) 0 0 (setThetaU θ h₀ U))
      (LC.boxB2_iso S θ) (LC.basisInput S true) (LC.basisInput_norm S true)
    refine le_trans (le_of_eq ?_) hcoh
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    have hpure := alt_plain_record P des L₀ U VA VB (LC.basisInput S true) hL₀ (M r t) r t
    change supplyHist (L r t) (U : CMatrix (TC.Dat k)) = liftRE P (transJRef P rL hrL des HP.a t r) *ᵥ
      (ordSideOp P (LC.Ref k) k t *ᵥ recFinal P des VA VB (LC.basisInput S true) r) at hpure
    rw [lift_transJRef P oL rL hoL hrL] at hpure
    dsimp only [H]
    rw [hpure]
    rfl
  rw [hF]
  refine ⟨integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hG r t, ?_⟩
  calc (∫ g, ∑ r, ∑ t ∈ B r, G r t g ∂cgaussPi (TC.Dat k × TC.Dat k))
      = ∫ U, ∑ r, ∑ t ∈ B r, H r t U ∂QIT.unitaryHaarMeasure (a := LC.Bits k) := by
        rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hG r t,
          integral_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hH r t]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum _ fun t _ => hG r t, integral_finsetSum _ fun t _ => hH r t]
        exact Finset.sum_congr rfl fun t _ => heq r t
    _ ≤ ∫ _U, 11000 / cs.lam * HP.b ∂QIT.unitaryHaarMeasure (a := LC.Bits k) :=
        integral_mono
          (integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hH r t)
          (integrable_const _) hplain
    _ = _ := by simp

end
end Indefinite.LApp.Sampled
