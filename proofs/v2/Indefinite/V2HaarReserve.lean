import Indefinite.V2HaarReserveRun
import Indefinite.V2HaarReserveCount
import Indefinite.V2HaarSampled

/-! # The B count in an A-supply derivative

The squared norms with the sampled filter are controlled after summing over the
common record. The argument is pointwise in the supply vector, hence applies to
each Gaussian draw before integration.
-/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

theorem lift_eq (P : Proto D) (k m : ℕ)
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (b : Bool) (x y : Done P k m) :
    liftRE (aug P k m) M (eDone P k m (b,x)) (eDone P k m (false,y)) =
      if b = false then supA_liftSupRE (m := m) P M x y else 0 := by
  rw [liftRE_apply]
  rcases x with ⟨⟨d,u⟩,⟨r,s⟩,e⟩
  rcases y with ⟨⟨d',u'⟩,⟨r',s'⟩,e'⟩
  change (if (d,u,b,s) = (d',u',false,s') then M (r,e) (r',e') else 0) = _
  cases b <;> simp [supA_liftSupRE, and_assoc]

set_option maxHeartbeats 850000 in
theorem test_eq (P : Proto D) (m : ℕ) (des : Design (TC.Dat k)) (a : ℝ)
    (r : SampleSeq P.L des) (t : Fin P.L) (v : Done P k m → ℂ) :
    let oL := TC.Lens.empty (α := IOReg D × (aug P k m).Junk) (V := TC.Dat k)
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    Sampled.transJOut (aug P k m) oL rL TC.Lens.Lawful.empty hrL des a .ref t r *ᵥ
        (ordSideOp (aug P k m) (LC.Ref k) k t *ᵥ pad (eDone P k m) v) =
      pad (eDone P k m) (supA_liftSupRE (m := m) P (Sampled.transJRef P rL hrL des a t r) *ᵥ
        (ordSideOp P (LC.Ref k × SupRem k m) k t *ᵥ v)) := by
  intro oL rL hrL
  have hOrd : ordSideOp (aug P k m) (LC.Ref k) k t *ᵥ pad (eDone P k m) v =
      pad (eDone P k m) (ordSideOp P (LC.Ref k × SupRem k m) k t *ᵥ v) :=
    pad_mul _ _ _ _ _ (env_out_eq P k m t (ordPairOp (P.pattern t) 1))
  rw [hOrd]
  rw [← Sampled.lift_transJRef]
  exact pad_mul _ _ _ _ _ (lift_eq P k m (Sampled.transJRef P rL hrL des a t r))

end
end Indefinite.LApp.Sampled.Reserve

namespace Indefinite.LApp.Sampled
open Indefinite.LApp.LAppDerivUVAAux Reserve
noncomputable section
variable {k D : ℕ}

set_option maxHeartbeats 1800000 in
/-- The sampled input count on the actual supply histories, for arbitrary supply state. -/
theorem derivU_h_bounded_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (_hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ) :
    let rf (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w) r P.L
    ∑ r : SampleSeq P.L des,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
            (Indefinite.LApp.Sampled.transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (11000 * HP.b / cs.lam) * ∑ x, ‖w x‖ ^ 2 := by
  intro rf
  let ψ := supInitVec HP.m (LC.basisInput S true) w
  have hψ : ∀ x : IOReg D × (LC.Ref k × SupRem k HP.m), x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩ ∨ ψ x = 0 := fun x => by
    by_cases hx : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩
    · exact Or.inl hx
    · exact Or.inr (dif_neg hx)
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  let oL := TC.Lens.empty (α := IOReg D × (aug P k HP.m).Junk) (V := TC.Dat k)
  have hbound := countCost_le (aug P k HP.m) oL (uvRefDataLens k) TC.Lens.Lawful.empty
    TC.Lens.Lawful.whole.fst.snd des HP (ABox (A S p h₀ θ HP.m)) (BBox (LC.boxB2 S θ) HP.m)
    hL hlam (ABox_iso _ (A_gram S hp h₀ θ HP.m)) (BBox_iso _ _ (LC.boxB2_iso S θ))
    (pad (eIn D k HP.m) ψ)
  rw [pad_norm, show (∑ x, ‖ψ x‖ ^ 2) = ∑ x, ‖w x‖ ^ 2 from supInit_norm S HP.m w] at hbound
  refine le_trans (le_of_eq ?_) hbound
  unfold countCost
  dsimp only
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Reserve.final_eq P S des p h₀ θ HP.m hc.countA_le ψ hψ r]
  have he := test_eq P HP.m des HP.a r t (rf r)
  dsimp only at he
  exact ((congrArg (fun z : Done' P k HP.m → ℂ => ∑ x, ‖z x‖ ^ 2) he).trans
    (pad_norm (eDone P k HP.m) _)).symm

end
end Indefinite.LApp.Sampled
