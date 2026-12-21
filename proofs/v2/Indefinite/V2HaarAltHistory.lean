import Indefinite.LAppDerivUSupport
import Indefinite.LAppDerivGA

/-! Recorded output costs and linear maps on the supply history. -/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp.Sampled
open Indefinite.LApp.LAppDerivUVAAux
noncomputable section
variable {k D : ℕ}

set_option maxHeartbeats 1600000 in
/-- Coherent counting in an ordinary normalized run with the literal input filter. -/
theorem alt_plain_J_ord_le {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let rf (r : SampleSeq P.L des) := recFinal P des VA VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
      ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
        11000 / cs.lam * HP.b := by
  intro ℛ rf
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
  have hcoh_le : (2304 / cs.lam + 1169568) * HP.b + 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) ≤
      11000 / cs.lam * HP.b := by
    have hinv : 160 ≤ 1 / cs.lam := (le_div_iff₀ hlam_pos).mpr (by linarith)
    have hexp_le : Real.exp (-(5 / 4 : ℝ) * HP.b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hconst : (1169568 + 70272 : ℝ) ≤ 8696 * (1 / cs.lam) := by linarith
    have heq : 11000 / cs.lam * HP.b = (2304 * (1 / cs.lam) + 8696 * (1 / cs.lam)) * HP.b := by ring
    rw [heq, show 2304 / cs.lam = 2304 * (1 / cs.lam) by ring]
    have hexp_b : 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) ≤ 70272 * HP.b := by nlinarith
    nlinarith
  exact hcoh'.trans hcoh_le

set_option maxHeartbeats 1600000 in
/-- A fixed postprocessing matrix does not disturb the unused-pair index. -/
private theorem alt_reindex
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (h₀ : Fin 2) (θ : LC.Theta2 k)
    (L₀ : (c_cnt : Fin (HP.m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (hL₀ : ∀ (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ) (ω),
      LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m) (supInitVec HP.m (LC.basisInput S true) w) P.L ω =
        (supplyIso L₀ *ᵥ w) ((supOmegaEquiv P k HP.m).symm ω))
    (w_vec : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ)
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P M *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec) y‖ ^ 2 =
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P M *ᵥ
        (LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
            (supInitVec HP.m (LC.basisInput S true) w_vec) P.L)) ω‖ ^ 2 := by
  letI : DecidableEq (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) := Classical.decEq _
  let eOut : (Σ c_cnt : Fin (HP.m + 1),
      LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ×
        QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c_cnt)) ≃
      LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) :=
    { toFun := fun s => (s.2.1.1, (s.2.1.2.1, ⟨s.1, s.2.2⟩), s.2.1.2.2)
      invFun := fun ω => ⟨ω.2.1.2.1, ((ω.1, ω.2.1.1, ω.2.2), ω.2.1.2.2)⟩
      left_inv := fun ⟨_, ⟨⟨_, _, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩, _⟩ => rfl }
  have hreind : ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P M *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec) y‖ ^ 2 =
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P M *ᵥ
        (LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
            (supInitVec HP.m (LC.basisInput S true) w_vec) P.L)) ω‖ ^ 2 := by
    rw [← Equiv.sum_comp eOut.symm]
    refine Finset.sum_congr rfl fun ⟨x, ⟨r, sr⟩, e⟩ _ => ?_
    congr 2
    rw [show (fun c_cnt => LC.lift P M *
        (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) =
      fun c_cnt => (LC.lift P M *
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) * L₀ c_cnt from
      funext fun _ => (Matrix.mul_assoc _ _ _).symm, supplyIso_mul_left]
    simp only [eOut, Equiv.coe_fn_symm_mk]
    have hL_eq : ∀ ω', (supplyIso L₀ *ᵥ w_vec) ⟨sr.1, (ω', sr.2)⟩ =
        LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
          (supInitVec HP.m (LC.basisInput S true) w_vec) P.L (ω'.1, (ω'.2.1, sr), ω'.2.2) :=
      fun ω' => (hL₀ w_vec (ω'.1, (ω'.2.1, sr), ω'.2.2)).symm
    simp_rw [hL_eq]
    rw [Matrix.mulVec_mulVec]
    have hcomm : supA_liftSupRE (m := HP.m) P M *
        LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) =
      Matrix.of fun ω₁ ω₂ =>
        if ω₁.2.1.2 = ω₂.2.1.2 then
          (LC.lift P M *
            LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) (ω₁.1, ω₁.2.1.1, ω₁.2.2)
            (ω₂.1, ω₂.2.1.1, ω₂.2.2)
        else 0 := by
      ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, supA_liftSupRE, LC.postOp, LC.lift,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [if_true]
        let emb : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) →
            LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) :=
          fun q => (q.1, (q.2.1, s₁), q.2.2)
        have hemb : Function.Injective emb := fun a b h => by
          dsimp only [emb] at h
          rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h21, h22⟩
          exact Prod.ext h1 (Prod.ext (Prod.mk.inj h21).1 h22)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image (fun a _ b _ h => hemb h)]
          refine Finset.sum_congr rfl fun ⟨xm, rm, em⟩ _ => ?_
          dsimp only [emb]
          by_cases hx : x₁ = xm <;> by_cases hr : r₁ = rm <;> by_cases he : e₁ = em <;>
            simp [hx, hr, he, Prod.mk.injEq]
        · intro ⟨xm, ⟨rm, sm⟩, em⟩ _ hnot
          have hne : s₁ ≠ sm := fun h => hnot (Finset.mem_image.2
            ⟨(xm, rm, em), Finset.mem_univ _, by subst h; rfl⟩)
          simp [hne]
      · rw [if_neg hs]; refine Finset.sum_eq_zero fun ⟨xm, ⟨rm, sm⟩, em⟩ _ => ?_
        by_cases h1 : s₁ = sm
        · subst h1; simp [Prod.mk.injEq, hs]
        · simp [h1]
    rw [hcomm]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    let emb : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) →
        LC.Omega P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) :=
      fun q => (q.1, (q.2.1, sr), q.2.2)
    have hemb : Function.Injective emb := fun a b h => by
      dsimp only [emb] at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h21, h22⟩
      exact Prod.ext h1 (Prod.ext (Prod.mk.inj h21).1 h22)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a _ b _ h => hemb h)]
      exact Finset.sum_congr rfl fun _ _ => by simp [emb]
    · intro ⟨xm, ⟨rm, sm⟩, em⟩ _ hnot
      have hne : sr ≠ sm := fun h => hnot (Finset.mem_image.2
        ⟨(xm, rm, em), Finset.mem_univ _, by subst h; rfl⟩)
      simp [hne]
  exact hreind

set_option maxHeartbeats 1600000 in
/-- Re-index a measured postprocessing cost without any moment assumption on the filter. -/
theorem alt_reindex_record
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (h₀ : Fin 2) (θ : LC.Theta2 k)
    (L₀ : (c_cnt : Fin (HP.m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (hL₀ : ∀ (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ) (ω),
      LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m) (supInitVec HP.m (LC.basisInput S true) w) P.L ω =
        (supplyIso L₀ *ᵥ w) ((supOmegaEquiv P k HP.m).symm ω))
    (w_vec : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ)
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (r : SampleSeq P.L des) (t : Fin P.L) :
    let rf (s : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w_vec) s P.L
    let A := M * (envRegOpRE t (ordPairOp (k := k) (P.pattern t) 1) * devOutRef (LC.Ref k) P.L des r)
    ∑ ω, ‖(supA_liftSupRE (m := HP.m) P M *ᵥ
      (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 =
    ∑ y, ‖(supplyIso (fun c_cnt => LC.lift P A *
      (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec) y‖ ^ 2 := by
  intro rf A
  have hdev_eq : ∀ r : SampleSeq P.L des,
      devOut P (LC.Ref k × SupRem k HP.m) (sampleDevice P.L des) r =
        supA_liftSupRE (m := HP.m) P (devOutRef (LC.Ref k) P.L des r) := fun r => by
    ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
    simp only [devOut, devOutRef, supA_liftSupRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : s₁ = s₂ <;> by_cases h3 : r₁ = r₂ <;>
      simp [h1, h2, h3, sampleDevice]
  have hrf_eq : ∀ r : SampleSeq P.L des,
      devOut P (LC.Ref k × SupRem k HP.m) (sampleDevice P.L des) r *ᵥ
        (LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
            (supInitVec HP.m (LC.basisInput S true) w_vec) P.L) = rf r := fun r => by
    exact LAppDerivGAAux.devOut_finalWith_eq P des (supSlotMatrix P S p false h₀ θ HP.m)
      (fun j i hij N => by
        rw [← supA_liftSupRE_envRegOpRE P i N]
        exact commute_supA_liftSupRE_slotOp_of_lt P S p h₀ θ hij
          (LAppDerivGAAux.suppLERE_envRegOpRE i N))
      (supInitVec HP.m (LC.basisInput S true) w_vec) r
  rw [alt_reindex P S HP h₀ θ L₀ hL₀ w_vec A]
  dsimp only [A]
  rw [supA_liftSupRE_mul, supA_liftSupRE_mul, supA_liftSupRE_envRegOpRE, ← hdev_eq r,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrf_eq r]
  rfl

/-- The same measured postprocessing of the ordinary history. -/
theorem alt_plain_record
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {m : ℕ}
    (L₀ : (c_cnt : Fin (m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (U : Matrix.unitaryGroup (TC.Dat k) ℂ) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    (hL : supplyHist L₀ (U : CMatrix (TC.Dat k)) = LC.history P VA VB ψ P.L)
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (r : SampleSeq P.L des) (t : Fin P.L) :
    let A := M * (envRegOpRE t (ordPairOp (k := k) (P.pattern t) 1) * devOutRef (LC.Ref k) P.L des r)
    supplyHist (fun c_cnt => LC.lift P A *
      (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) (U : CMatrix (TC.Dat k)) =
    liftRE P M *ᵥ (ordSideOp P (LC.Ref k) k t *ᵥ recFinal P des VA VB ψ r) := by
  intro A
  have hmat : supplyHist (fun c_cnt => LC.lift P A *
      (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) (U : CMatrix (TC.Dat k)) =
      LC.lift P A *ᵥ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supplyHist L₀ (U : CMatrix (TC.Dat k))) := by
    simp only [supplyHist, supplyHistPart, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  rw [hmat, hL, ← LC.final_def]
  change liftRE P (M * (envRegOpRE t (ordPairOp (k := k) (P.pattern t) 1) *
    devOutRef (LC.Ref k) P.L des r)) *ᵥ _ = _
  rw [LAppDerivGAAux.liftRE_mul_eq, LAppDerivGAAux.liftRE_mul_eq, lift_envRegOpRE,
    lift_devOutRef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [recFinal, devFinal_eq]
  rfl

end
end Indefinite.LApp.Sampled
