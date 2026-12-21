import Indefinite.V2HaarUSupport
import Indefinite.V2HaarSupplyDefs

/-! # Exceptional histories in the sampled U variation -/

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

set_option maxHeartbeats 3600000 in
/-- Step 2+3 of `derivU_h_sq_le`: push `devOut` past `supplyIso`, apply
`devOut_conjTranspose_sum_mulVec_normSq_le` and `sum_normSq_B_orth_eq_sup_of_le`, and factor out
`max 1 ‖supplyM g‖`. -/
theorem derivU_h_step23_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2)
    (θ : LC.Theta2 k)
    (L₀ : (c_cnt : Fin (HP.m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (hL₀ : ∀ (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ) (ω),
      LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m) (supInitVec HP.m (LC.basisInput S true) w) P.L ω =
        (supplyIso L₀ *ᵥ w) ((supOmegaEquiv P k HP.m).symm ω))
    (g : TC.Dat k × TC.Dat k → ℂ) :
    let w_vec := ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w_vec) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P (derivUMap P des HP.a HP.a (supplyM g)) *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec) y‖ ^ 2 ≤
      4 * (max 1 ‖supplyM g‖) ^ 2 *
        ∑ r : SampleSeq P.L des,
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des HP.a t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 := by
  intro w_vec rf rL hrL
  letI : DecidableEq (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) := Classical.decEq _
  let θ_val := HP.a
  let eOut : (Σ c_cnt : Fin (HP.m + 1),
      LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ×
        QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c_cnt)) ≃
      LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) :=
    { toFun := fun s => (s.2.1.1, (s.2.1.2.1, ⟨s.1, s.2.2⟩), s.2.1.2.2)
      invFun := fun ω => ⟨ω.2.1.2.1, ((ω.1, ω.2.1.1, ω.2.2), ω.2.1.2.2)⟩
      left_inv := fun ⟨_, ⟨⟨_, _, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩, _⟩ => rfl }
  have hreind : ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P (derivUMap P des HP.a θ_val (supplyM g)) *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec) y‖ ^ 2 =
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (derivUMap P des HP.a θ_val (supplyM g)) *ᵥ
        (LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
            (supInitVec HP.m (LC.basisInput S true) w_vec) P.L)) ω‖ ^ 2 := by
    rw [← Equiv.sum_comp eOut.symm]
    refine Finset.sum_congr rfl fun ⟨x, ⟨r, sr⟩, e⟩ _ => ?_
    congr 2
    rw [show (fun c_cnt => LC.lift P (derivUMap P des HP.a θ_val (supplyM g)) *
        (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) =
      fun c_cnt => (LC.lift P (derivUMap P des HP.a θ_val (supplyM g)) *
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) * L₀ c_cnt from
      funext fun _ => (Matrix.mul_assoc _ _ _).symm, supplyIso_mul_left]
    simp only [eOut, Equiv.coe_fn_symm_mk]
    have hL_eq : ∀ ω', (supplyIso L₀ *ᵥ w_vec) ⟨sr.1, (ω', sr.2)⟩ =
        LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
          (supInitVec HP.m (LC.basisInput S true) w_vec) P.L (ω'.1, (ω'.2.1, sr), ω'.2.2) :=
      fun ω' => (hL₀ w_vec (ω'.1, (ω'.2.1, sr), ω'.2.2)).symm
    simp_rw [hL_eq]
    rw [Matrix.mulVec_mulVec]
    have hcomm : supA_liftSupRE (m := HP.m) P (derivUMap P des HP.a θ_val (supplyM g)) *
        LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) =
      Matrix.of fun ω₁ ω₂ =>
        if ω₁.2.1.2 = ω₂.2.1.2 then
          (LC.lift P (derivUMap P des HP.a θ_val (supplyM g)) *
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
  rw [hreind]
  haveI : Nonempty (Fin 2 × Fin D) := ⟨(0, S.e.symm (Sum.inl (TC.Path.zero, 0, fun _ => 0)))⟩
  let A₀ (t : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix ((LC.Ref k × SupRem k HP.m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    matSup (m := HP.m) P (transJRef P rL hrL des θ_val t r * LtRef P rL hrL des HP.a (normSupplyM g) t r)
  let M_g (t : Fin P.L) (r : SampleSeq P.L des) :=
    transJRef P rL hrL des θ_val t r * LtRef P rL hrL des HP.a (supplyM g) t r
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
    let devPref (t : ℕ) : CMatrix (LC.Omega P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
      Matrix.of fun ω' ω =>
        if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
          ∏ j : Fin P.L, if j.1 < t then regKraus des (r j) (ω'.2.2 j) (ω.2.2 j)
            else (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (ω'.2.2 j) (ω.2.2 j)
        else 0
    have hdevPref_step : ∀ (t : ℕ) (ht : t < P.L),
        devPref (t + 1) = envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m)
          ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) * devPref t := fun t ht => by
      ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
      simp only [devPref, Matrix.mul_apply, Matrix.of_apply, envRegOp_apply]
      by_cases hx : x₁ = x₂ ∧ r₁ = r₂
      · rcases hx with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single (x₁, r₁, Function.update e₁ ⟨t, ht⟩ (e₂ ⟨t, ht⟩))]
        · have hup1 : Function.update e₁ ⟨t, ht⟩ none =
              Function.update (Function.update e₁ ⟨t, ht⟩ (e₂ ⟨t, ht⟩)) ⟨t, ht⟩ none := by simp
          simp only [and_self, hup1, if_true, Function.update_self]
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (⟨t, ht⟩ : Fin P.L)),
              ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (⟨t, ht⟩ : Fin P.L))]
          simp only [Nat.lt_succ_self, if_true, lt_irrefl, if_false, Function.update_self,
            Matrix.one_apply_eq, mul_one]
          rw [mul_comm]
          refine congrArg (fun z : ℂ => regKraus des (r ⟨t, ht⟩) (e₁ ⟨t, ht⟩) (e₂ ⟨t, ht⟩) * z) ?_
          have hprod : (∏ j ∈ Finset.univ.erase (⟨t, ht⟩ : Fin P.L),
              if j.1 < t + 1 then regKraus des (r j) (e₁ j) (e₂ j)
              else (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (e₁ j) (e₂ j)) =
            (∏ j ∈ Finset.univ.erase (⟨t, ht⟩ : Fin P.L),
              if j.1 < t then regKraus des (r j) (e₁ j) (e₂ j)
              else (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (e₁ j) (e₂ j)) :=
            Finset.prod_congr rfl fun j hj => by
              have hjt : j ≠ ⟨t, ht⟩ := (Finset.mem_erase.mp hj).1
              have hiff : j.1 < t + 1 ↔ j.1 < t := by
                have : j.1 ≠ t := fun h => hjt (Fin.ext h); omega
              simp [hiff]
          trans ∏ j ∈ Finset.univ.erase (⟨t, ht⟩ : Fin P.L),
              if j.1 < t then regKraus des (r j) (e₁ j) (e₂ j)
              else (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (e₁ j) (e₂ j)
          · exact hprod
          · rw [show (x₁, r₁, Function.update e₁ ⟨t, ht⟩ (e₂ ⟨t, ht⟩)).2.2 ⟨t, ht⟩ = e₂ ⟨t, ht⟩ by simp,
              show (x₁, r₁, e₂).2.2 ⟨t, ht⟩ = e₂ ⟨t, ht⟩ from rfl, Matrix.one_apply_eq, mul_one]
            exact Finset.prod_congr rfl fun j hj => by
              rw [show (x₁, r₁, Function.update e₁ ⟨t, ht⟩ (e₂ ⟨t, ht⟩)).2.2 j =
                    Function.update e₁ ⟨t, ht⟩ (e₂ ⟨t, ht⟩) j from rfl,
                show (x₁, r₁, e₂).2.2 j = e₂ j from rfl,
                Function.update_of_ne (Finset.mem_erase.mp hj).1]
        · intro ⟨x', r', e'⟩ _ hne
          by_cases h1 : x₁ = x' ∧ r₁ = r'
          · rcases h1 with ⟨rfl, rfl⟩
            by_cases hu : Function.update e₁ ⟨t, ht⟩ none = Function.update e' ⟨t, ht⟩ none
            · have hne_t : e' ⟨t, ht⟩ ≠ e₂ ⟨t, ht⟩ := fun he => hne (Prod.ext rfl (Prod.ext rfl (funext fun j => by
                by_cases hj : j = ⟨t, ht⟩
                · subst hj; simp [he]
                · simpa [hj] using (congrFun hu j).symm)))
              simp only [and_self, true_and, if_true]
              rw [Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht⟩ : Fin P.L))]
              · simp
              · simp [Matrix.one_apply, hne_t]
            · simp [hu]
          · have h1' : ¬ (x' = x₁ ∧ r' = r₁) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
            simp [h1, h1']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hx]; symm; refine Finset.sum_eq_zero fun ⟨x', r', e'⟩ _ => ?_
        by_cases hx' : x₁ = x' <;> by_cases hr' : r₁ = r' <;> simp_all
    have hdevPref_comm_mid : ∀ (t : ℕ) (j : Fin P.L),
        devPref t * LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) j =
          LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) j * devPref t := fun t j => by
      ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
      simp only [devPref, LC.midOp, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (x₁, r₂, e₂), Finset.sum_eq_single (x₂, r₁, e₁)]
      · by_cases hr : r₁ = r₂
        · subst hr; simp [mul_comm]
        · simp [hr, Ne.symm hr]
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x' = x₂
        · by_cases hr' : r₁ = r'
          · subst hx'; subst hr'
            by_cases he' : e₁ = e'
            · subst he'; exact absurd rfl hne
            · simp [show (r₁, e₁) ≠ (r₁, e') from fun h => he' (Prod.mk.inj h).2]
          · simp [show (r₁, e₁) ≠ (r', e') from fun h => hr' (Prod.mk.inj h).1]
        · simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x₁ = x'
        · by_cases hr' : r' = r₂
          · subst hx'; subst hr'
            by_cases he' : e' = e₂
            · subst he'; exact absurd rfl hne
            · simp [show (r', e') ≠ (r', e₂) from fun h => he' (Prod.mk.inj h).2]
          · simp [show (r', e') ≠ (r₂, e₂) from fun h => hr' (Prod.mk.inj h).1]
        · simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hcomm_e : ∀ a b : Fin P.L,
        Function.onFun Commute
          (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j))) a b :=
      fun a b => by
        dsimp [Function.onFun]
        by_cases h : a = b
        · subst h; exact Commute.refl _
        · exact envRegOp_commute h _ _
    letI : DecidableEq (TC.Cfg (Fin D × P.Mem) (LC.Ref k × SupRem k HP.m) P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      Classical.decEq _
    have hdevPref_eq_prod : ∀ t : ℕ,
        devPref t = (Finset.univ.filter fun j : Fin P.L => j.1 < t).noncommProd
          (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j)))
          (fun a _ b _ _ => hcomm_e a b) := fun t => by
      induction t with
      | zero =>
        ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
        simp only [devPref, Matrix.of_apply, Nat.not_lt_zero, if_false,
          show (Finset.univ.filter fun j : Fin P.L => False) = ∅ by simp,
          Finset.noncommProd_empty, Matrix.one_apply, Prod.mk.injEq]
        by_cases hx : x₁ = x₂ ∧ r₁ = r₂
        · rcases hx with ⟨rfl, rfl⟩; simp only [and_self, true_and, if_true]
          by_cases he : e₁ = e₂
          · subst he; simp [Matrix.one_apply]
          · rw [if_neg he]; obtain ⟨j, hj⟩ := Function.ne_iff.mp he
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj])
        · have hx' : ¬ (x₁ = x₂ ∧ r₁ = r₂ ∧ e₁ = e₂) := fun ⟨a, b, _⟩ => hx ⟨a, b⟩
          simp [hx, hx']
      | succ t ih =>
        by_cases ht : t < P.L
        · have hfilt : (Finset.univ.filter fun j : Fin P.L => j.1 < t + 1) =
              insert ⟨t, ht⟩ (Finset.univ.filter fun j : Fin P.L => j.1 < t) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases hj : j.1 = t
              · exact Or.inl (Fin.ext hj)
              · exact Or.inr (by omega)
            · rintro (rfl | h)
              · exact Nat.lt_succ_self t
              · exact Nat.lt_succ_of_lt h
          have hnm : (⟨t, ht⟩ : Fin P.L) ∉ Finset.univ.filter (fun j : Fin P.L => j.1 < t) := by simp
          rw [Finset.noncommProd_congr hfilt (fun _ _ => rfl) (fun a _ b _ _ => hcomm_e a b),
            Finset.noncommProd_insert_of_notMem _ _ _ _ hnm, ← ih]
          exact hdevPref_step t ht
        · have hfilt : (Finset.univ.filter fun j : Fin P.L => j.1 < t + 1) =
              Finset.univ.filter (fun j : Fin P.L => j.1 < t) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> intro _ <;> omega
          rw [show devPref (t + 1) = devPref t by
            ext ω₁ ω₂; simp only [devPref, Matrix.of_apply]
            exact if_congr Iff.rfl (Finset.prod_congr rfl fun j _ => by
              have : j.1 < t + 1 ↔ j.1 < t := by omega
              simp [this]) rfl, ih]
          exact (Finset.noncommProd_congr hfilt (fun _ _ => rfl) (fun a _ b _ _ => hcomm_e a b)).symm
    have henv_comm_slot : ∀ (j i : Fin P.L), j ≠ i →
        ∀ E : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
          Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j E)
            (supSlotMatrix P S p false h₀ θ HP.m i) := fun j i hji E => by
      show _ * _ = _ * _
      ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
      simp only [Matrix.mul_apply, envRegOp_apply]
      rw [Finset.sum_eq_single (x₁, r₁, Function.update e₁ j (e₂ j)),
          Finset.sum_eq_single (x₂, r₂, Function.update e₂ j (e₁ j))]
      · by_cases hrest : ∀ q : Fin P.L, q ≠ i → q ≠ j → e₁ q = e₂ q
        · have h1' : Function.update (Function.update e₁ j (e₂ j)) i none = Function.update e₂ i none := by
            funext q
            by_cases hqi : q = i; · subst hqi; simp
            · by_cases hqj : q = j; · subst hqj; simp [hji]
              · simp [hqi, hqj, hrest q hqi hqj]
          have h2 : Function.update e₁ i none = Function.update (Function.update e₂ j (e₁ j)) i none := by
            funext q
            by_cases hqi : q = i; · subst hqi; simp
            · by_cases hqj : q = j; · subst hqj; simp [hji]
              · simp [hqi, hqj, hrest q hqi hqj]
          have hslot_eq :
              supSlotMatrix P S p false h₀ θ HP.m i (x₁, r₁, Function.update e₁ j (e₂ j)) (x₂, r₂, e₂) =
              supSlotMatrix P S p false h₀ θ HP.m i (x₁, r₁, e₁) (x₂, r₂, Function.update e₂ j (e₁ j)) := by
            simp only [supSlotMatrix, Matrix.of_apply, h1', h2, Function.update_of_ne hji.symm]
            by_cases hc : x₁.2 = x₂.2 ∧ r₁.1 = r₂.1 ∧ e₂ i = none
            · rcases hc with ⟨hx, hr, hb⟩
              have he1_eq : Function.update (Function.update e₁ j (e₂ j)) i none = e₂ := h1'.trans (by
                funext q
                by_cases hq : q = i
                · subst hq; rw [Function.update_self]; exact hb.symm
                · simp [hq])
              have he2_eq : Function.update e₁ i none = Function.update e₂ j (e₁ j) := h2.trans (by
                funext q
                by_cases hq : q = i
                · subst hq; simp [hji.symm, hb]
                · simp [hq])
              simp only [hx, hr, hb, and_self, if_true, LC.slotOp_apply, he1_eq, he2_eq,
                Function.update_of_ne hji.symm]
            · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
          rw [hslot_eq]; simp [mul_comm]
        · push_neg at hrest; obtain ⟨q, hqi, hqj, hne_q⟩ := hrest
          have hL0 : supSlotMatrix P S p false h₀ θ HP.m i (x₁, r₁, Function.update e₁ j (e₂ j)) (x₂, r₂, e₂) = 0 := by
            simp only [supSlotMatrix, Matrix.of_apply]
            exact if_neg fun h => hne_q (by simpa [hqi, hqj] using congrFun h.2.2.2 q)
          have hR0 : supSlotMatrix P S p false h₀ θ HP.m i (x₁, r₁, e₁) (x₂, r₂, Function.update e₂ j (e₁ j)) = 0 := by
            simp only [supSlotMatrix, Matrix.of_apply]
            exact if_neg fun h => hne_q (by simpa [hqi, hqj] using congrFun h.2.2.2 q)
          rw [hL0, hR0, mul_zero, zero_mul]
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x' = x₂ <;> by_cases hr' : r' = r₂
        · subst hx'; subst hr'
          by_cases h' : Function.update e' j none = Function.update e₂ j none
          · have hej : e' j ≠ e₁ j := fun hj => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
              by_cases hq : q = j; · subst hq; simpa using hj
              · simpa [hq] using congrFun h' q)))
            have hs0 : supSlotMatrix P S p false h₀ θ HP.m i (x₁, r₁, e₁) (x', r', e') = 0 := by
              simp only [supSlotMatrix, Matrix.of_apply]
              exact if_neg fun h => hej (by simpa [hji] using (congrFun h.2.2.2 j).symm)
            rw [hs0, zero_mul]
          · simp [h']
        all_goals simp [hx', hr', eq_comm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x₁ = x' <;> by_cases hr' : r₁ = r'
        · subst hx'; subst hr'
          by_cases h' : Function.update e₁ j none = Function.update e' j none
          · have hne_j : e' j ≠ e₂ j := fun hj => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
              by_cases hq : q = j
              · subst hq; simp [hj]
              · simpa [hq] using (congrFun h' q).symm)))
            have hs0 : supSlotMatrix P S p false h₀ θ HP.m i (x₁, r₁, e') (x₂, r₂, e₂) = 0 := by
              simp only [supSlotMatrix, Matrix.of_apply]
              rw [if_neg fun h => hne_j (by simpa [hji] using congrFun h.2.2.2 j)]
            rw [hs0, mul_zero]
          · simp [h']
        all_goals simp [hx', hr', eq_comm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have henv_comm_mid : ∀ (j i : Fin P.L) (E : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j E)
          (LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) i) := fun j i E => by
      show _ * _ = _ * _
      ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
      simp only [envRegOp_apply, LC.midOp, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (x₁, r₂, e₂), Finset.sum_eq_single (x₂, r₁, e₁)]
      · by_cases h1 : r₁ = r₂ ∧ Function.update e₁ j none = Function.update e₂ j none
        · simp [h1, mul_comm]
        · have : ¬ (r₁ = r₂ ∧ e₁ = e₂) := fun ⟨hr, he⟩ => h1 ⟨hr, by rw [he]⟩
          simp [h1, show (r₁, e₁) ≠ (r₂, e₂) from fun h => this (Prod.mk.inj h)]
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x' = x₂ <;> by_cases hr' : r' = r₂
        · subst hx'; subst hr'
          simp [show (r₁, e₁) ≠ (r', e') from fun h => hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)]
        all_goals simp [hx', hr', eq_comm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x₁ = x' <;> by_cases hr' : r₁ = r'
        · subst hx'; subst hr'
          simp [show (r₁, e') ≠ (r₂, e₂) from fun h => hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)]
        all_goals simp [hx', hr', eq_comm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hpref_eq : ∀ t : ℕ, t ≤ P.L →
        devPref t *ᵥ LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
          (supInitVec HP.m (LC.basisInput S true) w_vec) t =
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w_vec) r t := fun t ht => by
      induction t with
      | zero =>
        rw [hdevPref_eq_prod 0, show (Finset.univ.filter fun j : Fin P.L => j.1 < 0) = ∅ by simp,
          Finset.noncommProd_empty, Matrix.one_mulVec]
        simp [supA_recHist, LC.historyWith_zero]
      | succ t ih =>
        have hlt : t < P.L := Nat.lt_of_succ_le ht
        have hcm : Commute (devPref t) (LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩) := by
          rw [hdevPref_eq_prod t]
          exact (Finset.noncommProd_commute _ _ _ _ fun j _ => (henv_comm_mid j ⟨t, hlt⟩ (regKraus des (r j))).symm).symm
        have hcs : Commute (devPref t) (supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩) := by
          rw [hdevPref_eq_prod t]
          exact (Finset.noncommProd_commute _ _ _ _ fun j hj =>
            (henv_comm_slot j ⟨t, hlt⟩ (fun he => lt_irrefl t (by simpa [he] using (Finset.mem_filter.mp hj).2)) _).symm).symm
        have hcm_e := henv_comm_mid ⟨t, hlt⟩ ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩))
        have hlhs : (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) * devPref t) *
            (LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ *
              supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩) =
            LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ *
              ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) *
                supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩) * devPref t) := by
          calc _ = envRegOp ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) *
                  (devPref t * LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩) *
                  supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩ := by simp only [Matrix.mul_assoc]
            _ = (envRegOp ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) *
                  LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩) *
                  (devPref t * supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩) := by
                rw [hcm.eq]; simp only [Matrix.mul_assoc]
            _ = (LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ *
                  envRegOp ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩))) *
                  (supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩ * devPref t) := by
                rw [hcm_e.eq, hcs.eq]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [supA_recHist, LC.historyWith_succ P _ _ hlt, LC.historyWith_succ P _ _ hlt,
          hdevPref_step t hlt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) * devPref t *
              LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ *
              supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩) =
            LC.midOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ *
              ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) *
                supSlotMatrix P S p false h₀ θ HP.m ⟨t, hlt⟩) * devPref t) from by
            simpa only [Matrix.mul_assoc] using hlhs,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ih (Nat.le_of_lt hlt)]
    rw [Matrix.mulVec_mulVec]
    have hcomm : devOut P (LC.Ref k × SupRem k HP.m) (sampleDevice P.L des) r *
        LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) =
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) * devPref P.L := by
      ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
      simp only [devOut, devPref, LC.postOp, Matrix.mul_apply, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (x₁, r₂, e₂), Finset.sum_eq_single (x₂, r₁, e₁)]
      · by_cases hr : r₁ = r₂
        · subst hr; simp only [Fin.is_lt, if_true, sampleDevice, and_self, Prod.mk.injEq, mul_comm]
        · simp [hr, show (r₁, e₁) ≠ (r₂, e₂) from fun h => hr (Prod.mk.inj h).1]
      · intro ⟨x', r', e'⟩ _ hne
        by_cases hx' : x' = x₂ <;> by_cases hr' : r' = r₂
        · subst hx'; subst hr'
          simp [show (r₁, e₁) ≠ (r', e') from fun h => hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)]
        all_goals simp [hx', hr', eq_comm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro ⟨x', r', e'⟩ _ hne
        by_cases h1 : x₁ = x' ∧ r₁ = r'
        · rcases h1 with ⟨rfl, rfl⟩
          simp [show (r₁, e') ≠ (r₂, e₂) from fun h => hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcomm, ← Matrix.mulVec_mulVec, hpref_eq P.L le_rfl]
  have hpush : supA_liftSupRE (m := HP.m) P (derivUMap P des HP.a θ_val (supplyM g)) *ᵥ
        (LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          LC.historyWith P (supSlotMatrix P S p false h₀ θ HP.m)
            (supInitVec HP.m (LC.basisInput S true) w_vec) P.L) =
      ((max (1 : ℝ) ‖supplyM g‖ : ℝ) : ℂ) •
        ∑ r : SampleSeq P.L des,
          (devOut P (LC.Ref k × SupRem k HP.m) (sampleDevice P.L des) r)ᴴ *ᵥ
            (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              (2 : ℂ) • ((slotSignOp P (LC.Ref k × SupRem k HP.m) t *
                ordSideOp P (LC.Ref k × SupRem k HP.m) k t * liftRE P (A₀ t r)) *ᵥ rf r)) := by
    have hlin : derivUMap P des HP.a θ_val (supplyM g) =
        ((max (1 : ℝ) ‖supplyM g‖ : ℝ) : ℂ) • derivUMap P des HP.a θ_val (normSupplyM g) := by
      rw [← map_smul]; congr 1
      simpa [Complex.real_smul] using supplyM_eq_max_smul_normSupplyM g
    rw [hlin, supA_liftSupRE_smul, Matrix.smul_mulVec]; congr 1
    unfold derivUMap; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [supA_liftSupRE_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [supA_liftSupRE_mul, supA_liftSupRE_mul, ← supA_liftSupRE_conjTranspose, ← hdev_eq r,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrf_eq r,
      supA_liftSupRE_sum, Matrix.sum_mulVec]
    congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2.1
    rw [supA_liftSupRE_smul, Matrix.smul_mulVec, supA_liftSupRE_mul, supA_liftSupRE_mul,
      supA_liftSupRE_mul, supA_liftSupRE_envRegOpRE, supA_liftSupRE_envRegOpRE,
      Matrix.mul_assoc (envRegOp t (ordSignOp k) * envRegOp t (ordPairOp true 1)),
      ← supA_liftSupRE_mul, ← liftRE_matSup]
    simp only [A₀, slotSignOp, slotSignOpCfg, ordSideOp, hpt, Matrix.mul_assoc]; convert rfl
  rw [hpush]
  have hsmul : ∀ u : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(((max (1 : ℝ) ‖supplyM g‖ : ℝ) : ℂ) • u) ω‖ ^ 2 =
        (max (1 : ℝ) ‖supplyM g‖) ^ 2 * ∑ ω, ‖u ω‖ ^ 2 := fun u => by
    have hnn : 0 ≤ max (1 : ℝ) ‖supplyM g‖ := le_trans zero_le_one (le_max_left _ _)
    simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hnn, mul_pow, ← Finset.mul_sum]
  rw [hsmul]
  have hψ_sup : ∀ x : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m),
      x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩ ∨ supInitVec HP.m (LC.basisInput S true) w_vec x = 0 := fun x => by
    dsimp only [supInitVec]
    by_cases hx : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩
    · exact Or.inl hx
    · exact Or.inr (dif_neg hx)
  have hdep_A : ∀ t, P.pattern t = true → Records.DependsBefore t (A₀ t) := by
    intro t _ r₁ r₂ h
    have hJ : transJRef P rL hrL des θ_val t r₁ = transJRef P rL hrL des θ_val t r₂ := by
      exact Ji_dependsBefore (ℛ := TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL)
        (des := des) (pat := P.pattern) (a := θ_val) t .ref r₁ r₂ h
    have hL : LtRef P rL hrL des HP.a (normSupplyM g) t r₁ =
        LtRef P rL hrL des HP.a (normSupplyM g) t r₂ := by
      dsimp only [LtRef]
      refine Finset.sum_congr (by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun _ => and_congr_right fun hlt => by rw [h s hlt]) fun s hs => ?_
      have hlt : s < t := (Finset.mem_filter.mp hs).2.2.1
      have hU := Ui_dependsBefore (des := des) (pat := P.pattern) (a := HP.a) s (normSupplyM g) r₁ r₂
        (fun j hj => h j (hj.trans hlt))
      have hE := EstSample_dependsBefore (ℛ := TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL) (des := des) (pat := P.pattern) (a := HP.a)
        s t r₁ r₂ (fun j hj => h j (hj.trans hlt))
      dsimp only at hU hE; rw [hU, hE]
    dsimp only [A₀]
    rw [hJ, hL]
  have hsupp_M : ∀ (t : Fin P.L) r, SuppLERE (t : ℕ) (transJRef P rL hrL des θ_val t r *
      LtRef P rL hrL des HP.a (normSupplyM g) t r) := fun t r => by
    have hsmul_s : ∀ {t₀ : ℕ} (c : ℂ) {X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))},
        SuppLERE t₀ X → SuppLERE t₀ (c • X) := fun {t₀} c {X} hX r₁ r₂ κ₁ κ₂ => by
      rw [Matrix.smul_apply, smul_eq_mul, hX r₁ r₂ κ₁ κ₂]; split_ifs <;> simp
    have hadd_s : ∀ {t₀ : ℕ} {X Y : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))},
        SuppLERE t₀ X → SuppLERE t₀ Y → SuppLERE t₀ (X + Y) := fun hX hY r₁ r₂ κ₁ κ₂ => by
      rw [Matrix.add_apply, hX r₁ r₂ κ₁ κ₂, hY r₁ r₂ κ₁ κ₂]; split_ifs <;> simp
    have hsum_s : ∀ {ι : Type} {t₀ : ℕ} (s : Finset ι)
        (f : ι → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        (∀ i ∈ s, SuppLERE t₀ (f i)) → SuppLERE t₀ (∑ i ∈ s, f i) := fun s f hf => by
      classical
      induction s using Finset.induction_on with
      | empty => intro _ _ _ _; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd_s (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul_s : ∀ {t₀ : ℕ} {X Y : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))},
        SuppLERE t₀ X → SuppLERE t₀ Y → SuppLERE t₀ (X * Y) := fun {t₀ X Y} hX hY r₁ r₂ κ₁ κ₂ => by
      let split : (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ≃
          (LC.Ref k × ({j : Fin P.L // j.1 < t₀ + 1} → Option (LC.Lab2 k ⊕ LC.Lab2 k))) ×
            ({j : Fin P.L // t₀ + 1 ≤ j.1} → Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
        { toFun := fun p => ((p.1, fun j => p.2 j.1), fun j => p.2 j.1)
          invFun := fun q => (q.1.1, fun j => if h : j.1 < t₀ + 1 then q.1.2 ⟨j, h⟩ else q.2 ⟨j, Nat.le_of_not_lt h⟩)
          left_inv := fun ⟨_, f⟩ => Prod.ext rfl (funext fun j => by by_cases h : j.1 < t₀ + 1 <;> simp [h])
          right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext rfl (funext fun ⟨_, hj⟩ => by simp [hj]))
            (funext fun ⟨_, hj⟩ => by simp [Nat.not_lt_of_ge hj]) }
      have hmat : ∀ M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), SuppLERE t₀ M →
          ∃ M₀ : CMatrix (LC.Ref k × ({j : Fin P.L // j.1 < t₀ + 1} → Option (LC.Lab2 k ⊕ LC.Lab2 k))),
            ∀ a b, M a b = if (split a).2 = (split b).2 then M₀ (split a).1 (split b).1 else 0 := fun M hM => by
        refine ⟨Matrix.of fun p q =>
          M (p.1, fun j => if h : j.1 < t₀ + 1 then p.2 ⟨j, h⟩ else none)
            (q.1, fun j => if h : j.1 < t₀ + 1 then q.2 ⟨j, h⟩ else none), fun ⟨a, f⟩ ⟨b, g⟩ => ?_⟩
        rw [hM a b f g]
        exact if_congr (by simp [split, funext_iff, Subtype.forall])
          (by congr 1 <;> refine Prod.ext rfl (funext fun j => by split_ifs <;> rfl)) rfl
      obtain ⟨X₀, hX₀⟩ := hmat X hX; obtain ⟨Y₀, hY₀⟩ := hmat Y hY
      have hXY : ∀ a b, (X * Y) a b = if (split a).2 = (split b).2 then (X₀ * Y₀) (split a).1 (split b).1 else 0 :=
        fun a b => by
          simp only [Matrix.mul_apply]; rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
          simp_rw [hX₀, hY₀, Equiv.apply_symm_apply]
          by_cases he : (split a).2 = (split b).2
          · rw [if_pos he]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single (split a).2]
            · simp [he]
            · intro v _ hne; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg he]; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
            by_cases h1 : (split a).2 = v
            · simp [h1, show v ≠ (split b).2 from fun hv => he (h1.trans hv)]
            · simp [h1]
      rw [hXY (r₁, κ₁) (r₂, κ₂)]
      have hiff : (∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j) ↔ (split (r₁, κ₁)).2 = (split (r₂, κ₂)).2 := by
        simp [split, funext_iff, Subtype.forall]
      by_cases hgt : ∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j
      · rw [if_pos hgt, if_pos (hiff.1 hgt), hXY]
        have htail : (split (r₁, fun j => if j.1 < t₀ + 1 then κ₁ j else none)).2 =
            (split (r₂, fun j => if j.1 < t₀ + 1 then κ₂ j else none)).2 := by
          funext ⟨j, hj⟩; simp [split, Nat.not_lt_of_ge hj, show ¬ j.1 ≤ t₀ by omega]
        rw [if_pos htail]
        exact congrArg₂ (X₀ * Y₀)
          (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj]))
          (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj]))
      · rw [if_neg hgt, if_neg (mt hiff.2 hgt)]
    have henv_s : ∀ {t₀ : ℕ} {s : Fin P.L}, s.1 < t₀ + 1 →
        ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)), SuppLERE t₀ (envRegOpRE (R := LC.Ref k) s M) :=
      fun {t₀ s} hs M r₁ r₂ κ₁ κ₂ => by
        simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hgt : ∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j
        · rw [if_pos hgt]; congr 1
          · exact if_congr (by
              simp only [funext_iff]; constructor <;> intro hall j
              · by_cases hjt : j = s; · subst hjt; simp
                · by_cases hlt : j.1 < t₀ + 1
                  · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt]
                    simpa [Function.update_of_ne hjt] using hall j
                  · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_neg hlt, if_neg hlt]
              · by_cases hjt : j = s
                · subst hjt; simp
                · by_cases hlt : j.1 < t₀ + 1
                  · simpa [Function.update_of_ne hjt, hlt, Nat.lt_succ_iff.mp hlt] using hall j
                  · simpa [Function.update_of_ne hjt] using hgt j (Nat.le_of_not_lt hlt)) (by simp [hs]) rfl
        · rw [if_neg hgt]
          by_cases hrr : r₁ = r₂
          · subst hrr; simp only [if_true, one_mul]
            exact if_neg fun hall => hgt fun j hj => by
              have hjt : j ≠ s := fun he => by subst he; omega
              simpa [Function.update_of_ne hjt] using congrFun hall j
          · simp [hrr]
    have hop1_s : ∀ {t₀ : ℕ} {a : TC.Addr P.L},
        (a = .ref ∨ ∃ s : Fin P.L, s.1 < t₀ + 1 ∧ (a = .slotIn s ∨ a = .slotOut s)) →
        ∀ A : CMatrix (TC.Dat k), SuppLERE t₀ ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A) :=
      fun {t₀ a} ha A r₁ r₂ κ₁ κ₂ => by
        simp only [TC.Regs.op1_apply, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.link]
        rcases ha with rfl | ⟨s, hs, rfl | rfl⟩
        · simp only [TC.Lens.fst]
          cases hg1 : rL.get r₁ <;> cases hg2 : rL.get r₂ <;> simp only [Option.elim_none, Option.elim_some]
          · split_ifs <;> rfl
          · split_ifs <;> rfl
          · split_ifs <;> rfl
          · by_cases hgt : ∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j
            · rw [if_pos hgt]
              have hcond : ∀ r', (r', κ₁) = (r₂, κ₂) ↔
                  (r', fun j : Fin P.L => if j.1 < t₀ + 1 then κ₁ j else none) =
                  (r₂, fun j : Fin P.L => if j.1 < t₀ + 1 then κ₂ j else none) := fun r' => by
                simp only [Prod.mk.injEq, funext_iff]; refine and_congr_right fun _ => ?_
                exact ⟨fun h j => by by_cases hj : j.1 < t₀ + 1 <;> simp [hj, h j],
                  fun h j => by
                    by_cases hj : j.1 < t₀ + 1
                    · simpa [hj] using h j
                    · exact hgt j (Nat.le_of_not_lt hj)⟩
              simp only [propext (hcond _)]
              exact congrArg (Option.elim · (0 : ℂ) fun p : TC.Dat k × TC.Dat k => A p.1 p.2) (if_congr Iff.rfl rfl rfl)
            · rw [if_neg hgt, if_neg fun he => hgt fun j hj => congrFun (Prod.mk.inj he).2 j]; rfl
        · simp only [TC.Lens.snd, TC.Lens.pi, TC.slotInLens]
          cases hg1 : (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (κ₁ s) <;>
          cases hg2 : (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (κ₂ s) <;>
            simp only [Option.elim_none, Option.elim_some]
          · split_ifs <;> simp [hg1, hg2, hs]
          · split_ifs <;> simp [hg1, hg2, hs]
          · split_ifs <;> simp [hg1, hg2, hs]
          · by_cases hgt : ∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j
            · rw [if_pos hgt]; simp only [if_pos hs, hg1, hg2]
              have hcond : ∀ v : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                  (r₁, Function.update κ₁ s v) = (r₂, κ₂) ↔
                  (r₁, Function.update (fun j : Fin P.L => if j.1 < t₀ + 1 then κ₁ j else none) s v) =
                  (r₂, fun j : Fin P.L => if j.1 < t₀ + 1 then κ₂ j else none) := fun v => by
                simp only [Prod.mk.injEq, funext_iff]
                refine and_congr_right fun _ => ?_
                constructor <;> intro h j
                · by_cases hjs : j = s
                  · subst j; simpa only [Function.update_self, if_pos hs] using h s
                  · by_cases hj : j.1 < t₀ + 1
                    · simpa only [Function.update_of_ne hjs, if_pos hj] using h j
                    · simp only [Function.update_of_ne hjs, if_neg hj]
                · by_cases hjs : j = s
                  · subst j; simpa only [Function.update_self, if_pos hs] using h s
                  · by_cases hj : j.1 < t₀ + 1
                    · simpa only [Function.update_of_ne hjs, if_pos hj] using h j
                    · rw [Function.update_of_ne hjs]; exact hgt j (Nat.le_of_not_lt hj)
              exact congrArg (Option.elim · (0 : ℂ) fun p : TC.Dat k × TC.Dat k => A p.1 p.2)
                (if_congr (hcond _) rfl rfl)
            · rw [if_neg hgt, if_neg fun he => hgt fun j hj => by
                have hjs : j ≠ s := fun h => by subst h; omega
                simpa [hjs] using congrFun (Prod.mk.inj he).2 j]; rfl
        · simp only [TC.Lens.snd, TC.Lens.pi, TC.slotOutLens]
          cases hg1 : (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (κ₁ s) <;>
          cases hg2 : (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (κ₂ s) <;>
            simp only [Option.elim_none, Option.elim_some]
          · split_ifs <;> simp [hg1, hg2, hs]
          · split_ifs <;> simp [hg1, hg2, hs]
          · split_ifs <;> simp [hg1, hg2, hs]
          · by_cases hgt : ∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j
            · rw [if_pos hgt]; simp only [if_pos hs, hg1, hg2]
              have hcond : ∀ v : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                  (r₁, Function.update κ₁ s v) = (r₂, κ₂) ↔
                  (r₁, Function.update (fun j : Fin P.L => if j.1 < t₀ + 1 then κ₁ j else none) s v) =
                  (r₂, fun j : Fin P.L => if j.1 < t₀ + 1 then κ₂ j else none) := fun v => by
                simp only [Prod.mk.injEq, funext_iff]
                refine and_congr_right fun _ => ?_
                constructor <;> intro h j
                · by_cases hjs : j = s
                  · subst j; simpa only [Function.update_self, if_pos hs] using h s
                  · by_cases hj : j.1 < t₀ + 1
                    · simpa only [Function.update_of_ne hjs, if_pos hj] using h j
                    · simp only [Function.update_of_ne hjs, if_neg hj]
                · by_cases hjs : j = s
                  · subst j; simpa only [Function.update_self, if_pos hs] using h s
                  · by_cases hj : j.1 < t₀ + 1
                    · simpa only [Function.update_of_ne hjs, if_pos hj] using h j
                    · rw [Function.update_of_ne hjs]; exact hgt j (Nat.le_of_not_lt hj)
              exact congrArg (Option.elim · (0 : ℂ) fun p : TC.Dat k × TC.Dat k => A p.1 p.2)
                (if_congr (hcond _) rfl rfl)
            · rw [if_neg hgt, if_neg fun he => hgt fun j hj => by
                have hjs : j ≠ s := fun h => by subst h; omega
                simpa [hjs] using congrFun (Prod.mk.inj he).2 j]; rfl
    refine hmul_s (suppLE_transJRef P rL hrL des θ_val t r) ?_
    refine hsum_s _ _ fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine hsmul_s _ (hmul_s (hmul_s (hmul_s
      (henv_s (Nat.lt_succ_of_lt hs.2.1) _)
      (henv_s (Nat.lt_succ_of_lt hs.2.1) _))
      (hop1_s (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inl rfl⟩) _)) ?_)
    rw [EstSample_eq_pauli_sum _ des P.pattern HP.a (ne_of_lt hs.2.1) r]
    exact hsmul_s _ (hsum_s _ _ fun Q _ =>
      hmul_s
        (hop1_s (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inr rfl⟩) _)
        (hop1_s (Or.inr ⟨t, Nat.lt_succ_self _, Or.inr rfl⟩) _))
  haveI : Nonempty (Fin D × P.Mem) := by
    let x₀ : Fin 2 × Fin D := (0, S.e.symm (Sum.inl (TC.Path.zero, 0, fun _ => 0)))
    have hi1 : (P.preᴴ * P.pre) x₀ x₀ = 1 := by
      simpa [Matrix.one_apply] using congrFun (congrFun P.pre_iso x₀) x₀
    have ⟨m₀, hm₀⟩ : ∃ m₀, P.pre m₀ x₀ ≠ 0 := by
      by_contra h; push Not at h; rw [Matrix.mul_apply] at hi1; simp [h] at hi1
    exact ⟨m₀⟩
  have hcomm_cfg : ∀ (E : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (t : Fin P.L) (r : SampleSeq P.L des),
      (∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)),
        Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) t E)
          ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
            (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL.fst TC.Lens.Lawful.empty hrL.fst).op1 a A)) →
      (∀ (s : Fin P.L), s ≠ t → ∀ B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) t E)
          (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) s B)) →
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) t E)
        (liftRunRE P (A₀ t r)) := fun E t r hop1 hdisj => by
    rw [liftRunRE_matSup, supA_liftSupRE_mul,
      supA_liftSupRE_transJRef (m := HP.m) (X := Fin D × P.Mem),
      supA_liftSupRE_LtRef_eq_LtCfg_X (m := HP.m) (X := Fin D × P.Mem)]
    convert comm_envRegOp_transJ_Lt_uva (m := HP.m) P des HP.a θ_val (normSupplyM g) E t r rL hrL hop1 hdisj
  have hdisj_env : ∀ (t s : Fin P.L), s ≠ t →
      ∀ (E B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) t E)
          (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) s B) :=
    fun t s hst E B => envRegOp_commute hst.symm E B
  have horth := sum_normSq_B_orth_eq_sup_of_le P S des p h₀ θ HP.m hp hc.countA_le
    (supInitVec HP.m (LC.basisInput S true) w_vec) hψ_sup A₀ hdep_A
    (fun t r _ => suppLERE_matSup P (hsupp_M t r))
    (fun t r _ ω' ω hne => by
      rw [liftRunRE_matSup] at hne; simp only [supA_liftSupRE, Matrix.of_apply] at hne
      by_cases hxs : ω'.1 = ω.1 ∧ ω'.2.1.2 = ω.2.1.2
      · rw [hxs.2]
      · simp [hxs] at hne)
    (fun t r _ j htj => by
      rw [liftRunRE_matSup]; exact commute_supA_liftSupRE_slotOp_of_lt P S p h₀ θ htj (hsupp_M t r))
    (fun t r _ => hcomm_cfg (flipOrdBReg k) t r
      (fun a A => commute_flipOrdBOpCfg_op1 TC.Lens.empty rL.fst TC.Lens.Lawful.empty hrL.fst t a A)
      (fun s hst B => hdisj_env t s hst _ B))
    (fun t r _ => hcomm_cfg (ordSignOp k) t r
      (fun a A => commute_slotSignOpCfg_op1 TC.Lens.empty rL.fst TC.Lens.Lawful.empty hrL.fst t a A)
      (fun s hst B => hdisj_env t s hst _ B))
    (fun t r _ => hcomm_cfg (ordPairOp true 1) t r
      (fun a A => commute_ordPairOp_true_one_op1 (m := HP.m) (X := Fin D × P.Mem) P t a A)
      (fun s hst B => hdisj_env t s hst _ B))
  have hbound : ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P (LC.Ref k × SupRem k HP.m) (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P (LC.Ref k × SupRem k HP.m) t *
              ordSideOp P (LC.Ref k × SupRem k HP.m) k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 ≤
      4 * ∑ r : SampleSeq P.L des,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des θ_val t r * LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 := by
    refine (devOut_conjTranspose_sum_mulVec_normSq_le P des _).trans (horth.trans_le (le_of_eq ?_))
    congr 1; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [A₀, liftRE_matSup, Matrix.mulVec_mulVec]
    exact congrArg (fun u : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ => ∑ ω, ‖u ω‖ ^ 2) rfl
  calc (max (1 : ℝ) ‖supplyM g‖) ^ 2 *
        ∑ ω, ‖(∑ r : SampleSeq P.L des,
          (devOut P (LC.Ref k × SupRem k HP.m) (sampleDevice P.L des) r)ᴴ *ᵥ
            (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              (2 : ℂ) • ((slotSignOp P (LC.Ref k × SupRem k HP.m) t *
                ordSideOp P (LC.Ref k × SupRem k HP.m) k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2
      ≤ (max (1 : ℝ) ‖supplyM g‖) ^ 2 *
          (4 * ∑ r : SampleSeq P.L des,
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des θ_val t r * LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = 4 * (max (1 : ℝ) ‖supplyM g‖) ^ 2 *
          ∑ r : SampleSeq P.L des,
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des θ_val t r * LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 := by ring

open Classical in
set_option maxHeartbeats 800000 in
/-- Step 4 of `derivU_h_sq_le`: bound the `(Good 40)ᶜ` contribution using `supA_bad_mass_le_exp_of_le`
and `LAppGenerator.integral_sq_supplyM_le`. -/
theorem derivU_h_bad_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (g : TC.Dat k × TC.Dat k → ℂ) :
    let w_vec := ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w_vec) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
            (transJRef P rL hrL des HP.a t r *
              LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
        Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * supplyDensity (c := TC.Dat k) (2 * HP.m) g := by
  intro w_vec rf rL hrL
  letI : DecidableEq (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) := Classical.decEq _
  have hterm : ∀ r : SampleSeq P.L des,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
            (transJRef P rL hrL des HP.a t r *
              LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 ≤
        (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * ∑ ω, ‖rf r ω‖ ^ 2 := fun r => by
    have hper_t : ∀ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
            (transJRef P rL hrL des HP.a t r *
              LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 ≤
          (8 * (150 * (P.L : ℝ))) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2 := fun t ht => by
      have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2.1
      have hJ : ‖transJRef P rL hrL des HP.a t r‖ ≤ 8 :=
        norm_transJRef_le_eight P des HP hk hc hlam t r
      have hL : ‖LtRef P rL hrL des HP.a (normSupplyM g) t r‖ ≤ 150 * (P.L : ℝ) :=
        norm_LtRef_le_150L P des HP hc hlam (norm_normSupplyM_le_one g) t r
      have hJL : ‖supA_liftSupRE (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk) P
          (transJRef P rL hrL des HP.a t r *
            LtRef P rL hrL des HP.a (normSupplyM g) t r)‖ ≤ 8 * (150 * (P.L : ℝ)) :=
        (norm_supA_liftSupRE_le (X := (Fin 2 × Fin D) × P.Junk) P _).trans ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hJ hL (norm_nonneg _) (by norm_num)))
      have hO_mv : ∑ ω, ‖(ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r) ω‖ ^ 2 ≤
          ∑ ω, ‖rf r ω‖ ^ 2 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have hv : (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r) ω =
            (match ordPart (ω.2.2 t) with | some (true, _, _, _) => (1 : ℂ) | _ => 0) * rf r ω := by
          simp only [ordSideOp, hpt, ordPairOp_true_one_eq_diagonal_uva, Matrix.mulVec, dotProduct,
            envRegOp_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single ω]
          · cases h : ordPart (ω.2.2 t) with
            | none => simp
            | some q => rcases q with ⟨b, _, _, _⟩; cases b <;> simp
          · intro ω' _ hne; split_ifs with h1 h2
            · exfalso; exact hne (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => by
                by_cases hq : q = t
                · rw [hq]; exact h2
                · have := congrFun h1.2.2 q; rw [Function.update_of_ne hq, Function.update_of_ne hq] at this; exact this))).symm
            all_goals simp
          · intro hm; exact absurd (Finset.mem_univ ω) hm
        rw [hv]; cases ordPart (ω.2.2 t) with
        | none => simp
        | some q => rcases q with ⟨b, _, _, _⟩; cases b <;> simp
      have h1 := TC.norm_mulVec_le
        (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r *
          LtRef P rL hrL des HP.a (normSupplyM g) t r))
        (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des HP.a t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2
          ≤ ‖supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des HP.a t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r)‖ ^ 2 *
            ∑ ω, ‖(ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r) ω‖ ^ 2 := by
            simpa only [mul_pow, EuclideanSpace.norm_sq_eq] using hsq1
        _ ≤ (8 * (150 * (P.L : ℝ))) ^ 2 * (1 * ∑ ω, ‖rf r ω‖ ^ 2) := by
            rw [one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hJL 2) hO_mv
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (8 * (150 * (P.L : ℝ))) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2 := by rw [one_mul]
    have hcard : ((Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none)).card : ℝ) ≤ (P.L : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des HP.a t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2
        ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (8 * (150 * (P.L : ℝ))) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2 := Finset.sum_le_sum hper_t
      _ = ((Finset.univ.filter _).card : ℝ) * ((8 * (150 * (P.L : ℝ))) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.L : ℝ) * ((8 * (150 * (P.L : ℝ))) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * ∑ ω, ‖rf r ω‖ ^ 2 := by ring
  set d := supplyDensity (c := TC.Dat k) (2 * HP.m) g
  have hw_norm : ∑ x, ‖w_vec x‖ ^ 2 = d := by
    haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
    have hdot : ∀ {α : Type} [Fintype α] (v : α → ℂ), (∑ x, ‖v x‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec, ← hdot]
    rfl
  have hbad_mass : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
        ∑ ω, ‖rf r ω‖ ^ 2 ≤ 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * d := by
    by_cases hd : d = 0
    · have hw0 : w_vec = 0 := by
        funext x; by_contra hne
        have : 0 < d := hw_norm ▸ Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, by positivity⟩
        linarith
      have hψ0 : supInitVec HP.m (LC.basisInput S true) w_vec = 0 := by funext x; simp [supInitVec, hw0]
      have hrf0 : ∀ r, rf r = 0 := fun r => by
        have hh0 : ∀ t, supA_recHist P S des p h₀ θ HP.m (0 : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m) → ℂ) r t = 0 := fun t => by
          induction t with
          | zero => funext ω; simp [supA_recHist, LC.historyWith_zero, LC.initVec]
          | succ t ih =>
            by_cases ht : t < P.L
            · rw [supA_recHist, LC.historyWith_succ P _ _ ht, show LC.historyWith P _ 0 t = 0 from ih]; simp
            · rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
        have h0 := hh0 P.L
        simp [rf, hψ0, h0]
      simp_rw [hrf0, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, hd, mul_zero, le_refl]
    · have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
      let wn := ((Real.sqrt d)⁻¹ : ℂ) • w_vec
      have hwn : ∑ x, ‖wn x‖ ^ 2 = 1 := by
        simp_rw [wn, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
          ← Finset.mul_sum, hw_norm, inv_mul_cancel₀ hd_pos.ne']
      obtain ⟨hsum_n, hbad⟩ := supA_bad_mass_le_exp_of_le P S des p h₀ θ hp HP hc wn hwn (by norm_num : (40 : ℝ) ≤ 40)
      have hsc : ∀ r, ∑ ω, ‖LC.finalWith P (fun j =>
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j)) *
              supA_slots P S p h₀ θ HP.m j) (supInitVec HP.m (LC.basisInput S true) wn) ω‖ ^ 2 =
          d⁻¹ * ∑ ω, ‖rf r ω‖ ^ 2 := fun r => by
        have hinit : supInitVec HP.m (LC.basisInput S true) wn =
            ((Real.sqrt d)⁻¹ : ℂ) • supInitVec HP.m (LC.basisInput S true) w_vec := by
          funext x; dsimp only [supInitVec, wn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        have hhist_smul : ∀ t, supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) wn) r t =
            ((Real.sqrt d)⁻¹ : ℂ) • supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w_vec) r t := fun t => by
          induction t with
          | zero =>
            funext ω; simp only [supA_recHist, LC.historyWith_zero, LC.initVec, hinit, Pi.smul_apply, smul_eq_mul]
            split_ifs
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            · simp
          | succ t ih =>
            by_cases ht : t < P.L
            · rw [supA_recHist, supA_recHist, LC.historyWith_succ P _ _ ht, LC.historyWith_succ P _ _ ht,
                show LC.historyWith P _ (supInitVec HP.m (LC.basisInput S true) wn) t = _ from ih,
                Matrix.mulVec_smul, Matrix.mulVec_smul]
            · rw [supA_recHist, supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht),
                LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
        rw [LC.finalWith_def, show LC.historyWith P _ _ P.L = _ from hhist_smul P.L, Matrix.mulVec_smul]
        simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
          ← Finset.mul_sum]; rfl
      have hbad_real : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
            d⁻¹ * ∑ ω, ‖rf r ω‖ ^ 2 ≤ 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) := by
        have h1 : (Records.ofMass _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_n).law.toOuterMeasure
            (Good des P.pattern HP.T₀ 40)ᶜ =
            ENNReal.ofReal (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
              d⁻¹ * ∑ ω, ‖rf r ω‖ ^ 2) := by
          rw [Records.law, PMF.toOuterMeasure_apply_fintype]
          simp only [Records.ofMass, PMF.ofFintype_apply, Finset.sum_filter, Set.mem_compl_iff]
          rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by split_ifs <;> positivity]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r ∉ Good des P.pattern HP.T₀ 40
          · simp [hr, hsc r]
          · simp [hr]
        rw [h1] at hbad
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbad
      rw [← Finset.mul_sum] at hbad_real
      calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40), ∑ ω, ‖rf r ω‖ ^ 2
          = d * (d⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40), ∑ ω, ‖rf r ω‖ ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        _ ≤ d * (10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) := mul_le_mul_of_nonneg_left hbad_real hd_pos.le
        _ = 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * d := mul_comm _ _
  calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r *
              LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2
      ≤ ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
          (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * ∑ ω, ‖rf r ω‖ ^ 2 :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 *
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40), ∑ ω, ‖rf r ω‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * (10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * d) :=
        mul_le_mul_of_nonneg_left hbad_mass (by positivity)
    _ = (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * d := by ring

end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp.Sampled
