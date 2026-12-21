import Indefinite.LAppDerivUReserve

/-! # Commuting the insertion and integrating the signed estimate -/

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
theorem commute_Ct_signedLOut_uva (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (t : Fin P.L) (ht : P.pattern t = true) (g : TC.Dat k × TC.Dat k → ℂ)
    (r : SampleSeq P.L des) (rs : Fin P.L → SignedLRec des)
    (hsurv : ∀ s' : Fin P.L, (!P.pattern s' && decide (s' < t)) = false → ∀ b f, rs s' ≠ .survive b f) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    Commute
      ((8 : ℂ)⁻¹ • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *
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
  have hdiag_ord : ordPairOp (k := k) true 1 = Matrix.diagonal (fun c =>
      match ordPart c with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) :=
    ordPairOp_true_one_eq_diagonal_uva
  have hO_comm : Commute (ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
      (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs) := by
    ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
    simp only [ordSideOp, ht, signedLOut, envTensorOut, Matrix.mul_apply, envRegOp_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, hdiag_ord, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (x₁, r₁, e₁), Finset.sum_eq_single (x₂, r₂, e₂)]
    · by_cases hxr : x₁ = x₂ ∧ r₁ = r₂
      · rcases hxr with ⟨rfl, rfl⟩
        simp only [and_self, if_true, one_mul, mul_one]
        by_cases he : e₁ t = e₂ t
        · rw [he, mul_comm]
        · rw [show (∏ s', K s' (e₁ s') (e₂ s')) = 0 from Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hK1 t ht, Matrix.one_apply, if_neg he]), zero_mul, mul_zero]
      · simp [hxr]
    · intro ⟨x', r', e'⟩ _ hne; by_cases h1 : x' = x₂ ∧ r' = r₂ ∧ Function.update e' t none = Function.update e₂ t none
      · rcases h1 with ⟨rfl, rfl, hupd⟩
        have : e' t ≠ e₂ t := fun h => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
          by_cases hq : q = t
          · subst hq; exact h
          · simpa [hq] using congrFun hupd q)))
        simp [this]
      · simp [h1]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · intro ⟨x', r', e'⟩ _ hne; by_cases h1 : x₁ = x' ∧ r₁ = r' ∧ Function.update e₁ t none = Function.update e' t none
      · rcases h1 with ⟨rfl, rfl, hupd⟩
        have : e₁ t ≠ e' t := fun h => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
          by_cases hq : q = t
          · subst hq; exact h.symm
          · simpa [hq] using (congrFun hupd q).symm)))
        simp [this]
      · simp [h1]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hT_comm : Commute (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r))
      (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs) := by
    let envOut_e : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.of fun e₁ e₂ => ∏ j : Fin P.L, K j (e₁ j) (e₂ j)
    have hs_eq : signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs =
        supA_liftSupRE (m := HP.m) P envOut_e := by
      ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
      simp only [signedLOut, supA_liftSupRE, envTensorOut, envOut_e, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, ite_and]
      by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs, K]
    rw [hs_eq, Commute, SemiconjBy, ← supA_liftSupRE_mul, ← supA_liftSupRE_mul]; congr 1
    let ℛ := uvRefEnvRegs P.L k
    have hE_comm_slot : ∀ (s' : Fin P.L) (hs' : P.pattern s' = true)
        (L_s : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k)) (B : CMatrix (TC.Dat k)),
        Commute envOut_e
          (Matrix.of fun (p q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) =>
            if p.1 = q.1 ∧ Function.update p.2 s' none = Function.update q.2 s' none then
              match L_s.get (p.2 s'), L_s.get (q.2 s') with
              | some u, some v => if L_s.set (p.2 s') v = q.2 s' then B u v else 0
              | _, _ => 0
            else 0) := fun s' hs' L_s B => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (r₁, Function.update e₂ s' (e₁ s')),
        Finset.sum_eq_single (r₁, Function.update e₁ s' (e₂ s'))]
      · simp only [envOut_e, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
          Function.update_self]
        by_cases hr : r₁ = r₂
        · subst hr; simp only [true_and, if_true, one_mul]
          have hu1 : Function.update (Function.update e₂ s' (e₁ s')) s' none = Function.update e₂ s' none := by simp
          have hu2 : Function.update e₁ s' none = Function.update (Function.update e₁ s' (e₂ s')) s' none := by simp
          rw [hu1, ← hu2]
          simp only [if_true]
          have hp1 : ∏ q, K q (e₁ q) (Function.update e₂ s' (e₁ s') q) =
              ∏ q ∈ Finset.univ.erase s', K q (e₁ q) (e₂ q) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s'), Function.update_self,
              hK1 s' hs', Matrix.one_apply, if_pos rfl, one_mul]
            exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
          have hp2 : ∏ q, K q (Function.update e₁ s' (e₂ s') q) (e₂ q) =
              ∏ q ∈ Finset.univ.erase s', K q (e₁ q) (e₂ q) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s'), Function.update_self,
              hK1 s' hs', Matrix.one_apply, if_pos rfl, one_mul]
            exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
          rw [hp1, hp2, mul_comm]
        · simp [hr]
      · intro ⟨rp, ep⟩ _ hne; simp only [envOut_e, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hr : r₁ = rp
        · subst hr
          by_cases hupd : Function.update e₁ s' none = Function.update ep s' none
          · have hne' : ep s' ≠ e₂ s' := fun h => hne (Prod.ext rfl (funext fun q => by
              dsimp only
              by_cases hq : q = s'
              · subst hq; rw [Function.update_self]; exact h
              · rw [Function.update_of_ne hq]
                have hq' := (congrFun hupd q).symm
                rwa [Function.update_of_ne hq, Function.update_of_ne hq] at hq'))
            have hz : ∏ q, K q (ep q) (e₂ q) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ s') (by rw [hK1 s' hs', Matrix.one_apply, if_neg hne'])
            simp [hz]
          · simp [hupd]
        · simp [hr]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · intro ⟨rp, ep⟩ _ hne; simp only [envOut_e, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hr : r₁ = rp
        · subst hr
          by_cases hupd : Function.update ep s' none = Function.update e₂ s' none
          · have hne' : e₁ s' ≠ ep s' := fun h => hne (Prod.ext rfl (funext fun q => by
              dsimp only
              by_cases hq : q = s'
              · subst hq; rw [Function.update_self]; exact h.symm
              · rw [Function.update_of_ne hq]
                have hq' := congrFun hupd q
                rwa [Function.update_of_ne hq, Function.update_of_ne hq] at hq'))
            have hz : ∏ q, K q (e₁ q) (ep q) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ s') (by rw [hK1 s' hs', Matrix.one_apply, if_neg hne'])
            simp [hz]
          · simp [hupd]
        · simp [hr]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hE_comm_op1 : ∀ (a : TC.Addr P.L),
        (a = .ref ∨ ∃ s' : Fin P.L, P.pattern s' = true ∧ (a = .slotIn s' ∨ a = .slotOut s')) →
        ∀ B : CMatrix (TC.Dat k), Commute envOut_e (ℛ.op1 a B) := fun a ha B => by
      rcases ha with rfl | ⟨s', hs', rfl | rfl⟩
      · ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (r₁, e₂), Finset.sum_eq_single (r₂, e₁)]
        · simp only [envOut_e, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
            TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, TC.Lens.link,
            and_true, true_and, if_true, one_mul, mul_one]
          cases rL.get r₁ <;> cases rL.get r₂ <;> simp [mul_comm]
        · intro ⟨rp, ep⟩ _ hne
          simp only [envOut_e, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
            TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
          by_cases h1 : rp = r₂
          · have h2 : e₁ ≠ ep := fun h => hne (Prod.ext h1 h.symm)
            rw [h1]; cases rL.get r₁ <;> cases rL.get r₂ <;> simp [h2, h2.symm, Option.elim]
          · simp [h1]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · intro ⟨rp, ep⟩ _ hne
          simp only [envOut_e, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
            TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
          by_cases h1 : r₁ = rp
          · have h2 : ep ≠ e₂ := fun h => hne (Prod.ext h1.symm h)
            rw [← h1]; cases rL.get r₁ <;> cases rL.get r₂ <;> simp [h2, h2.symm, Option.elim]
          · simp [h1]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · rw [op1_slot_eq_uva s' (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))) (.slotIn s') B rfl]
        exact hE_comm_slot s' hs' _ B
      · rw [op1_slot_eq_uva s' (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))) (.slotOut s') B rfl]
        exact hE_comm_slot s' hs' _ B
    unfold transJRef; dsimp only
    refine Commute.mul_left ?_ ?_
    · exact ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
        (fun B => hE_comm_op1 (.slotIn t) (Or.inr ⟨t, ht, Or.inl rfl⟩) B)
        (fun q hq B => by
          simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          obtain ⟨s', hs', rfl⟩ := hq
          exact hE_comm_op1 (.slotIn s') (Or.inr ⟨s', hs'.1.1, Or.inl rfl⟩) B)
        (cs.lam / HP.β)).2.2.2 (hE_comm_op1 .ref (Or.inl rfl))).symm
    · change Commute (ℛ.op2 .ref (.slotIn t) 1) envOut_e
      rw [ℛ.op2_one (by simp)]
      exact (hE_comm_op1 .ref (Or.inl rfl) 1).symm.mul_left (hE_comm_op1 (.slotIn t) (Or.inr ⟨t, ht, Or.inl rfl⟩) 1).symm
  exact (hT_comm.mul_left hO_comm).smul_left _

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
        (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t s.1.1) *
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
              (transJRef P rL hrL des (cs.lam / HP.β) t r *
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
    (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *
      ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
  calc _ = ∑ r ∈ GoodR, if r t = none then
          (8 : ℝ) ^ 2 * ∑ ω, ‖(LtSample P (LC.Ref k × SupRem k HP.m)
            (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
            TC.Lens.Lawful.empty hrL.fst des HP.a (normSupplyM g) t r *ᵥ (C_t r *ᵥ rf g r)) ω‖ ^ 2
          else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrt : r t = none
        · rw [if_pos hrt, if_pos hrt]
          have hdiag_ord := ordPairOp_true_one_eq_diagonal_uva (k := k)
          have hD_ord : envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) =
              Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
                match ordPart (p.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := by
            rw [hdiag_ord]; ext ⟨ra, ea⟩ ⟨rb, eb⟩
            simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
            by_cases h : (ra, ea) = (rb, eb)
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              simp <;> cases ordPart (ea t) with
              | none => rfl
              | some p => rcases p with ⟨b, x, y, z⟩; rfl
            · rw [if_neg h]; split_ifs with h1 h2 h3
              · exfalso; exact h (Prod.ext h1 (funext fun q => by
                  by_cases hq : q = t
                  · subst hq; exact h3
                  · simpa [hq] using congrFun h2 q))
              all_goals simp
          have hO_comm_op1' : ∀ (a : TC.Addr P.L), a = .slotOut t ∨ (∃ s : Fin P.L, P.pattern s = false ∧ a = .slotOut s) →
              ∀ A : CMatrix (TC.Dat k), Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) ((uvRefEnvRegs P.L k).op1 a A) := fun a ha A => by
            rw [hD_ord]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
            rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
            by_cases h0 : (uvRefEnvRegs P.L k).op1 a A (r₁, e₁) (r₂, e₂) = 0
            · simp [h0]
            · rw [mul_comm]; congr 1
              have hlink : ((uvRefEnvRegs P.L k).lens a).link (r₁, e₁) (r₂, e₂) ≠ none :=
                fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
              cases hg1 : ((uvRefEnvRegs P.L k).lens a).get (r₁, e₁) <;>
                cases hg2 : ((uvRefEnvRegs P.L k).lens a).get (r₂, e₂) <;>
                simp [TC.Lens.link, hg1, hg2] at hlink
              have hset := congrFun (congrArg Prod.snd hlink) t; dsimp only
              have ⟨s, hs⟩ : ∃ s, a = .slotOut s := by rcases ha with rfl | ⟨s, _, rfl⟩; exact ⟨t, rfl⟩; exact ⟨s, rfl⟩
              subst hs
              by_cases hst : t = s
              · subst hst; simp only [uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
                  TC.slotOutLens, Function.update_self] at hset
                rw [← hset]
                cases e₁ t with
                | none => simp [TC.Lens.option]
                | some l => cases l with
                  | inl x => cases x <;> simp [ordPart, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, LC.Lab2.vField]
                  | inr x => cases x <;> simp [ordPart, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, LC.Lab2.vField]
              · simp only [uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
                  TC.slotOutLens, Function.update_of_ne hst] at hset; rw [hset]
          have hcomm_CL : Commute (C_t r) (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r)) := by
            have hT_comm_op1' : ∀ (a : TC.Addr P.L), a = .slotOut t ∨ (∃ s : Fin P.L, P.pattern s = false ∧ a = .slotOut s) →
                ∀ A : CMatrix (TC.Dat k), Commute (transJRef P rL hrL des (cs.lam / HP.β) t r) ((uvRefEnvRegs P.L k).op1 a A) := fun a ha A => by
              let ℛ := uvRefEnvRegs P.L k
              have hne_t : a ≠ .slotIn t := by rcases ha with rfl | ⟨s, _, rfl⟩ <;> simp
              have hne_ref : a ≠ .ref := by rcases ha with rfl | ⟨s, _, rfl⟩ <;> simp
              have hne_pri : ∀ q ∈ priorRegsB P des r t, a ≠ q := fun q hq he => by
                simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                obtain ⟨s', hs', hs'_eq⟩ := hq; rw [← hs'_eq] at he
                rcases ha with rfl | ⟨s, hps, rfl⟩
                · cases he
                · cases he
              exact transJRef_commute_op1_uva P des (cs.lam / HP.β) t r a A hne_t hne_ref hne_pri
            have hC_ref_comm : Commute (transJRef P rL hrL des (cs.lam / HP.β) t r *
                envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) (LtRef P rL hrL des HP.a (normSupplyM g) t r) := by
              let ℛ := uvRefEnvRegs P.L k
              unfold LtRef; refine Commute.sum_right _ _ _ fun s hs => ?_
              obtain ⟨hps, hst, _⟩ := (Finset.mem_filter.mp hs).2
              have hslot_ne : ∀ (a : TC.Addr P.L), a = .ref ∨ a = .slotIn t ∨ a ∈ priorRegsB P des r t →
                  ∀ B : CMatrix (TC.Dat k), ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
                    Commute (envRegOpRE (R := LC.Ref k) s M) (ℛ.op1 a B) := fun a ha B M => by
                have hne_s : ∀ s', P.pattern s' = true → s ≠ s' := fun s' hs' he => by subst he; rw [hps] at hs'; cases hs'
                rcases ha with rfl | rfl | ha
                · ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (r₁, e₂), Finset.sum_eq_single (r₂, e₁)]
                  · simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
                      TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, TC.Lens.link,
                      and_true, true_and, if_true, one_mul, mul_one]
                    cases rL.get r₁ <;> cases rL.get r₂ <;> simp [mul_comm]
                  · intro ⟨rp, ep⟩ _ hne
                    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
                      TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
                    by_cases h1 : rp = r₂
                    · have h2 : e₁ ≠ ep := fun h => hne (Prod.ext h1 h.symm)
                      rw [h1]; cases rL.get r₁ <;> cases rL.get r₂ <;> simp [h2, h2.symm, Option.elim]
                    · simp [h1]
                  · intro hm'; exact absurd (Finset.mem_univ _) hm'
                  · intro ⟨rp, ep⟩ _ hne
                    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
                      TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
                    by_cases h1 : r₁ = rp
                    · have h2 : ep ≠ e₂ := fun h => hne (Prod.ext h1.symm h)
                      rw [← h1]; cases rL.get r₁ <;> cases rL.get r₂ <;> simp [h2, h2.symm, Option.elim]
                    · simp [h1]
                  · intro hm'; exact absurd (Finset.mem_univ _) hm'
                · rw [op1_slot_eq_uva t (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))) (.slotIn t) B rfl]
                  exact commute_envRegOpRE_slot_uva s t hst.ne M _ B
                · simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                  obtain ⟨s', hs', rfl⟩ := ha
                  rw [op1_slot_eq_uva s' (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))) (.slotIn s') B rfl]
                  exact commute_envRegOpRE_slot_uva s s' (hne_s s' hs'.1.1) M _ B
              have hT_env : ∀ M, Commute (transJRef P rL hrL des (cs.lam / HP.β) t r) (envRegOpRE (R := LC.Ref k) s M) := fun M => by
                unfold transJRef; dsimp only
                refine Commute.mul_left ?_ ?_
                · exact ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
                    (fun B => hslot_ne (.slotIn t) (Or.inr (Or.inl rfl)) B M)
                    (fun q hq B => hslot_ne q (Or.inr (Or.inr hq)) B M)
                    (cs.lam / HP.β)).2.2.2 (fun B => hslot_ne .ref (Or.inl rfl) B M)).symm
                · change Commute (ℛ.op2 .ref (.slotIn t) 1) (envRegOpRE (R := LC.Ref k) s M)
                  rw [ℛ.op2_one (by simp)]
                  exact (hslot_ne .ref (Or.inl rfl) 1 M).symm.mul_left (hslot_ne (.slotIn t) (Or.inr (Or.inl rfl)) 1 M).symm
              have hO_env : ∀ M, Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) (envRegOpRE (R := LC.Ref k) s M) := fun M => by
                rw [hD_ord]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
                by_cases h0 : envRegOpRE (R := LC.Ref k) s M (r₁, e₁) (r₂, e₂) = 0
                · simp [h0]
                · rw [mul_comm]; congr 1
                  have hupd : Function.update e₁ s none = Function.update e₂ s none := by
                    by_contra hne; apply h0; simp [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.of_apply, hne]
                  have ht_eq : e₁ t = e₂ t := by simpa [hst.ne'] using congrFun hupd t
                  dsimp only; rw [ht_eq]
              have hT_in : ∀ A, Commute (transJRef P rL hrL des (cs.lam / HP.β) t r) (ℛ.op1 (.slotIn s) A) := fun A =>
                transJRef_commute_op1_uva P des (cs.lam / HP.β) t r (.slotIn s) A (by simp [hst.ne]) (by simp) fun q hq => by
                  simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  obtain ⟨s', hs', rfl⟩ := hq; exact fun he => by
                    cases he; rw [hps] at hs'; exact Bool.false_ne_true hs'.1.1
              have hO_in : ∀ A, Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) (ℛ.op1 (.slotIn s) A) := fun A => by
                rw [hD_ord]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
                by_cases h0 : ℛ.op1 (.slotIn s) A (r₁, e₁) (r₂, e₂) = 0
                · simp [h0]
                · rw [mul_comm]; congr 1
                  have hlink : (ℛ.lens (.slotIn s)).link (r₁, e₁) (r₂, e₂) ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
                  cases hg1 : (ℛ.lens (.slotIn s)).get (r₁, e₁) <;> cases hg2 : (ℛ.lens (.slotIn s)).get (r₂, e₂) <;>
                    simp [TC.Lens.link, hg1, hg2] at hlink
                  have hset := congrFun (congrArg Prod.snd hlink) t
                  simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
                    TC.slotInLens, Function.update_of_ne hst.ne'] at hset
                  dsimp only; rw [hset]
              have hcs := fun A => (hT_comm_op1' (.slotOut s) (Or.inr ⟨s, hps, rfl⟩) A).mul_left (hO_comm_op1' (.slotOut s) (Or.inr ⟨s, hps, rfl⟩) A)
              have hct := fun A => (hT_comm_op1' (.slotOut t) (Or.inl rfl) A).mul_left (hO_comm_op1' (.slotOut t) (Or.inl rfl) A)
              have hcb := commute_bellAt_pair_uva ℛ (by simp [hst.ne]) hcs hct
              refine (((((hT_env _).mul_left (hO_env _)).mul_right ((hT_env _).mul_left (hO_env _))).mul_right
                ((hT_in _).mul_left (hO_in _))).mul_right ?_).smul_right _
              unfold EstSample sampleE
              exact ((hcs _).mul_right hcb).mul_right (hcs _)
            dsimp only [C_t, ordSideOp]; rw [ht, ← supA_liftSupRE_envRegOpRE, ← supA_liftSupRE_mul]
            refine Commute.smul_left ?_ _
            rw [Commute, SemiconjBy, ← supA_liftSupRE_mul, ← supA_liftSupRE_mul]
            exact congrArg (supA_liftSupRE (m := HP.m) P) hC_ref_comm.eq
          have hO_L : Commute (ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
              (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r)) := by
            let ℛ := uvRefEnvRegs P.L k
            have hO_ref_L : Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1))
                (LtRef P rL hrL des HP.a (normSupplyM g) t r) := by
              unfold LtRef; refine Commute.sum_right _ _ _ fun s hs => ?_
              obtain ⟨hps, hst, _⟩ := (Finset.mem_filter.mp hs).2
              have hO_env : ∀ M, Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) (envRegOpRE (R := LC.Ref k) s M) := fun M => by
                rw [hD_ord]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
                by_cases h0 : envRegOpRE (R := LC.Ref k) s M (r₁, e₁) (r₂, e₂) = 0
                · simp [h0]
                · rw [mul_comm]; congr 1
                  have hupd : Function.update e₁ s none = Function.update e₂ s none := by
                    by_contra hne; apply h0; simp [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.of_apply, hne]
                  have ht_eq : e₁ t = e₂ t := by simpa [hst.ne'] using congrFun hupd t
                  dsimp only; rw [ht_eq]
              have hO_in : ∀ A, Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) (ℛ.op1 (.slotIn s) A) := fun A => by
                rw [hD_ord]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
                by_cases h0 : ℛ.op1 (.slotIn s) A (r₁, e₁) (r₂, e₂) = 0
                · simp [h0]
                · rw [mul_comm]; congr 1
                  have hlink : (ℛ.lens (.slotIn s)).link (r₁, e₁) (r₂, e₂) ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
                  cases hg1 : (ℛ.lens (.slotIn s)).get (r₁, e₁) <;> cases hg2 : (ℛ.lens (.slotIn s)).get (r₂, e₂) <;>
                    simp [TC.Lens.link, hg1, hg2] at hlink
                  have hset := congrFun (congrArg Prod.snd hlink) t
                  simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
                    TC.slotInLens, Function.update_of_ne hst.ne'] at hset
                  dsimp only; rw [hset]
              have hcs := fun A => hO_comm_op1' (.slotOut s) (Or.inr ⟨s, hps, rfl⟩) A
              have hct := fun A => hO_comm_op1' (.slotOut t) (Or.inl rfl) A
              have hcb := commute_bellAt_pair_uva ℛ (by simp [hst.ne]) hcs hct
              refine (((((hO_env _).mul_right (hO_env _)).mul_right (hO_in _)).mul_right ?_)).smul_right _
              unfold EstSample sampleE
              exact ((hcs _).mul_right hcb).mul_right (hcs _)
            dsimp only [ordSideOp]; rw [ht, ← supA_liftSupRE_envRegOpRE]
            rw [Commute, SemiconjBy, ← supA_liftSupRE_mul, ← supA_liftSupRE_mul]
            exact congrArg (supA_liftSupRE (m := HP.m) P) hO_ref_L.eq
          have heq_v : supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r) =
            (8 : ℂ) • (LtSample P (LC.Ref k × SupRem k HP.m)
              (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
              TC.Lens.Lawful.empty hrL.fst des HP.a (normSupplyM g) t r *ᵥ (C_t r *ᵥ rf g r)) := by
            rw [← supA_liftSupRE_LtRef_eq_LtSample, supA_liftSupRE_mul]
            calc (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *
                    supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r)) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)
                = (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *
                    (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r) *
                      ordSideOp P (LC.Ref k × SupRem k HP.m) k t)) *ᵥ rf g r := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *
                    (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *
                      supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r))) *ᵥ rf g r := by
                    rw [hO_L.eq]
              _ = ((8 : ℂ) • (C_t r * supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r))) *ᵥ rf g r := by
                    simp only [C_t, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
                      show (8 : ℂ) * 8⁻¹ = 1 by norm_num, one_smul, Matrix.mul_assoc]
              _ = (8 : ℂ) • (supA_liftSupRE (m := HP.m) P (LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                    (C_t r *ᵥ rf g r)) := by
                    rw [hcomm_CL.eq]; simp only [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
          rw [heq_v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by simp [Pi.smul_apply, norm_mul, mul_pow]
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
                          by_contra hc'; push_neg at hc'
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


open Classical in
set_option maxHeartbeats 4000000 in
/-- Tonelli integrability and tail integral bound for `ft` from `htail_t`. -/
theorem derivU_h_ft_intonelli_le {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (t : Fin P.L) :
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
      (ν_good ν_pad : Measure Ω_t) [IsFiniteMeasure (ν_good + ν_pad)],
      0 < A →
      ν_good = (((Measure.count : Measure S_t).prod ((cgaussPi (TC.Dat k × TC.Dat k)).prod μP2)).withDensity
          fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2)).map (fun q => (some q.1, q.2.1, q.2.2)) →
      ν_pad = ((supplyMeasure (c := TC.Dat k) (2 * HP.m)).withDensity
          fun g => ENNReal.ofReal (1 - (∑ s : S_t, ∫ p, dt s g p ∂μP2) / supplyDensity (c := TC.Dat k) (2 * HP.m) g)).map
          (fun g => ((none, g, (0, 0)) : Ω_t)) →
      (∀ s g q, 0 ≤ dt s g q) →
      (∀ s, Continuous fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) => dt s gp.1 gp.2) →
      (∀ s g q, dt s g q = ∑ a : αs s, ∑ z : Zs s,
        ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card q.1 q.2 *ᵥ ξs s g a) z‖ ^ 2) →
      (∀ u : ℝ, reserveU0 ≤ u →
        (ν_good + ν_pad).real ({ω | A * u ^ 3 * HP.b < max 1 ‖supplyM ω.2.1‖ * ‖gaussDiff ω.2.2.1 ω.2.2.2‖} ∩ {ω | ω.1.isSome}) ≤
          C_tail * Real.exp (-(u * Fintype.card (TC.Dat k) / 204))) →
      let ft (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
        ∑ s : S_t, ∫ q in {q | T < Yval g q}, Yval g q ^ 2 * dt s g q ∂μP2
      Integrable ft (cgaussPi (TC.Dat k × TC.Dat k)) ∧
      ∫ g, ft g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
        7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) := by
  classical
  intro mask S_t C_u C_dr C_r C_mat A C_tail T μP2 Yval Ω_t
    Zs _ _ αs _ ξs dt _ _ _ _ ν_good ν_pad _ hA_pos hν_g hν_p hdt0 hdt_cont hdt_eq htail_t ft
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hn_eq : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  let μ_t : Measure Ω_t := ν_good + ν_pad
  let G_t : Set Ω_t := {ω | ω.1.isSome}
  have hGt_meas : MeasurableSet G_t := by
    change MeasurableSet ((fun ω : Ω_t => ω.1) ⁻¹' {o : Option S_t | o.isSome})
    exact (MeasurableSet.of_discrete).preimage measurable_fst
  let Y_t (ω : Ω_t) : ℝ := max 1 ‖supplyM ω.2.1‖ * ‖gaussDiff ω.2.2.1 ω.2.2.2‖
  have hYt_meas : Measurable Y_t :=
    ((continuous_const.max continuous_norm_supplyM).measurable.comp (measurable_fst.comp measurable_snd)).mul
      (continuous_gaussDiff_norm.measurable.comp (measurable_snd.comp measurable_snd))
  have hfin_on := integrableOn_sq_product_tail (μ := ν_good + ν_pad) (n := Fintype.card (TC.Dat k)) (C_tail := C_tail)
    hYt_meas hGt_meas Fintype.card_pos hA_pos HP.b_pos (by norm_num [C_tail, C_r]) htail_t
  have h1 := integral_sq_product_tail_le (μ := ν_good + ν_pad) (n := Fintype.card (TC.Dat k)) (C_tail := C_tail)
    hYt_meas hGt_meas Fintype.card_pos hA_pos HP.b_pos (by norm_num [C_tail, C_r]) htail_t
  have hYs : ∀ g, MeasurableSet {p | T < Yval g p} := fun g =>
    measurableSet_lt measurable_const (measurable_const.mul continuous_gaussDiff_norm.measurable)
  have hft0_uva : ∀ g, 0 ≤ ft g := fun g =>
    Finset.sum_nonneg fun s _ => setIntegral_nonneg (hYs g) fun p _ =>
      mul_nonneg (sq_nonneg _) (hdt0 s g p)
  have hlint_eq : ∀ g, ENNReal.ofReal (ft g) =
      ∑ s : S_t, ∫⁻ p in {p | T < Yval g p}, ENNReal.ofReal (Yval g p ^ 2 * dt s g p) ∂μP2 := fun g => by
    have hint_dt_sq' : ∀ (s : S_t), Integrable (fun p => Yval g p ^ 2 * dt s g p) μP2 := fun s => by
      have hsum_eq : (fun p => Yval g p ^ 2 * dt s g p) = fun p =>
          max 1 ‖supplyM g‖ ^ 2 * ∑ a : αs s, ∑ z : Zs s,
            ‖gaussDiff p.1 p.2‖ ^ 2 * ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card p.1 p.2 *ᵥ ξs s g a) z‖ ^ 2 := by
        funext p; rw [hdt_eq s g p]; dsimp only [Yval]; rw [mul_pow, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [hsum_eq]; refine (integrable_finset_sum _ fun a _ => ?_).const_mul _
      have hi := LAppSignedLAAux.integrable_gaussT2_integrand
        (LAppSignedLAAux.gaussT2Integrable_smul_const
          (gaussTs2Integrable_norm_gaussDiff_sq (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card)
          (1 : Matrix (Zs s) (Zs s) ℂ)) (ξs s g a) (ξs s g a)
      refine (LAppSignedLAAux.integrable_complex_re' hi).congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, LAppSignedLAAux.re_star_dotProduct_self', Finset.mul_sum]; rfl
    dsimp only [ft]
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => setIntegral_nonneg (hYs g) fun p _ => mul_nonneg (sq_nonneg _) (hdt0 s g p)]
    exact Finset.sum_congr rfl fun s _ => ofReal_integral_eq_lintegral_ofReal (hint_dt_sq' s).integrableOn
      (Filter.Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hdt0 s g p))
  have hft_meas : Measurable ft := by
    have h : Measurable fun g => ∑ s : S_t, ∫⁻ p in {p | T < Yval g p}, ENNReal.ofReal (Yval g p ^ 2 * dt s g p) ∂μP2 :=
      Finset.measurable_sum _ fun s _ => by
        have hjoint : Measurable fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
            if T < Yval gp.1 gp.2 then ENNReal.ofReal (Yval gp.1 gp.2 ^ 2 * dt s gp.1 gp.2) else 0 := by
          have hYc : Continuous fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
              Yval gp.1 gp.2 :=
            ((continuous_const.max continuous_supplyM_uva.norm).comp continuous_fst).mul
              (continuous_gaussDiff_norm.comp continuous_snd)
          exact Measurable.ite (measurableSet_lt measurable_const hYc.measurable)
            (((hYc.pow 2).mul (hdt_cont s)).measurable.ennreal_ofReal) measurable_const
        convert hjoint.lintegral_prod_right' (ν := μP2) using 1
        funext g
        rw [← lintegral_indicator (hYs g)]
        simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [show ft = fun g => (ENNReal.ofReal (ft g)).toReal from funext fun g =>
      (ENNReal.toReal_ofReal (hft0_uva g)).symm]
    simp_rw [hlint_eq]
    exact h.ennreal_toReal
  have htonelli : ∫⁻ g, ENNReal.ofReal (ft g) ∂cgaussPi (TC.Dat k × TC.Dat k) =
      ∫⁻ ω in {ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t, ENNReal.ofReal (Y_t ω ^ 2) ∂μ_t := by
    have hS_meas : MeasurableSet ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t) :=
      (measurableSet_lt measurable_const hYt_meas).inter hGt_meas
    have hm_some : Measurable (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) :=
      ((Measurable.of_discrete (f := (some : S_t → Option S_t))).comp measurable_fst).prodMk measurable_snd
    have hm_none : Measurable (fun g : TC.Dat k × TC.Dat k → ℂ => ((none, g, (0, 0)) : Ω_t)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hpre_meas : MeasurableSet ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t)) :=
      hm_some hS_meas
    have hdt_m : Measurable (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        ENNReal.ofReal (dt q.1 q.2.1 q.2.2)) :=
      measurable_from_prod_countable_right fun s => (hdt_cont s).measurable.ennreal_ofReal
    have hY2_m : Measurable (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        ENNReal.ofReal (Y_t (some q.1, q.2.1, q.2.2) ^ 2)) :=
      (hYt_meas.pow_const 2).ennreal_ofReal.comp hm_some
    have hind_m : Measurable (Set.indicator ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t))
        (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2) * ENNReal.ofReal (Y_t (some q.1, q.2.1, q.2.2) ^ 2))) :=
      (hdt_m.mul hY2_m).indicator hpre_meas
    have hslice_m : ∀ s : S_t, Measurable (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        Set.indicator ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
          (some q.1, q.2.1, q.2.2)) ⁻¹' ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t))
          (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2) * ENNReal.ofReal (Y_t (some q.1, q.2.1, q.2.2) ^ 2)) (s, gp)) := fun s =>
      hind_m.comp (measurable_const.prodMk measurable_id)
    have hpad0 : ∫⁻ ω in {ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t, ENNReal.ofReal (Y_t ω ^ 2) ∂ν_pad = 0 := by
      rw [hν_p, setLIntegral_map hS_meas (hYt_meas.pow_const 2).ennreal_ofReal hm_none]
      have : (fun g : TC.Dat k × TC.Dat k → ℂ => ((none, g, (0, 0)) : Ω_t)) ⁻¹' ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t) = ∅ := by
        ext g
        change (A * reserveU0 ^ 3 * HP.b < Y_t (none, g, (0, 0)) ∧ false = true) ↔ False
        simp
      rw [this]
      simp
    symm
    rw [show μ_t = ν_good + ν_pad from rfl, Measure.restrict_add, lintegral_add_measure, hpad0, add_zero,
      hν_g, setLIntegral_map hS_meas (hYt_meas.pow_const 2).ennreal_ofReal hm_some,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hdt_m hY2_m hpre_meas,
      ← lintegral_indicator hpre_meas]
    change (∫⁻ q, Set.indicator ((fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t))
        (fun q => ENNReal.ofReal (dt q.1 q.2.1 q.2.2) * ENNReal.ofReal (Y_t (some q.1, q.2.1, q.2.2) ^ 2)) q
        ∂((Measure.count : Measure S_t).prod ((cgaussPi (TC.Dat k × TC.Dat k)).prod μP2))) = _
    rw [lintegral_prod _ hind_m.aemeasurable, lintegral_count]
    refine Eq.trans (tsum_congr fun s => lintegral_prod _ (hslice_m s).aemeasurable) ?_
    rw [← lintegral_tsum fun s => ((hslice_m s).lintegral_prod_right' (ν := μP2)).aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [hlint_eq g, tsum_fintype]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← lintegral_indicator (hYs g)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    let B := (fun q : S_t × (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        (some q.1, q.2.1, q.2.2)) ⁻¹' ({ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t)
    by_cases hlt : T < Yval g p
    · have h : (s, g, p) ∈ B := ⟨hlt, rfl⟩
      have hp : p ∈ {p | T < Yval g p} := hlt
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hp]
      change ENNReal.ofReal (dt s g p) * ENNReal.ofReal (Yval g p ^ 2) =
        ENNReal.ofReal (Yval g p ^ 2 * dt s g p)
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    · have h : (s, g, p) ∉ B := fun h' => hlt h'.1
      have hp : p ∉ {p | T < Yval g p} := hlt
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hp]
  refine ⟨?_, ?_⟩
  · refine ⟨hft_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hft0_uva), htonelli,
      ← ofReal_integral_eq_lintegral_ofReal hfin_on (ae_of_all _ fun ω => sq_nonneg (Y_t ω))]
    exact ENNReal.ofReal_lt_top
  · calc ∫ g, ft g ∂cgaussPi (TC.Dat k × TC.Dat k)
        = ∫ ω in {ω | A * reserveU0 ^ 3 * HP.b < Y_t ω} ∩ G_t, Y_t ω ^ 2 ∂μ_t := by
            rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hft0_uva)
              hft_meas.aestronglyMeasurable,
              integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (Y_t ω))
              (hYt_meas.pow_const 2).aestronglyMeasurable.restrict, htonelli]
      _ ≤ 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * Fintype.card (TC.Dat k))) := h1
      _ ≤ 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) := by
          rw [hn_eq]


end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp
