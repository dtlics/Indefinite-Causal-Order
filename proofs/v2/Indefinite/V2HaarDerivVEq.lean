import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarDerivVIntegrals

/-!
# V derivative at the test slot and its G cancellation

At the test slot the V derivative combines with the earlier part of the G derivative.
This gives the centered sampled operator from DerivVCalibration. Off-diagonal
terms then vanish by its zero partial trace.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open Indefinite.LApp.LAppDerivUVAux

open private
  Zh_apply_lvl blank_propagateFrom commute_devPrefixRef_slotOp
  commute_envRegOpRE_ordPairOp_true_Ft commute_liftRunRE_propagateFrom LAppDerivUVAux.devPrefixRef
  devPrefixRef_conjTranspose_sum_mulVec_normSq_le devPrefixRef_mulVec_historyWith_eq
  dot_propagateFrom_eq dot_slotOp_ordPair_liftRunRE_slotOp_eq_zero historyWith_blank_ge
  liftRE_conjTranspose_eq liftRE_postOp_eq liftRunRE_conjTranspose_eq liftRunRE_midOp_comm
  liftRunRE_mul_eq liftRunRE_smul_eq liftRunRE_sum_eq mat_pull_L midOp_adj_mul
  normSq_basisInput_eq_one ordPairOp_one_eq_diagonal ordPairOp_true_bf_congr
  pathProj_mul_Zh_eq_coreOp postOp_adj_mul propagateFrom regKraus_none_commute_of_ord
  regKraus_none_conjTranspose_mul_ordProj_mul runWith_insAt_eq_propagate
  slotOp_derivDVB_g_eq_local slotOp_derivDVB_v_eq slotOp_mul_zetaInsOp slotOp_preserves_ne
  sum_devOutRef_conj_mul_eq_prefix sum_devPrefixRef_extend sum_normSq_eq_re_dot
  sum_normSq_mulVec_le suppLERE_mono suppLERE_mul suppLERE_op1_le suppLERE_smul suppLERE_sub
  suppLERE_sum LAppDerivUVAux.zetaDataOp LAppDerivUVAux.zetaInsOp
  from Indefinite.LAppDerivV

namespace LAppDerivUVAux

variable {k D : ℕ}

private theorem commute_envRegOpRE_ordPairOp_true_T
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1))
      (transCalibDiffRef P des θ_val t r) := by
  rw [ordPairOp_one_eq_diagonal true]
  exact commute_envRegOpRE_diag_bf_T P des t _ ordPairOp_true_bf_congr θ_val t r

set_option maxHeartbeats 4000000 in
private theorem derivBV_eq_sum_Rlt {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a θ_val : ℝ) (t : Fin P.L) (ht : P.pattern t = true) (H : LC.PIdx k)
    (henv_supp : ∀ (m : ℕ) (s : Fin P.L), s.1 ≤ m →
      ∀ (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      SuppLERE m (envRegOpRE (R := LC.Ref k) s A))
    (hdisj_env : ∀ (s₁ s₂ : Fin P.L), s₁ ≠ s₂ →
      ∀ (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (envRegOpRE (R := LC.Ref k) s₁ A) (envRegOpRE (R := LC.Ref k) s₂ B))
    (hmul_same : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      envRegOpRE (R := LC.Ref k) j A * envRegOpRE (R := LC.Ref k) j B =
        envRegOpRE (R := LC.Ref k) j (A * B))
    (hsame_comm : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute A B → Commute (envRegOpRE (R := LC.Ref k) j A) (envRegOpRE (R := LC.Ref k) j B))
    (hd_ordProj : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (fun x => (x.1, x.2.1)) =
      (ordPart c).map (fun x => (x.1, x.2.1)) →
      (if (ordPart c').isSome then (1 : ℂ) else 0) = (if (ordPart c).isSome then 1 else 0))
    (hd_ordSign : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (fun x => (x.1, x.2.1)) =
      (ordPart c).map (fun x => (x.1, x.2.1)) →
      (match ordPart c' with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) =
      (match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0))
    (hordProj_diag : ordProj k = Matrix.diagonal (fun c => if (ordPart c).isSome then (1 : ℂ) else 0))
    (hordSign_diag : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0))
    (hcomm_env_Ji : ∀ (j s : Fin P.L) (r₀ : SampleSeq P.L des)
      (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      (∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
          (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
        (Ji (uvRefEnvRegs P.L k) des P.pattern a s r₀ .ref))
    (hcomm_env_Est : ∀ (j s t' : Fin P.L) (hst : s ≠ t') (r₀ : SampleSeq P.L des)
      (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      (∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
          (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
        (EstSample (uvRefEnvRegs P.L k) des P.pattern a s t' r₀))
    (hcomm_env_trans : ∀ (j t' : Fin P.L) (r₀ : SampleSeq P.L des) (H' : LC.PIdx k)
      (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      (∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
          (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
        (transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t' r₀ (LC.pauli H')ᵀ)) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ := uvRefEnvRegs P.L k
    let Rlt := Finset.univ.filter (fun r : SampleSeq P.L des =>
      ∀ j : Fin P.L, t.1 ≤ j.1 → r j = none)
    derivBV P des a θ_val H t =
      ∑ r₀ ∈ Rlt, (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
        ((4 ^ k : ℂ)⁻¹ • (envRegOpRE (R := LC.Ref k) t (ordProj k) *
          envRegOpRE (R := LC.Ref k) t (ordSignOp k) *
          transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
            (2 : ℂ) • (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
              envRegOpRE (R := LC.Ref k) s (ordProj k) *
              Ji ℛ des P.pattern a s r₀ .ref *
              EstSample ℛ des P.pattern a s t r₀))) *
        LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ := by
  intro rL hrL ℛ Rlt
  let F (r : SampleSeq P.L des) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
      (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
        (envRegOpRE (R := LC.Ref k) s (if r s = none then ordProj k else 0) *
          envRegOpRE (R := LC.Ref k) t (if r t = none then ordProj k else 0) *
          envRegOpRE (R := LC.Ref k) s (ordSignOp k) * envRegOpRE (R := LC.Ref k) t (ordSignOp k) *
          Ji ℛ des P.pattern a s r .ref *
          transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ *
          EstSample ℛ des P.pattern a s t r))
  have hbv_def : derivBV P des a θ_val H t =
      ∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ * F r * devOutRef (LC.Ref k) P.L des r := by
    unfold derivBV; rw [if_pos ht]
  rw [hbv_def, sum_devOutRef_conj_mul_eq_prefix P.L des (t.1 + 1) F
    (fun r r₁ r₂ e₁ e₂ => by
      have hsupp : SuppLERE t.1 (F r) := suppLERE_sum _ fun s hs => by
        have hsp := (Finset.mem_filter.mp hs).2
        have hs_ne : s ≠ t := fun h => by subst h; exact lt_irrefl _ hsp.2
        exact suppLERE_smul _ (suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
          (suppLERE_mul (suppLERE_mul (suppLERE_mul
            (henv_supp t.1 s (by omega) _) (henv_supp t.1 t le_rfl _))
            (henv_supp t.1 s (by omega) _)) (henv_supp t.1 t le_rfl _))
          (by rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inl rfl⟩) _))))
          (suppLE_transURef P rL hrL des θ_val t r _))
          (by rw [EstSample_eq_pauli_sum ℛ des P.pattern a hs_ne r]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inr rfl⟩) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨t, by omega, Or.inr rfl⟩) _)))))
      exact hsupp r₁ r₂ e₁ e₂)
    (fun r r' hrr => by
      dsimp only [F]; refine Finset.sum_congr rfl fun s hs => ?_
      have hst : s.1 < t.1 := (Finset.mem_filter.mp hs).2.2
      have hSi_eq : ∀ b, Si des P.pattern b s.1 r = Si des P.pattern b s.1 r' := fun b =>
        Finset.sum_congr rfl fun j hj => by simp [est, hrr j (by have := (Finset.mem_filter.mp hj).2; omega)]
      have hCu_eq : Cu des P.pattern a s r = Cu des P.pattern a s r' := by
        unfold Cu Ci; rw [hSi_eq (uList (P.pattern s))]
      have hCv_eq : Cv des P.pattern a s r = Cv des P.pattern a s r' := by
        unfold Cv Ci; rw [hSi_eq SampleList.v]
      have hJi_eq : Ji ℛ des P.pattern a s r .ref = Ji ℛ des P.pattern a s r' .ref := by
        simp [Ji, hCu_eq]
      have hEst_eq : EstSample ℛ des P.pattern a s t r = EstSample ℛ des P.pattern a s t r' := by
        simp [EstSample, hCv_eq]
      have hT_eq : transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ =
          transURef P rL hrL des θ_val t r' (LC.pauli H)ᵀ := by
        unfold transURef
        exact congrArg (ℛ.op1 (.slotIn t)) (Ui_dependsBefore des P.pattern θ_val t (LC.pauli H)ᵀ
          r r' fun j hj => hrr j (by omega))
      rw [hrr s (by omega), hrr t (Nat.lt_succ_self _), hJi_eq, hT_eq, hEst_eq])]
  have hsplit_t : ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t.1 + 1 ≤ j.1 → r j = none),
        (LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀)ᴴ * F r₀ * LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀ =
      ∑ r₀ ∈ Rlt,
        (LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀)ᴴ * F r₀ * LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀ := by
    symm; refine Finset.sum_subset (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj =>
      (Finset.mem_filter.mp hr).2 j (by omega)⟩) fun r₀ hr₀ hnot => ?_
    have hrt : r₀ t ≠ none := fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
      by_cases hjt : j = t; subst hjt; exact h
      exact (Finset.mem_filter.mp hr₀).2 j (by have : j.1 ≠ t.1 := fun he => hjt (Fin.ext he); omega)⟩)
    have hF0 : F r₀ = 0 := by
      have henv0 : envRegOpRE (R := LC.Ref k) t (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
        ext p₁ p₂; simp [envRegOpRE]
      exact Finset.sum_eq_zero fun s _ => by simp [hrt, henv0]
    simp [hF0]
  rw [hsplit_t]; refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
  have hrt_none : r₀ t = none := (Finset.mem_filter.mp hr₀).2 t le_rfl
  have hstep_none : LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀ =
      envRegOpRE (R := LC.Ref k) t (regKraus des none) * LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ := by
    ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
    · simp only [LAppDerivUVAux.devPrefixRef, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.of_apply, if_true, one_mul]
      by_cases hq : q₁ = q₂
      · subst hq; simp only [if_true, one_mul]
        rw [Finset.sum_eq_single (Function.update e₁ t (e₂ t))]
        · rw [if_pos (by simp [Function.update_idem]), Function.update_self,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
          simp only [Nat.lt_succ_self, if_true, Nat.lt_irrefl, if_false, hrt_none, Function.update_self, one_mul]
          congr 1; refine Finset.prod_congr rfl fun q hq' => ?_
          have hqt : q ≠ t := Finset.ne_of_mem_erase hq'
          rw [Function.update_of_ne hqt]
          have : (q.1 < t.1 + 1) ↔ (q.1 < t.1) := by have : q.1 ≠ t.1 := fun h => hqt (Fin.ext h); omega
          simp [this]
        · intro e' _ he'
          by_cases hupd : Function.update e₁ t none = Function.update e' t none
          · rw [if_pos hupd]
            have hne : e' t ≠ e₂ t := fun hj => he' (funext fun q => by
              by_cases hq' : q = t; subst hq'; simpa using hj
              have := congrFun hupd q; simpa [hq'] using this.symm)
            rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hne]), mul_zero]
          · simp [hupd]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hq]
    · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [envRegOpRE, Matrix.kroneckerMap_apply, Ne.symm hq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hstep_none, Matrix.conjTranspose_mul]
  have hbf_k : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (ordPart (k := k) c').map (fun x => (x.1, x.2.1)) =
      (ordPart (k := k) c).map (fun x => (x.1, x.2.1)) →
      (if (ordPart (k := k) c').isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) =
      (if (ordPart (k := k) c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) :=
    fun c' c h => by cases hc1 : ordPart (k := k) c' <;> cases hc2 : ordPart (k := k) c <;> simp [hc1, hc2] at h ⊢
  have hK_comm_trans : Commute (envRegOpRE (R := LC.Ref k) t (regKraus des none))
      (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) :=
    hcomm_env_trans t t r₀ H _ hbf_k
  have hK_comm_F : Commute (envRegOpRE (R := LC.Ref k) t (regKraus des none)) (F r₀) := by
    dsimp only [F]; refine Commute.sum_right _ _ _ fun s hs => ?_
    have hst : s ≠ t := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hs).2.2
    exact (((((((hdisj_env t s hst.symm _ _).mul_right
      (hsame_comm t _ _ (regKraus_none_commute_of_ord des _ fun c' c h => by
        rw [hrt_none, if_pos rfl] at h; simp only [ordProj, Matrix.diagonal_apply] at h
        by_cases he : c' = c
        · subst he; rfl
        · simp [he] at h))).mul_right
      (hdisj_env t s hst.symm _ _)).mul_right
      (hsame_comm t _ _ (regKraus_none_commute_of_ord des _ fun c' c h => by
        simp only [ordSignOp, Matrix.diagonal_apply] at h
        by_cases he : c' = c
        · subst he; rfl
        · simp [he] at h))).mul_right
      (hcomm_env_Ji t s r₀ _ hbf_k)).mul_right hK_comm_trans).mul_right
      (hcomm_env_Est t s t hst r₀ _ hbf_k)) |>.smul_right _ |>.smul_right _
  have hK2 : (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
      envRegOpRE (R := LC.Ref k) t (ordProj k) *
      envRegOpRE (R := LC.Ref k) t (regKraus des none) =
    (2 : ℂ)⁻¹ • envRegOpRE (R := LC.Ref k) t (ordProj k) := by
    rw [show (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ =
          envRegOpRE (R := LC.Ref k) t (regKraus des none)ᴴ by
        ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp only [envRegOpRE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.of_apply]
        by_cases hr : r₁ = r₂ <;> by_cases hup : Function.update e₁ t none = Function.update e₂ t none <;>
          simp [hr, eq_comm, hup]]
    rw [hmul_same, hmul_same, regKraus_none_conjTranspose_mul_ordProj_mul des]
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hK_mul_self : (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
      envRegOpRE (R := LC.Ref k) t (regKraus des none) *
      envRegOpRE (R := LC.Ref k) t (ordProj k) =
    (2 : ℂ)⁻¹ • envRegOpRE (R := LC.Ref k) t (ordProj k) := by
    have hcomm_KO := hsame_comm t (regKraus des none) (ordProj k)
      (regKraus_none_commute_of_ord des _ fun c' c h => by
        simp only [ordProj, Matrix.diagonal_apply] at h
        by_cases he : c' = c
        · subst he; rfl
        · simp [he] at h)
    rw [Matrix.mul_assoc, hcomm_KO.eq, ← Matrix.mul_assoc, hK2]
  calc (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ * (envRegOpRE t (regKraus des none))ᴴ * F r₀ *
        (envRegOpRE t (regKraus des none) * LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)
      = (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
          ((envRegOpRE t (regKraus des none))ᴴ * envRegOpRE t (regKraus des none) * F r₀) *
          LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (F r₀),
          hK_comm_F.eq.symm]; simp only [Matrix.mul_assoc]
    _ = _ := by
        congr 2; dsimp only [F]
        rw [Finset.mul_sum, Matrix.mul_sum, Finset.smul_sum]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hsp : P.pattern s = false ∧ (s : ℕ) < t
        · rw [if_pos hsp]
          have hst : s ≠ t := fun h => by subst h; exact lt_irrefl _ hsp.2
          rw [if_pos hrt_none]
          by_cases hrs : r₀ s = none
          · rw [if_pos hrs, if_pos ⟨hsp.1, Fin.lt_def.mpr hsp.2, hrs⟩, Matrix.mul_smul, Matrix.mul_smul]
            have hpull : (envRegOpRE t (regKraus des none))ᴴ * envRegOpRE t (regKraus des none) *
                  (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) *
                    envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
                    Ji ℛ des P.pattern a s r₀ .ref *
                    transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
                    EstSample ℛ des P.pattern a s t r₀) =
                (2 : ℂ)⁻¹ • (envRegOpRE t (ordProj k) * envRegOpRE t (ordSignOp k) *
                  transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
                  (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordProj k) *
                    Ji ℛ des P.pattern a s r₀ .ref *
                    EstSample ℛ des P.pattern a s t r₀)) := by
              set K2 := (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
                envRegOpRE (R := LC.Ref k) t (regKraus des none)
              set Ps := envRegOpRE (R := LC.Ref k) s (ordProj k)
              set Pt := envRegOpRE (R := LC.Ref k) t (ordProj k)
              set Zs := envRegOpRE (R := LC.Ref k) s (ordSignOp k)
              set Zt := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
              set Js := Ji ℛ des P.pattern a s r₀ .ref
              set Tt := transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ
              set Est := EstSample ℛ des P.pattern a s t r₀
              have hPs_Zs : Zs * Ps = Ps * Zs := (hsame_comm s (ordSignOp k) (ordProj k) (by
                rw [hordSign_diag, hordProj_diag]; show _ * _ = _ * _
                rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext x; ring)).eq
              have hK2_Ps : K2 * Ps = Ps * K2 := by
                have h1 : (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ * Ps =
                    Ps * (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ := by
                  have h := congrArg Matrix.conjTranspose (hdisj_env s t hst (ordProj k) (regKraus des none))
                  simp only [Matrix.conjTranspose_mul] at h
                  have hPsH : Psᴴ = Ps := by
                    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                    simp only [Ps, envRegOpRE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
                      Matrix.one_apply, Matrix.of_apply, ordProj, Matrix.diagonal_apply]
                    by_cases hr : r₁ = r₂
                    · subst hr
                      by_cases he : e₁ s = e₂ s
                      · rw [he]
                        by_cases hup : Function.update e₁ s none = Function.update e₂ s none
                        · simp only [hup, if_true, one_mul]; cases ordPart (e₂ s) <;> simp
                        · simp [hup, Ne.symm hup]
                      · simp [he, Ne.symm he]
                    · simp [hr, Ne.symm hr]
                  rw [show (envRegOpRE (R := LC.Ref k) s (ordProj k))ᴴ = Ps from hPsH] at h; exact h
                have h2 := hdisj_env t s hst.symm (regKraus des none) (ordProj k)
                dsimp only [K2]; rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
              have hPs_Tt : Ps * Tt = Tt * Ps := (hcomm_env_trans s t r₀ H _ hd_ordProj).eq
              have hZs_Tt : Zs * Tt = Tt * Zs := (hcomm_env_trans s t r₀ H _ hd_ordSign).eq
              have hJs_Tt : Js * Tt = Tt * Js := by
                dsimp only [Js]; rw [Ji_eq_pauli_sum ℛ des P.pattern a s r₀ (by simp)]
                refine (Commute.sum_left _ _ _ fun Q _ => ?_).smul_left _ |>.eq
                have hreg_comm : ∀ (ad : TC.Addr P.L) (ha : ad = .ref ∨ ad = .slotIn s) (B : CMatrix (TC.Dat k)),
                    Commute (ℛ.op1 ad B) Tt := fun ad ha B => by
                  have hne_t : ad ≠ .slotIn t := by
                    rcases ha with rfl | rfl
                    · simp
                    · intro h; exact hst (TC.Addr.slotIn.inj h)
                  exact ℛ.op1_commute hne_t B _
                exact (hreg_comm .ref (Or.inl rfl) _).mul_left (hreg_comm (.slotIn s) (Or.inr rfl) _)
              calc K2 * (Ps * Pt * Zs * Zt * Js * Tt * Est)
                  = Ps * ((K2 * Pt) * (Zs * Zt * Js * Tt * Est)) := by
                      simp only [← Matrix.mul_assoc]; rw [hK2_Ps]
                _ = (2 : ℂ)⁻¹ • (Ps * Pt * Zs * Zt * Js * Tt * Est) := by
                      rw [hK_mul_self, Matrix.smul_mul, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
                _ = (2 : ℂ)⁻¹ • (Pt * Zt * Tt * (Zs * Ps * Js * Est)) := by
                      congr 1; rw [hPs_Zs]
                      calc Ps * Pt * Zs * Zt * Js * Tt * Est
                          = Pt * (Ps * Zs) * Zt * (Js * Tt) * Est := by
                              have h1 := (hdisj_env s t hst (ordProj k) (ordProj k)).eq
                              have h2 := (hdisj_env s t hst (ordSignOp k) (ordSignOp k)).eq
                              simp only [Matrix.mul_assoc] at h1 h2 ⊢
                              rw [← Matrix.mul_assoc Ps Pt, h1]; simp only [Matrix.mul_assoc]
                              rw [← Matrix.mul_assoc Zs Zt, h2]
                        _ = Pt * Zt * (Ps * Zs) * (Tt * Js) * Est := by
                              rw [hJs_Tt]; simp only [Matrix.mul_assoc]
                              rw [← Matrix.mul_assoc Zs Zt, (hdisj_env s t hst _ _).eq,
                                Matrix.mul_assoc Zt Zs, ← Matrix.mul_assoc Ps Zt,
                                (hdisj_env s t hst _ _).eq, Matrix.mul_assoc]
                        _ = Pt * Zt * (Tt * (Ps * Zs)) * Js * Est := by
                              simp only [Matrix.mul_assoc]
                              rw [← Matrix.mul_assoc Zs Tt, hZs_Tt, Matrix.mul_assoc Tt Zs,
                                ← Matrix.mul_assoc Ps Tt, hPs_Tt, Matrix.mul_assoc]
                        _ = Pt * Zt * Tt * (Ps * Zs * Js * Est) := by simp only [Matrix.mul_assoc]
            rw [hpull]; simp only [Matrix.mul_smul, smul_smul]; congr 1; ring
          · rw [if_neg hrs, if_neg (fun h => hrs h.2.2)]
            rw [show envRegOpRE (R := LC.Ref k) s (0 : CMatrix _) = 0 by ext a b; simp [envRegOpRE]]
            simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        · rw [if_neg hsp, if_neg (fun h => hsp ⟨h.1, Fin.lt_def.mp h.2.1⟩)]

set_option maxHeartbeats 4000000 in
private theorem derivV_eq_term_H {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (a θ_val : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des) (H : LC.PIdx k)
    (F₀ : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (v₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hdev_in : Commute (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) ((uvRefEnvRegs P.L k).op1 (.slotIn t) (LC.pauli H)ᵀ))
    (hdev_Zt : Commute (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) (envRegOpRE (R := LC.Ref k) t (ordSignOp k)))
    (hZt_F₀ : Commute (envRegOpRE (R := LC.Ref k) t (ordSignOp k)) F₀)
    (hIn_F₀ : Commute ((uvRefEnvRegs P.L k).op1 (.slotIn t) (LC.pauli H)ᵀ) F₀)
    (hZt_In : Commute (envRegOpRE (R := LC.Ref k) t (ordSignOp k)) ((uvRefEnvRegs P.L k).op1 (.slotIn t) (LC.pauli H)ᵀ))
    (hZt_T : Commute (envRegOpRE (R := LC.Ref k) t (ordSignOp k))
      (transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r₀ (LC.pauli H)ᵀ))
    (hPt_sq : envRegOpRE (R := LC.Ref k) t (ordProj k) * envRegOpRE t (ordProj k) = envRegOpRE t (ordProj k))
    (hZt_sq : envRegOpRE (R := LC.Ref k) t (ordSignOp k) * envRegOpRE t (ordSignOp k) = envRegOpRE t (ordProj k))
    (hF₀_eq : liftRunRE P F₀ *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀) =
      liftRunRE P (FtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a t r₀) *ᵥ
        (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀))
    (hordProj_t_eq : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (envRegOpRE (R := LC.Ref k) t (ordProj k)) X →
      Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1)) X →
      liftRunRE P (envRegOpRE t (ordProj k) * X) *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀) =
        liftRunRE P (envRegOpRE t (ordPairOp true 1) * X) *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀))
    (hc_RHS_P : Commute (envRegOpRE (R := LC.Ref k) t (ordProj k))
      (transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r₀ (LC.pauli H)ᵀ *
        (uvRefEnvRegs P.L k).op1 (.slotIn t) (LC.pauli H)ᵀ *
        FtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a t r₀))
    (hc_RHS_B : Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1))
      (transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r₀ (LC.pauli H)ᵀ *
        (uvRefEnvRegs P.L k).op1 (.slotIn t) (LC.pauli H)ᵀ *
        FtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a t r₀)) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ := uvRefEnvRegs P.L k
    let w₀ := liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀
    liftRunRE P ((LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
      ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordProj k) * envRegOpRE t (ordSignOp k) *
        transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ * F₀)) *
      LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ *
      (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * envRegOpRE t (ordSignOp k))) *ᵥ v₀ =
    (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
      (liftRunRE P ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordPairOp true 1) *
        (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
          ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) *
        FtRef P rL hrL des a t r₀)) *ᵥ w₀) := by
  intro rL hrL ℛ w₀
  have hinner : envRegOpRE t (ordProj k) * envRegOpRE t (ordSignOp k) *
        transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ * F₀ *
        (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * envRegOpRE t (ordSignOp k)) =
      envRegOpRE t (ordProj k) *
        (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
          ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * F₀) := by
    set Pt := envRegOpRE (R := LC.Ref k) t (ordProj k)
    set Zt := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
    set Tt := transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ
    set It := ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ
    calc Pt * Zt * Tt * F₀ * (It * Zt)
        = Pt * Zt * Tt * F₀ * (Zt * It) := by rw [hZt_In.eq]
      _ = Pt * Zt * Tt * (Zt * F₀) * It := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F₀ Zt, hZt_F₀.eq.symm]; simp only [Matrix.mul_assoc]
      _ = Pt * (Zt * Zt) * Tt * (F₀ * It) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Tt Zt, hZt_T.eq.symm]; simp only [Matrix.mul_assoc]
      _ = Pt * Tt * (It * F₀) := by
            rw [hZt_sq, hPt_sq, hIn_F₀.eq.symm]
      _ = Pt * (Tt * It * F₀) := by simp only [Matrix.mul_assoc]
  have hstep1 : (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
        ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordProj k) * envRegOpRE t (ordSignOp k) *
          transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ * F₀)) *
        LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ *
        (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * envRegOpRE t (ordSignOp k)) =
      (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
        ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordProj k) *
          (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
            ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * F₀))) *
        LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ := by
    rw [Matrix.mul_assoc _ (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀),
      (hdev_in.mul_right hdev_Zt).eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ,
      Matrix.smul_mul, ← hinner]
  rw [hstep1, liftRunRE_mul_eq, liftRunRE_mul_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    liftRunRE_conjTranspose_eq]
  congr 1
  rw [liftRunRE_smul_eq, liftRunRE_smul_eq, Matrix.smul_mulVec, Matrix.smul_mulVec]
  congr 1
  set Pt := envRegOpRE (R := LC.Ref k) t (ordProj k)
  set Bt := envRegOpRE (R := LC.Ref k) t (ordPairOp true 1)
  set Tt := transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ
  set It := ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ
  set Ft := FtRef P rL hrL des a t r₀
  change liftRunRE P (Pt * (Tt * It * F₀)) *ᵥ w₀ =
    liftRunRE P (Bt * (Tt * It) * Ft) *ᵥ w₀
  calc liftRunRE P (Pt * (Tt * It * F₀)) *ᵥ w₀
      = liftRunRE P (Pt * (Tt * It)) *ᵥ (liftRunRE P F₀ *ᵥ w₀) := by
          rw [← Matrix.mul_assoc Pt (Tt * It) F₀, liftRunRE_mul_eq, ← Matrix.mulVec_mulVec]
    _ = liftRunRE P (Pt * (Tt * It)) *ᵥ (liftRunRE P Ft *ᵥ w₀) := by rw [hF₀_eq]
    _ = liftRunRE P (Pt * (Tt * It * Ft)) *ᵥ w₀ := by
          rw [Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, Matrix.mul_assoc Pt (Tt * It) Ft]
    _ = liftRunRE P (Bt * (Tt * It * Ft)) *ᵥ w₀ := hordProj_t_eq (Tt * It * Ft) hc_RHS_P hc_RHS_B
    _ = liftRunRE P (Bt * (Tt * It) * Ft) *ᵥ w₀ := by rw [Matrix.mul_assoc Bt (Tt * It) Ft]

set_option maxHeartbeats 4000000 in
/-- **`[H27](b)`, `i = t` combined with `s < t` of `G` at `B`**: combining `derivDV_eq` and
`derivDG_B_lt` gives `I • o_t * transCalibDiffRef t r₀ * FtRef t r₀` per `(t, r₀)`. -/
private theorem derivV_eq_add_derivG_B_lt_sq_le_aux
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω,
        ‖(derivDV_eq P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hpt : ∀ θ : LC.Theta2 k,
      ∑ ω, ‖(derivDV_eq P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ≤
        200 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := fun θ => by
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    let slots := LC.slotOp P (LC.Ref k) VA VB
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ := uvRefEnvRegs P.L k
    let Rlt (t : Fin P.L) := Finset.univ.filter (fun r : SampleSeq P.L des =>
      ∀ j : Fin P.L, t.1 ≤ j.1 → r j = none)
    let w (t : Fin P.L) : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
      if P.pattern t = true then
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
              ∑ r₀ ∈ Rlt t,
                (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                  (Complex.I • (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
                    liftRunRE P (transCalibDiffRef P des HP.a t r₀) *
                    liftRunRE P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                    (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                      (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1))))))
      else 0
    have hside_slot : ∀ (j : Fin P.L) (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
        (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
        (slots j *ᵥ v) ω ≠ 0 →
        ω.2.2 j = none ∨ ∃ l, ω.2.2 j = some (sideLab (P.pattern j) l) := fun j v ω hω => by
      obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
      have hl := left_ne_zero_of_mul h1
      simp only [slots, LC.slotOp_apply] at hl
      split_ifs at hl with hc
      · cases hlab : ω.2.2 j with
        | none => exact Or.inl rfl
        | some lab =>
          right; cases lab with
          | inl a =>
            cases hpat : P.pattern j
            · exact ⟨a, by simp [sideLab]⟩
            · simp [hlab, TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpat] at hl
          | inr b =>
            cases hpat : P.pattern j
            · simp [hlab, TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpat] at hl
            · exact ⟨b, by simp [sideLab]⟩
      · exact absurd rfl hl
    have hside_hist : ∀ (m : ℕ) (s : Fin P.L), s.1 < m →
        ∀ ω, LC.historyWith P slots ψ m ω ≠ 0 →
        ω.2.2 s = none ∨ ∃ l, ω.2.2 s = some (sideLab (P.pattern s) l) := by
      intro m; induction m with
      | zero => intro s hs; omega
      | succ m ih =>
        intro s hs ω hω
        by_cases hmL : m < P.L
        · rw [LC.historyWith_succ P slots ψ hmL] at hω
          obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
          have hmid : ω.2.2 = ω₁.2.2 := by
            have hm' := left_ne_zero_of_mul h1
            simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
            have : ω.2 = ω₁.2 := by by_contra hc; rw [if_neg hc, mul_zero] at hm'; exact hm' rfl
            exact congrArg Prod.snd this
          rw [hmid]
          by_cases hsm : s.1 = m
          · have hse : s = ⟨m, hmL⟩ := Fin.ext hsm; rw [hse]
            exact hside_slot ⟨m, hmL⟩ _ ω₁ (right_ne_zero_of_mul h1)
          · obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
              simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
            have hsne : s ≠ ⟨m, hmL⟩ := fun h => hsm (congrArg Fin.val h)
            rw [slotOp_preserves_ne P VA VB ⟨m, hmL⟩ ω₁ ω₂ (left_ne_zero_of_mul h2) s hsne]
            exact ih s (by omega) ω₂ (right_ne_zero_of_mul h2)
        · rw [LC.historyWith_succ_of_le P slots ψ (not_lt.mp hmL)] at hω
          exact ih s (by omega) ω hω
    have hordProj_eq_pair : ∀ (j : Fin P.L) (b : Bool)
        (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
        (∀ ω, v ω ≠ 0 → ω.2.2 j = none ∨ ∃ l, ω.2.2 j = some (sideLab b l)) →
        liftRunRE P (envRegOpRE (R := LC.Ref k) j (ordProj k)) *ᵥ v =
        liftRunRE P (envRegOpRE (R := LC.Ref k) j (ordPairOp (k := k) b 1)) *ᵥ v := fun j b v hv => by
      funext ω
      have hdiag_mv : ∀ (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
          (liftRunRE P (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) *ᵥ v) ω = d (ω.2.2 j) * v ω := fun d => by
        rw [show liftRunRE P (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) =
          Matrix.diagonal (fun p : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) => d (p.2.2 j)) by
            ext a b'; simp only [liftRunRE, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.of_apply, Matrix.diagonal_apply]
            by_cases h : a = b'
            · subst h; simp
            · rw [if_neg h]; split_ifs with h1 h2 h3 h4
              · exfalso; exact h (Prod.ext h1 (Prod.ext h2 (funext fun q => by
                  by_cases hq : q = j; subst hq; exact h4; have := congrFun h3 q; simpa [hq] using this)))
              all_goals simp, Matrix.mulVec_diagonal]
      have hp_d : ordProj k = Matrix.diagonal (fun c => match ordPart c with | some _ => 1 | none => 0) := by
        ext c' c; simp only [ordProj, Matrix.diagonal_apply]; cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
      have hpair_d : ordPairOp (k := k) b 1 = Matrix.diagonal (fun c => match ordPart c with | some (b', _, _, _) => if b' = b then 1 else 0 | none => 0) := by
        ext c' c; simp only [ordPairOp_apply, Matrix.diagonal_apply]
        by_cases h : c' = c
        · subst h; rw [if_pos rfl]
          cases ordPart c' with
          | none => rfl
          | some p => rcases p with ⟨b', f', u', v'⟩; by_cases hb : b' = b <;> simp [hb]
        · rw [if_neg h]
          cases h1 : ordPart c' with
          | none => rfl
          | some p1 => cases h2 : ordPart c with
            | none => rfl
            | some p2 =>
              rcases p1 with ⟨b1, f1, u1, v1⟩; rcases p2 with ⟨b2, f2, u2, v2⟩
              by_cases hc : b1 = b ∧ b2 = b ∧ f1 = f2
              · rcases hc with ⟨rfl, rfl, rfl⟩
                dsimp only; rw [if_pos ⟨rfl, rfl, rfl⟩, Matrix.one_apply]
                split_ifs with huv
                · exfalso; apply h
                  rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
                  cases c' with | none => simp [ordPart] at h1 | some l1 => cases c with | none => simp [ordPart] at h2 | some l2 =>
                  cases l1 <;> cases l2 <;> rename_i a1 a2 <;> cases a1 <;> cases a2 <;>
                    simp only [ordPart, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
                    simp_all
                · rfl
              · dsimp only; rw [if_neg hc]
      rw [hp_d, hpair_d, hdiag_mv, hdiag_mv]
      by_cases h0 : v ω = 0
      · simp [h0]
      · rcases hv ω h0 with hnone | ⟨l, hl⟩
        · simp [hnone, ordPart]
        · rw [hl]; cases b <;> cases l <;> simp [sideLab, ordPart]
    have henv_supp : ∀ (m : ℕ) (s : Fin P.L), s.1 ≤ m →
        ∀ (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        SuppLERE m (envRegOpRE (R := LC.Ref k) s A) := fun m s hsm A q₁ q₂ e₁ e₂ => by
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hgt : ∀ w : Fin P.L, m + 1 ≤ w.1 → e₁ w = e₂ w
      · rw [if_pos hgt]
        refine congrArg (fun x => (if q₁ = q₂ then (1 : ℂ) else 0) * x) ?_
        have hiff : (Function.update e₁ s none = Function.update e₂ s none) ↔
            (Function.update (fun j : Fin P.L => if j.1 < m + 1 then e₁ j else none) s none =
              Function.update (fun j : Fin P.L => if j.1 < m + 1 then e₂ j else none) s none) := by
          constructor
          · intro h; funext w; by_cases hws : w = s; subst hws; simp
            by_cases hw : w.1 < m + 1
            · rw [Function.update_of_ne hws, Function.update_of_ne hws, if_pos hw, if_pos hw]
              simpa [Function.update_of_ne hws] using congrFun h w
            · rw [Function.update_of_ne hws, Function.update_of_ne hws, if_neg hw, if_neg hw]
          · intro h; funext w; by_cases hws : w = s; subst hws; simp
            by_cases hw : w.1 < m + 1
            · rw [Function.update_of_ne hws, Function.update_of_ne hws]
              have h' := congrFun h w
              simp only [Function.update_of_ne hws] at h'
              rwa [if_pos hw, if_pos hw] at h'
            · rw [Function.update_of_ne hws, Function.update_of_ne hws]; exact hgt w (by omega)
        simp only [if_pos (by omega : s.1 < m + 1)]
        exact if_congr hiff rfl rfl
      · rw [if_neg hgt]; split_ifs with hr hu
        · exfalso; exact hgt fun w hw => by
            have hne : w ≠ s := fun he => by subst he; omega
            simpa [Function.update_of_ne hne] using congrFun hu w
        · simp
        · simp
        · simp
    have hdisj_env : ∀ (s t : Fin P.L), s ≠ t →
        ∀ (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (envRegOpRE (R := LC.Ref k) s A) (envRegOpRE (R := LC.Ref k) t B) := fun s t hst A B => by
      show _ * _ = _ * _; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      have hL : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((if r₁ = p.1 then (1 : ℂ) else 0) * if Function.update e₁ s none = Function.update p.2 s none then A (e₁ s) (p.2 s) else 0) *
            ((if p.1 = r₂ then (1 : ℂ) else 0) * if Function.update p.2 t none = Function.update e₂ t none then B (p.2 t) (e₂ t) else 0) =
          if r₁ = r₂ ∧ Function.update (Function.update e₁ s none) t none = Function.update (Function.update e₂ s none) t none then
            A (e₁ s) (e₂ s) * B (e₁ t) (e₂ t) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · by_cases hr : r₁ = r₂
          · subst hr; simp only [if_true, one_mul, true_and]
            by_cases hu : Function.update (Function.update e₁ s none) t none = Function.update (Function.update e₂ s none) t none
            · rw [if_pos hu, Finset.sum_eq_single (Function.update e₁ s (e₂ s))]
              · have h1 : Function.update e₁ s none = Function.update (Function.update e₁ s (e₂ s)) s none := by simp
                have h2 : Function.update (Function.update e₁ s (e₂ s)) t none = Function.update e₂ t none := by
                  funext q; by_cases hqt : q = t; subst hqt; simp
                  by_cases hqs : q = s; subst hqs; simp [hst]
                  simpa [hqt, hqs] using congrFun hu q
                rw [if_pos h1, if_pos h2, Function.update_self, Function.update_of_ne hst.symm]
              · intro e' _ he'
                by_cases h1 : Function.update e₁ s none = Function.update e' s none
                · by_cases h2 : Function.update e' t none = Function.update e₂ t none
                  · exfalso; apply he'; funext q
                    by_cases hqs : q = s; subst hqs; simpa [hst] using congrFun h2 q
                    simpa [hqs] using (congrFun h1 q).symm
                  · rw [if_pos h1, if_neg h2, mul_zero]
                · rw [if_neg h1, zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [if_neg hu]; refine Finset.sum_eq_zero fun e' _ => ?_
              by_cases h1 : Function.update e₁ s none = Function.update e' s none
              · by_cases h2 : Function.update e' t none = Function.update e₂ t none
                · exfalso; apply hu; funext q
                  by_cases hqt : q = t; subst hqt; simp
                  by_cases hqs : q = s; subst hqs; simp [hqt]
                  have a1 := congrFun h1 q; have a2 := congrFun h2 q
                  simp only [Function.update_of_ne hqt, Function.update_of_ne hqs] at a1 a2 ⊢
                  exact a1.trans a2
                · rw [if_pos h1, if_neg h2, mul_zero]
              · rw [if_neg h1, zero_mul]
          · simp [hr]
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((if r₁ = p.1 then (1 : ℂ) else 0) * if Function.update e₁ t none = Function.update p.2 t none then B (e₁ t) (p.2 t) else 0) *
            ((if p.1 = r₂ then (1 : ℂ) else 0) * if Function.update p.2 s none = Function.update e₂ s none then A (p.2 s) (e₂ s) else 0) =
          if r₁ = r₂ ∧ Function.update (Function.update e₁ s none) t none = Function.update (Function.update e₂ s none) t none then
            B (e₁ t) (e₂ t) * A (e₁ s) (e₂ s) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · by_cases hr : r₁ = r₂
          · subst hr; simp only [if_true, one_mul, true_and]
            by_cases hu : Function.update (Function.update e₁ s none) t none = Function.update (Function.update e₂ s none) t none
            · rw [if_pos hu, Finset.sum_eq_single (Function.update e₁ t (e₂ t))]
              · have h1 : Function.update e₁ t none = Function.update (Function.update e₁ t (e₂ t)) t none := by simp
                have h2 : Function.update (Function.update e₁ t (e₂ t)) s none = Function.update e₂ s none := by
                  funext q; by_cases hqs : q = s; subst hqs; simp
                  by_cases hqt : q = t; subst hqt; simp [hst.symm]
                  simpa [hqt, hqs] using congrFun hu q
                rw [if_pos h1, if_pos h2, Function.update_self, Function.update_of_ne hst]
              · intro e' _ he'
                by_cases h1 : Function.update e₁ t none = Function.update e' t none
                · by_cases h2 : Function.update e' s none = Function.update e₂ s none
                  · exfalso; apply he'; funext q
                    by_cases hqt : q = t; subst hqt; simpa [hst.symm] using congrFun h2 q
                    simpa [hqt] using (congrFun h1 q).symm
                  · rw [if_pos h1, if_neg h2, mul_zero]
                · rw [if_neg h1, zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [if_neg hu]; refine Finset.sum_eq_zero fun e' _ => ?_
              by_cases h1 : Function.update e₁ t none = Function.update e' t none
              · by_cases h2 : Function.update e' s none = Function.update e₂ s none
                · exfalso; apply hu; funext q
                  by_cases hqt : q = t; subst hqt; simp
                  by_cases hqs : q = s; subst hqs; simp [hqt]
                  have a1 := congrFun h1 q; have a2 := congrFun h2 q
                  simp only [Function.update_of_ne hqt, Function.update_of_ne hqs] at a1 a2 ⊢
                  exact a1.trans a2
                · rw [if_pos h1, if_neg h2, mul_zero]
              · rw [if_neg h1, zero_mul]
          · simp [hr]
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR]; split_ifs <;> ring
    have hordSign_sq : ordSignOp k * ordSignOp k = ordProj k := by
      ext c' c; simp only [ordSignOp, ordProj, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single c']
      · cases ho : ordPart c' with
        | none => by_cases h : c' = c <;> simp [h]
        | some p' =>
          rcases p' with ⟨b', f', u', v'⟩
          by_cases h : c' = c
          · subst h; simp; exact_mod_cast LC.flowSign_mul_self f'
          · simp [h]
      · intro x _ hx; rw [if_neg hx.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hordProj_sq : ordProj k * ordProj k = ordProj k := by
      ext c' c; simp only [ordProj, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single c']
      · cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
      · intro x _ hx; rw [if_neg hx.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hdev_comm_env_ge : ∀ (m : ℕ) (r₀ : SampleSeq P.L des) (j : Fin P.L), m ≤ j.1 →
        ∀ (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (LAppDerivUVAux.devPrefixRef P.L des m r₀) (envRegOpRE (R := LC.Ref k) j A) := fun m r₀ j hmj A => by
      show _ * _ = _ * _; ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            LAppDerivUVAux.devPrefixRef P.L des m r₀ (q₁, e₁) p * envRegOpRE j A p (q₂, e₂) =
          if q₁ = q₂ then
            (∏ w ∈ Finset.univ.erase j, if w.1 < m then regKraus des (r₀ w) (e₁ w) (e₂ w) else if e₁ w = e₂ w then 1 else 0) *
            A (e₁ j) (e₂ j) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single q₁]
        · by_cases hq : q₁ = q₂
          · subst hq; simp only [LAppDerivUVAux.devPrefixRef, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.of_apply, if_true, one_mul]
            rw [Finset.sum_eq_single (Function.update e₂ j (e₁ j))]
            · rw [if_pos (by simp), Function.update_self, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [not_lt.mpr hmj, if_false, Function.update_self, if_true, one_mul]
              congr 1; refine Finset.prod_congr rfl fun w hw => by simp [Finset.ne_of_mem_erase hw]
            · intro e' _ he'
              by_cases hu : Function.update e' j none = Function.update e₂ j none
              · have hne : e₁ j ≠ e' j := fun hj => he' (funext fun w => by
                  by_cases hw : w = j; subst hw; simpa using hj.symm
                  have := congrFun hu w; simpa [hw] using this)
                have hp0 : (∏ w : Fin P.L, if w.1 < m then regKraus des (r₀ w) (e₁ w) (e' w)
                    else if e₁ w = e' w then 1 else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg (not_lt.mpr hmj), if_neg hne])
                rw [hp0, zero_mul]
              · simp [hu]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hq]; exact Finset.sum_eq_zero fun _ _ => by simp [envRegOpRE, Matrix.kroneckerMap_apply, hq]
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Ne.symm hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            envRegOpRE j A (q₁, e₁) p * LAppDerivUVAux.devPrefixRef P.L des m r₀ p (q₂, e₂) =
          if q₁ = q₂ then
            A (e₁ j) (e₂ j) *
            (∏ w ∈ Finset.univ.erase j, if w.1 < m then regKraus des (r₀ w) (e₁ w) (e₂ w) else if e₁ w = e₂ w then 1 else 0) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single q₁]
        · by_cases hq : q₁ = q₂
          · subst hq; simp only [LAppDerivUVAux.devPrefixRef, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.of_apply, if_true, one_mul]
            rw [Finset.sum_eq_single (Function.update e₁ j (e₂ j))]
            · rw [if_pos (by simp), Function.update_self, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [not_lt.mpr hmj, if_false, Function.update_self, if_true, one_mul]
              congr 1; refine Finset.prod_congr rfl fun w hw => by simp [Finset.ne_of_mem_erase hw]
            · intro e' _ he'
              by_cases hu : Function.update e₁ j none = Function.update e' j none
              · have hne : e' j ≠ e₂ j := fun hj => he' (funext fun w => by
                  by_cases hw : w = j; subst hw; simpa using hj
                  have := congrFun hu w; simpa [hw] using this.symm)
                have hp0 : (∏ w : Fin P.L, if w.1 < m then regKraus des (r₀ w) (e' w) (e₂ w)
                    else if e' w = e₂ w then 1 else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg (not_lt.mpr hmj), if_neg hne])
                rw [hp0, mul_zero]
              · simp [hu]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hq]; exact Finset.sum_eq_zero fun _ _ => by simp [LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, hq]
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [envRegOpRE, Matrix.kroneckerMap_apply, Ne.symm hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR]; split_ifs <;> ring
    have hmul_same : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        envRegOpRE (R := LC.Ref k) j A * envRegOpRE (R := LC.Ref k) j B =
          envRegOpRE (R := LC.Ref k) j (A * B) := fun j A B => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · by_cases hr : r₁ = r₂
        · subst hr
          simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
            if_true, one_mul]
          by_cases hu : Function.update e₁ j none = Function.update e₂ j none
          · rw [if_pos hu, Matrix.mul_apply,
              ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update e₁ j)))]
            · rw [Finset.sum_image (fun a _ b _ h => by simpa using congrFun h j)]
              exact Finset.sum_congr rfl fun c _ => by simp [Function.update_idem, hu]
            · intro e' _ hnot; by_cases h1 : Function.update e₁ j none = Function.update e' j none
              · exfalso; exact hnot (Finset.mem_image.2 ⟨e' j, Finset.mem_univ _, funext fun q => by
                  by_cases hq : q = j; subst hq; simp; simpa [hq] using congrFun h1 q⟩)
              · simp [h1]
          · rw [if_neg hu]; exact Finset.sum_eq_zero fun e' _ => by
              by_cases h1 : Function.update e₁ j none = Function.update e' j none
              · rw [if_pos h1, if_neg (fun h2 => hu (h1.trans h2)), mul_zero]
              · rw [if_neg h1, zero_mul]
        · simp [envRegOpRE, Matrix.kroneckerMap_apply, hr]
      · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by
          simp [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsame_comm : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute A B → Commute (envRegOpRE (R := LC.Ref k) j A) (envRegOpRE (R := LC.Ref k) j B) :=
      fun j A B hAB => by show _ * _ = _ * _; rw [hmul_same, hmul_same, hAB.eq]
    have hop1_in_env : ∀ (j : Fin P.L) (A : CMatrix (TC.Dat k)),
        ℛ.op1 (.slotIn j) A = envRegOpRE (R := LC.Ref k) j
          ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) := fun j A => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
        TC.Lens.snd, TC.Lens.pi, TC.slotInLens, envRegOpRE, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply, TC.Lens.op_apply, TC.Lens.link]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [if_true, one_mul]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · rw [if_pos hu]
          cases h1 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₁ j) <;>
          cases h2 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₂ j) <;>
          simp
          rename_i v₁ v₂
          have hset : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set (e₁ j) v₂ = e₂ j ↔
              (Function.update e₁ j ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set (e₁ j) v₂) = e₂) := by
            constructor
            · intro hs; funext q; by_cases hq : q = j; subst hq; simpa using hs
              simpa [hq] using congrFun hu q
            · intro hs; simpa using congrFun hs j
          simp [hset]
        · rw [if_neg hu]
          cases h1 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₁ j) with
          | none => simp
          | some v₁ =>
            cases h2 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₂ j) with
            | none => simp
            | some v₂ =>
              simp only
              by_cases hs : Function.update e₁ j
                  ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set (e₁ j) v₂) = e₂
              · exfalso; exact hu (by rw [← hs, Function.update_idem])
              · simp [hs]
      · simp only [if_neg hr, zero_mul]
        cases h1 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₁ j) <;>
        cases h2 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₂ j) <;>
        simp [hr]
    have hop1_out_env : ∀ (j : Fin P.L) (A : CMatrix (TC.Dat k)),
        ℛ.op1 (.slotOut j) A = envRegOpRE (R := LC.Ref k) j
          ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) := fun j A => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
        TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, envRegOpRE, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply, TC.Lens.op_apply, TC.Lens.link]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [if_true, one_mul]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · rw [if_pos hu]
          cases h1 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₁ j) <;>
          cases h2 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₂ j) <;>
          simp
          rename_i v₁ v₂
          have hset : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set (e₁ j) v₂ = e₂ j ↔
              (Function.update e₁ j ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set (e₁ j) v₂) = e₂) := by
            constructor
            · intro hs; funext q; by_cases hq : q = j; subst hq; simpa using hs
              simpa [hq] using congrFun hu q
            · intro hs; simpa using congrFun hs j
          simp [hset]
        · rw [if_neg hu]
          cases h1 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₁ j) with
          | none => simp
          | some v₁ =>
            cases h2 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₂ j) with
            | none => simp
            | some v₂ =>
              simp only
              by_cases hs : Function.update e₁ j
                  ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set (e₁ j) v₂) = e₂
              · exfalso; exact hu (by rw [← hs, Function.update_idem])
              · simp [hs]
      · simp only [if_neg hr, zero_mul]
        cases h1 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₁ j) <;>
        cases h2 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (e₂ j) <;>
        simp [hr]
    have hcomm_op1_in_out : ∀ (t : Fin P.L) (A B : CMatrix (TC.Dat k)),
        Commute (ℛ.op1 (.slotIn t) A) (ℛ.op1 (.slotOut t) B) := fun t A B => by
      rw [hop1_in_env, hop1_out_env]
      refine hsame_comm t _ _ ?_
      show _ * _ = _ * _; ext c' c
      let inOp := (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A
      let outOp := (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op B
      let getTag : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (Bool × Bool × Fin 2 × TC.Dat k × TC.Dat k)
        | some (.inl (.ord f u v)) => some (false, false, f, u, v)
        | some (.inl (.mark f u v)) => some (false, true, f, u, v)
        | some (.inr (.ord f u v)) => some (true, false, f, u, v)
        | some (.inr (.mark f u v)) => some (true, true, f, u, v)
        | _ => none
      let mkTag : (Bool × Bool × Fin 2 × TC.Dat k × TC.Dat k) → Option (LC.Lab2 k ⊕ LC.Lab2 k)
        | (false, false, f, u, v) => some (.inl (.ord f u v))
        | (false, true, f, u, v) => some (.inl (.mark f u v))
        | (true, false, f, u, v) => some (.inr (.ord f u v))
        | (true, true, f, u, v) => some (.inr (.mark f u v))
      have hin : ∀ x y, inOp x y =
          match getTag x, getTag y with
          | some (b1, m1, f1, u1, v1), some (b2, m2, f2, u2, v2) =>
              if b1 = b2 ∧ m1 = m2 ∧ f1 = f2 ∧ v1 = v2 then A u1 u2 else 0
          | _, _ => 0 := fun x y => by
        cases x with
        | none => simp [inOp, getTag, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
        | some l1 => cases y with
          | none => simp [inOp, getTag, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
          | some l2 =>
            cases l1 <;> cases l2 <;> rename_i a1 a2 <;> cases a1 <;> cases a2 <;>
            simp only [inOp, getTag, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
              TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField,
              Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
              Option.bind_some, Option.map_some, Option.elim_none,
              Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
              LC.Lab2.ord.injEq, LC.Lab2.mark.injEq, reduceCtorEq,
              and_self, true_and, false_and, and_false, if_false] <;>
            (try (split_ifs <;> first | rfl | simp))
      have hout : ∀ x y, outOp x y =
          match getTag x, getTag y with
          | some (b1, m1, f1, u1, v1), some (b2, m2, f2, u2, v2) =>
              if b1 = b2 ∧ m1 = m2 ∧ f1 = f2 ∧ u1 = u2 then B v1 v2 else 0
          | _, _ => 0 := fun x y => by
        cases x with
        | none => simp [outOp, getTag, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
        | some l1 => cases y with
          | none => simp [outOp, getTag, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
          | some l2 =>
            cases l1 <;> cases l2 <;> rename_i a1 a2 <;> cases a1 <;> cases a2 <;>
            simp [outOp, getTag, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
              TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
              Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] <;>
            (try (split_ifs <;> first | rfl | (exfalso; tauto) | simp))
      have htag_inj : ∀ p q, getTag p = some q → p = mkTag q := by
        intro p q h
        cases p with
        | none => simp [getTag] at h
        | some l => cases l <;> rename_i a <;> cases a <;> simp [getTag] at h <;> subst h <;> rfl
      have hget_mk : ∀ q, getTag (mkTag q) = some q := by
        rintro ⟨b, m, f, u, v⟩; cases b <;> cases m <;> rfl
      change ∑ x, inOp c' x * outOp x c = ∑ x, outOp c' x * inOp x c
      simp_rw [hin, hout]
      cases h1 : getTag c' with
      | none => simp
      | some p1 => cases h2 : getTag c with
        | none => simp
        | some p2 =>
          rcases p1 with ⟨b1, m1, f1, u1, v1⟩; rcases p2 with ⟨b2, m2, f2, u2, v2⟩
          by_cases heq : b1 = b2 ∧ m1 = m2 ∧ f1 = f2
          · rcases heq with ⟨rfl, rfl, rfl⟩
            rw [Finset.sum_eq_single (mkTag (b1, m1, f1, u2, v1))]
            · rw [Finset.sum_eq_single (mkTag (b1, m1, f1, u1, v2))]
              · simp only [hget_mk, and_self, if_true]; ring
              · intro x _ hx; cases hx' : getTag x with
                | none => simp
                | some q => rcases q with ⟨bq, mq, fq, uq, vq⟩
                            simp only [mul_ite, ite_mul, zero_mul, mul_zero]
                            split_ifs with ha hb
                            · rcases ha with ⟨rfl, rfl, rfl, rfl⟩; rcases hb with ⟨_, _, _, rfl⟩
                              exact absurd (htag_inj x _ hx') hx
                            · rfl
                            · rfl
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x _ hx; cases hx' : getTag x with
              | none => simp
              | some q => rcases q with ⟨bq, mq, fq, uq, vq⟩
                          simp only [mul_ite, ite_mul, zero_mul, mul_zero]
                          split_ifs with ha hb
                          · rcases ha with ⟨rfl, rfl, rfl, rfl⟩; rcases hb with ⟨_, _, _, rfl⟩
                            exact absurd (htag_inj x _ hx') hx
                          · rfl
                          · rfl
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · refine (Finset.sum_eq_zero fun x _ => ?_).trans (Finset.sum_eq_zero fun x _ => ?_).symm <;>
            (cases hx' : getTag x with
             | none => simp
             | some q => rcases q with ⟨bq, mq, fq, uq, vq⟩
                         simp only [mul_ite, ite_mul, zero_mul, mul_zero]
                         split_ifs with ha hb
                         · exact absurd ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.1.trans ha.2.2.1⟩ heq
                         · rfl
                         · rfl)
    have hcomm_env_ref : ∀ (j : Fin P.L) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (B : CMatrix (TC.Dat k)),
        Commute (envRegOpRE (R := LC.Ref k) j A) (ℛ.op1 .ref B) := fun j A B => by
      show _ * _ = _ * _; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            envRegOpRE j A (r₁, e₁) p * ℛ.op1 .ref B p (r₂, e₂) =
          (if Function.update e₁ j none = Function.update e₂ j none then A (e₁ j) (e₂ j) else 0) *
            ((rL.op B) r₁ r₂) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single e₂]
          · simp only [envRegOpRE, TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv,
              TC.refEnvLens, TC.Lens.op_apply, TC.Lens.link, TC.Lens.fst, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.of_apply, if_true, one_mul]
            cases h1 : rL.get r₁ <;> cases h2 : rL.get r₂ <;> simp <;> rfl
          · intro e' _ he'
            simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv,
              TC.refEnvLens, TC.Lens.link, TC.Lens.fst]
            cases rL.get r₁ <;> cases rL.get r₂ <;> simp [he']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by
            simp [envRegOpRE, Matrix.kroneckerMap_apply, Ne.symm hr']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ℛ.op1 .ref B (r₁, e₁) p * envRegOpRE j A p (r₂, e₂) =
          ((rL.op B) r₁ r₂) *
            (if Function.update e₁ j none = Function.update e₂ j none then A (e₁ j) (e₂ j) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single e₁]
          · simp only [envRegOpRE, TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv,
              TC.refEnvLens, TC.Lens.op_apply, TC.Lens.link, TC.Lens.fst, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.of_apply, if_true, one_mul]
            cases h1 : rL.get r₁ <;> cases h2 : rL.get r₂ <;> simp <;> rfl
          · intro e' _ he'
            simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv,
              TC.refEnvLens, TC.Lens.link, TC.Lens.fst]
            cases rL.get r₁ <;> cases rL.get r₂ <;> simp [Ne.symm he']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by
            simp [envRegOpRE, Matrix.kroneckerMap_apply, hr']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR, mul_comm]
    have hside_dev : ∀ (m : ℕ) (r₀ : SampleSeq P.L des) (j : Fin P.L) (b : Bool)
        (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
        (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
        (∀ ω', v ω' ≠ 0 → ω'.2.2 j = none ∨ ∃ l, ω'.2.2 j = some (sideLab b l)) →
        (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des m r₀) *ᵥ v) ω ≠ 0 →
        ω.2.2 j = none ∨ ∃ l, ω.2.2 j = some (sideLab b l) := fun m r₀ j b v ω hv hω => by
      obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
      have hl := left_ne_zero_of_mul h1
      simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at hl
      have hqj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hl)) j (Finset.mem_univ j)
      have hv' := hv ω' (right_ne_zero_of_mul h1)
      by_cases hjm : j.1 < m
      · rw [if_pos hjm] at hqj
        cases hr : r₀ j with
        | none =>
          rw [hr, regKraus, Matrix.diagonal_apply] at hqj
          have heq : ω.2.2 j = ω'.2.2 j := by by_contra hc; exact hqj (if_neg hc)
          rwa [heq]
        | some kv =>
          rw [hr, regKraus, Matrix.of_apply] at hqj
          cases ho1 : ordPart (ω.2.2 j) with
          | none => simp [ho1] at hqj
          | some p1 =>
            cases ho2 : ordPart (ω'.2.2 j) with
            | none => simp [ho1, ho2] at hqj
            | some p2 =>
              rcases p1 with ⟨s1, f1, u1, v1⟩; rcases p2 with ⟨s2, f2, u2, v2⟩
              simp only [ho1, ho2] at hqj
              have hs : s1 = s2 := (by by_contra hc; exact hqj (if_neg fun h => hc h.1))
              have hω1 : ω.2.2 j = some (sideLab s1 (.ord f1 u1 v1)) := by
                cases hc : ω.2.2 j with
                | none => simp [hc, ordPart] at ho1
                | some lab => cases lab with
                  | inl l => cases l <;> simp [hc, ordPart] at ho1; rcases ho1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr l => cases l <;> simp [hc, ordPart] at ho1; rcases ho1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
              have hω2 : ω'.2.2 j = some (sideLab s2 (.ord f2 u2 v2)) := by
                cases hc : ω'.2.2 j with
                | none => simp [hc, ordPart] at ho2
                | some lab => cases lab with
                  | inl l => cases l <;> simp [hc, ordPart] at ho2; rcases ho2 with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr l => cases l <;> simp [hc, ordPart] at ho2; rcases ho2 with ⟨rfl, rfl, rfl, rfl⟩; rfl
              rcases hv' with hnone | ⟨l, hl'⟩
              · rw [hnone] at hω2; exact absurd hω2 (by simp)
              · rw [hl'] at hω2
                have hs2 : s2 = b := by
                  have := Option.some.inj hω2; cases s2 <;> cases b <;> simp [sideLab] at this ⊢
                exact Or.inr ⟨.ord f1 u1 v1, by rw [hω1, hs, hs2]⟩
      · rw [if_neg hjm] at hqj
        have heq : ω.2.2 j = ω'.2.2 j := by by_contra hc; exact hqj (if_neg hc)
        rwa [heq]
    have hcomm_dev_ord : ∀ (m : ℕ) (r₀ : SampleSeq P.L des) (j : Fin P.L)
        (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
        (∀ c' c, (∃ bf, (ordPart c').map (fun x => (x.1, x.2.1)) = some bf ∧
            (ordPart c).map (fun x => (x.1, x.2.1)) = some bf) → d c' = d c) →
        Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
          (LAppDerivUVAux.devPrefixRef P.L des m r₀) := fun m r₀ j d hd => by
      by_cases hjm : j.1 < m
      · show _ * _ = _ * _; ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩
        rw [Matrix.mul_apply, Matrix.mul_apply]
        have hdg : envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d) =
            Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
          by_cases h : (a1, b1) = (a2, b2)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
          · rw [if_neg h]
            by_cases ha : a1 = a2 <;> by_cases hb : Function.update b1 j none = Function.update b2 j none <;>
              by_cases hc' : b1 j = b2 j
            · exact absurd (Prod.ext ha (funext fun q => by
                by_cases hq : q = j; subst hq; exact hc'; have := congrFun hb q; simpa [hq] using this)) h
            all_goals simp [ha, hb, hc']
        rw [← Matrix.mul_apply, ← Matrix.mul_apply, hdg, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases h0 : LAppDerivUVAux.devPrefixRef P.L des m r₀ (q₁, e₁) (q₂, e₂) = 0
        · simp [h0]
        · have hqj := Finset.prod_ne_zero_iff.mp (by
            simp only [LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at h0
            exact right_ne_zero_of_mul h0) j (Finset.mem_univ j)
          rw [if_pos hjm] at hqj
          cases hr : r₀ j with
          | none =>
            rw [hr, regKraus, Matrix.diagonal_apply] at hqj
            have heq : e₁ j = e₂ j := by by_contra hc; exact hqj (if_neg hc)
            dsimp only; rw [heq]; ring
          | some kv =>
            rw [hr, regKraus, Matrix.of_apply] at hqj
            cases ho1 : ordPart (e₁ j) with
            | none => simp [ho1] at hqj
            | some p1 =>
              cases ho2 : ordPart (e₂ j) with
              | none => simp [ho1, ho2] at hqj
              | some p2 =>
                rcases p1 with ⟨s1, f1, u1, v1⟩; rcases p2 with ⟨s2, f2, u2, v2⟩
                simp only [ho1, ho2] at hqj
                have hsf : s1 = s2 ∧ f1 = f2 := by by_contra hc; exact hqj (if_neg hc)
                rw [hd (e₁ j) (e₂ j) ⟨(s1, f1), by simp [ho1], by simp [ho2, hsf.1, hsf.2]⟩]; ring
      · exact (hdev_comm_env_ge m r₀ j (not_lt.mp hjm) _).symm
    have hd_ordProj : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (fun x => (x.1, x.2.1)) =
        (ordPart c).map (fun x => (x.1, x.2.1)) →
        (if (ordPart c').isSome then (1 : ℂ) else 0) = (if (ordPart c).isSome then 1 else 0) := by
      intro c' c h; cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
    have hd_ordSign : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (fun x => (x.1, x.2.1)) =
        (ordPart c).map (fun x => (x.1, x.2.1)) →
        (match ordPart c' with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) =
        (match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
      intro c' c h; cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
      exact congrArg LC.flowSign h.2
    have hd_ordPair : ∀ (b : Bool) (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (fun x => (x.1, x.2.1)) =
        (ordPart c).map (fun x => (x.1, x.2.1)) →
        (match ordPart c' with | some (b', _, _, _) => if b' = b then (1 : ℂ) else 0 | none => 0) =
        (match ordPart c with | some (b', _, _, _) => if b' = b then 1 else 0 | none => 0) := by
      intro b c' c h; cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
      exact congrArg (fun b' => if b' = b then (1 : ℂ) else 0) h.1
    have hordProj_diag : ordProj k = Matrix.diagonal (fun c => if (ordPart c).isSome then (1 : ℂ) else 0) := rfl
    have hordSign_diag : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := rfl
    have hordPair_diag : ∀ b : Bool, ordPairOp (k := k) b 1 = Matrix.diagonal (fun c =>
        match ordPart c with | some (b', _, _, _) => if b' = b then (1 : ℂ) else 0 | none => 0) :=
      ordPairOp_one_eq_diagonal
    have hcomm_env_Ji : ∀ (j s : Fin P.L) (r₀ : SampleSeq P.L des)
        (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
        (∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
            (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) →
        Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
          (Ji ℛ des P.pattern HP.a s r₀ .ref) := fun j s r₀ d hd =>
      (commute_envRegOpRE_diag_bf P des j d hd).2.1 HP.a s r₀
    have hcomm_env_Est : ∀ (j s t : Fin P.L) (hst : s ≠ t) (r₀ : SampleSeq P.L des)
        (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
        (∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
            (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) →
        Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
          (EstSample ℛ des P.pattern HP.a s t r₀) := fun j s t hst r₀ d hd =>
      (commute_envRegOpRE_diag_bf P des j d hd).2.2.1 HP.a s t hst r₀
    have hcomm_env_trans : ∀ (j t : Fin P.L) (r₀ : SampleSeq P.L des) (H : LC.PIdx k)
        (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
        (∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
            (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) →
        Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
          (transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ) := fun j t r₀ H d hd => by
      have hc := commute_envRegOpRE_diag_bf P des j d hd
      exact hc.1 (.slotIn t) _
    have hcomm_op1_in_trans : ∀ (t s : Fin P.L) (hst : s ≠ t) (r₀ : SampleSeq P.L des)
        (A : CMatrix (TC.Dat k)),
        Commute (ℛ.op1 (.slotIn t) A) (Ji ℛ des P.pattern HP.a s r₀ .ref) := fun t s hst r₀ A => by
      rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)]
      refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
      exact (ℛ.op1_commute (by simp) A _).mul_right (ℛ.op1_commute (by simp [hst.symm]) A _)
    have hcomm_op1_in_Est : ∀ (t s : Fin P.L) (hst : s ≠ t) (r₀ : SampleSeq P.L des)
        (A : CMatrix (TC.Dat k)),
        Commute (ℛ.op1 (.slotIn t) A) (EstSample ℛ des P.pattern HP.a s t r₀) := fun t s hst r₀ A => by
      rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hst r₀]
      refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
      exact (ℛ.op1_commute (by simp) A _).mul_right (hcomm_op1_in_out t A _)
    have hordPair_mul_op1_in_one : ∀ (t : Fin P.L) (b : Bool),
        envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) b 1) * ℛ.op1 (.slotIn t) 1 =
          envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) b 1) := fun t b => by
      rw [hop1_in_env, hmul_same]; congr 1
      ext c' c; rw [Matrix.mul_apply, Finset.sum_eq_single c']
      · rw [hordPair_diag]; simp only [Matrix.diagonal_apply, if_true, TC.Lens.op_apply, TC.Lens.link]
        cases ho : ordPart c' with
        | none => simp
        | some p' =>
          rcases p' with ⟨b', f', u', v'⟩
          have hc' : c' = some (sideLab b' (.ord f' u' v')) := by
            cases c' with
            | none => simp [ordPart] at ho
            | some lab => cases lab with
              | inl l => cases l <;> simp [ordPart] at ho; rcases ho with ⟨rfl, rfl, rfl, rfl⟩; rfl
              | inr l => cases l <;> simp [ordPart] at ho; rcases ho with ⟨rfl, rfl, rfl, rfl⟩; rfl
          subst hc'
          cases hc : c with
          | none =>
            simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
          | some lc =>
            cases hb : b' <;> cases lc with
            | inl la =>
              cases la with
              | ord fc uc vc =>
                simp only [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply, Option.bind_some, Option.map_some, Option.some.injEq,
                  Sum.inl.injEq, reduceCtorEq, LC.Lab2.ord.injEq]
                by_cases hf : f' = fc <;> by_cases hv : v' = vc <;> by_cases hu : u' = uc <;>
                  simp [hf, hv, hu]
              | mark fc uc vc =>
                simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
              | bot =>
                simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
              | unused =>
                simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
            | inr lb =>
              cases lb with
              | ord fc uc vc =>
                simp only [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply, Option.bind_some, Option.map_some, Option.some.injEq,
                  Sum.inr.injEq, reduceCtorEq, LC.Lab2.ord.injEq]
                by_cases hf : f' = fc <;> by_cases hv : v' = vc <;> by_cases hu : u' = uc <;>
                  simp [hf, hv, hu]
              | mark fc uc vc =>
                simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
              | bot =>
                simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
              | unused =>
                simp [sideLab, TC.HasData.inField, LC.Lab2.uField, TC.Lens.option, TC.Lens.sum, Matrix.one_apply]
      · intro x _ hx; rw [hordPair_diag]; simp [hx.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hlift_env : ∀ (t : Fin P.L) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        liftRunRE P (envRegOpRE (R := LC.Ref k) t A) =
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t A := fun t A => by
      ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
      simp only [liftRunRE, envRegOpRE, envRegOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.of_apply]
      by_cases h1 : x₁ = x₂ <;> by_cases h2 : r₁ = r₂ <;>
        by_cases h3 : Function.update e₁ t none = Function.update e₂ t none <;>
        simp [h1, h2, h3]
    have hbg_eq_prefix : ∀ (s : Fin P.L) (hs : P.pattern s = false) (L : LC.PIdx k) (m : ℕ),
        s.1 + 1 ≤ m →
        derivBG P des HP.a L s =
          ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, m ≤ j.1 → r j = none),
            (LAppDerivUVAux.devPrefixRef P.L des m r₀)ᴴ *
              (if r₀ s = none then
                (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) •
                  (envRegOpRE (R := LC.Ref k) s (ordProj k) *
                    envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                    Ji ℛ des P.pattern HP.a s r₀ .ref *
                    ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r₀ (LC.pauli L))))
              else 0) *
              LAppDerivUVAux.devPrefixRef P.L des m r₀ := fun s hs L m hsm => by
      let G (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
        (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) •
          (envRegOpRE (R := LC.Ref k) s (if r s = none then ordProj k else 0) *
            envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
            Ji ℛ des P.pattern HP.a s r .ref *
            ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli L))))
      have hG_dep : ∀ r r', (∀ j : Fin P.L, j.1 < s.1 + 1 → r j = r' j) → G r = G r' := fun r r' hrr => by
        have hSi : ∀ b, Si des P.pattern b s.1 r = Si des P.pattern b s.1 r' := fun b =>
          Finset.sum_congr rfl fun j hj => by simp [est, hrr j (by have := (Finset.mem_filter.mp hj).2; omega)]
        have hCu : Cu des P.pattern HP.a s r = Cu des P.pattern HP.a s r' := by unfold Cu Ci; rw [hSi (uList (P.pattern s))]
        have hCv : Cv des P.pattern HP.a s r = Cv des P.pattern HP.a s r' := by unfold Cv Ci; rw [hSi SampleList.v]
        have hJi : Ji ℛ des P.pattern HP.a s r .ref = Ji ℛ des P.pattern HP.a s r' .ref := by simp [Ji, hCu]
        have hDs : Ds des P.pattern HP.a s r (LC.pauli L) = Ds des P.pattern HP.a s r' (LC.pauli L) := by simp [Ds, hCv]
        dsimp only [G]; rw [hrr s (Nat.lt_succ_self _), hJi, hDs]
      have hG_supp : ∀ r, SuppLERE s.1 (G r) := fun r =>
        suppLERE_smul _ (suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
          (henv_supp s.1 s le_rfl _) (henv_supp s.1 s le_rfl _))
          (by rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r (by simp)]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨s, Nat.lt_succ_self _, Or.inl rfl⟩) _))))
          (suppLERE_op1_le P rL hrL (Or.inr ⟨s, Nat.lt_succ_self _, Or.inr rfl⟩) _)))
      have hdef : derivBG P des HP.a L s =
          ∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ * G r * devOutRef (LC.Ref k) P.L des r := by
        unfold derivBG; rw [if_pos hs]
      rw [hdef, sum_devOutRef_conj_mul_eq_prefix P.L des (s.1 + 1) G hG_supp hG_dep,
        sum_devPrefixRef_extend P.L des hsm G
          (fun r₀ j rt hj1 _ => by
            have hjs : j ≠ s := fun h => by subst h; omega
            dsimp only [G]
            refine (((((hdisj_env j s hjs _ _).mul_right (hdisj_env j s hjs _ _)).mul_right ?_).mul_right ?_).smul_right _).smul_right _
            · rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)]
              refine (Commute.sum_right _ _ _ fun Q _ => (hcomm_env_ref j _ _).mul_right ?_).smul_right _
              rw [hop1_in_env]; exact hdisj_env j s hjs _ _
            · rw [hop1_out_env]; exact hdisj_env j s hjs _ _)
          hG_dep]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      by_cases hrs : r₀ s = none
      · rw [if_pos hrs]; dsimp only [G]; rw [if_pos hrs]
      · rw [if_neg hrs]; dsimp only [G]; rw [if_neg hrs]
        have : envRegOpRE (R := LC.Ref k) s (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
          ext a b; simp [envRegOpRE]
        simp [this]
    have hdecomp : derivDV_eq P S des HP.a HP.a p θ + derivDG_B_lt P S des HP.a p θ =
        ∑ t : Fin P.L, w t := by
      have hcomm_op_lift : ∀ (t : Fin P.L) (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
          (hM : SuppLERE t.1 M) (E : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
          LC.lift P M *ᵥ LC.runWith P VA VB (LC.insAt P t E) ψ =
            LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                  (liftRunRE P M *ᵥ (E *ᵥ LC.historyWith P slots ψ t.1)))) := fun t M hM E => by
        rw [runWith_insAt_eq_propagate P VA VB t E ψ,
          Matrix.mulVec_mulVec _ (LC.lift P M) (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))]
        change (liftRE P M * LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) *ᵥ _ = _
        rw [liftRE_postOp_eq P M, ← Matrix.mulVec_mulVec]
        have hcomm1 := (commute_liftRunRE_propagateFrom P VA VB (Nat.lt_succ_self t.1) hM (P.L - (t.1 + 1))).eq
        have hcomm2 := (liftRunRE_midOp_comm P M t).eq
        rw [Matrix.mulVec_mulVec _ (liftRunRE P M) (propagateFrom P slots _ _), hcomm1,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (liftRunRE P M) (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t),
          hcomm2, ← Matrix.mulVec_mulVec]
      -- Split `derivDV_eq` and `derivDG_B_lt` by `t : Fin P.L`.
      have hdv_split : derivDV_eq P S des HP.a HP.a p θ =
          ∑ t : Fin P.L, if P.pattern t = true then
            LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                  ∑ r₀ ∈ Rlt t,
                    (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                      (Complex.I • (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
                        liftRunRE P ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                          transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ *
                            ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) *
                        liftRunRE P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                        (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                          (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1))))))
          else 0 := by
        unfold derivDV_eq; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : P.pattern t = true
        · rw [if_pos ht]
          have hmv_each : ∀ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              LC.lift P (derivBV P des HP.a HP.a H t) *ᵥ
                LC.runWith P VA VB (LC.insAt P t (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) t)) ψ =
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                    (liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ
                      (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) t *ᵥ LC.historyWith P slots ψ t.1)))) :=
            fun H _ => hcomm_op_lift t _ (derivBV_eq_prefix P des HP.a HP.a H t) _
          rw [Finset.sum_congr rfl hmv_each]
          simp_rw [← Matrix.mulVec_sum]
          refine congrArg (fun x => LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ x))) ?_
          -- Reduce `derivBV` to `Rlt t` using `sum_devOutRef_conj_mul_eq_prefix` and `r t = none`.
          have hbv_eq : ∀ H : LC.PIdx k,
              derivBV P des HP.a HP.a H t =
                ∑ r₀ ∈ Rlt t, (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                  ((4 ^ k : ℂ)⁻¹ • (envRegOpRE (R := LC.Ref k) t (ordProj k) *
                    envRegOpRE (R := LC.Ref k) t (ordSignOp k) *
                    transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ *
                    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
                      (2 : ℂ) • (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                        envRegOpRE (R := LC.Ref k) s (ordProj k) *
                        Ji ℛ des P.pattern HP.a s r₀ .ref *
                        EstSample ℛ des P.pattern HP.a s t r₀))) *
                  LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ := fun H =>
            derivBV_eq_sum_Rlt P des HP.a HP.a t ht H
              henv_supp hdisj_env hmul_same hsame_comm hd_ordProj hd_ordSign
              hordProj_diag hordSign_diag hcomm_env_Ji hcomm_env_Est hcomm_env_trans
          simp_rw [hbv_eq, liftRunRE_sum_eq, Matrix.sum_mulVec]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₀ _ => ?_
          have hslot_v : ∀ H : LC.PIdx k,
              LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) t *ᵥ LC.historyWith P slots ψ t.1 =
              Complex.I • (liftRunRE P (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * envRegOpRE (R := LC.Ref k) t (ordSignOp k)) *ᵥ
                (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1))) := fun H => by
            rw [slotOp_derivDVB_v_eq P S p H θ ht, Matrix.smul_mulVec]
            congr 1
            rw [show liftRunRE P (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * envRegOpRE (R := LC.Ref k) t (ordSignOp k)) =
              (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
                TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd).op1 (.slotIn t) (LC.pauli H)ᵀ *
              slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t by
                rw [liftRunRE_mul_eq]; congr 1
                · ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
                  simp only [liftRunRE, ℛ, uvRefEnvRegs, TC.Regs.op1_apply, TC.Regs.cfg,
                    TC.cfgLens, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
                    TC.slotInLens, TC.Lens.option, TC.Lens.link, Matrix.kroneckerMap_apply,
                    Matrix.one_apply, Prod.mk.injEq]
                  by_cases h1 : x₁ = x₂ <;> by_cases h2 : r₁ = r₂ <;>
                    by_cases h3 : Function.update e₁ t none = Function.update e₂ t none <;>
                    simp [h1, h2] <;>
                    cases (e₁ t).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;>
                    cases (e₂ t).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;> simp
                · exact hlift_env t (ordSignOp k)]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl
          let v₀ := slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1)
          let w₀ := liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀
          have hw₀_t : ∀ ω, w₀ ω ≠ 0 → ω.2.2 t = none ∨ ∃ l, ω.2.2 t = some (sideLab true l) := fun ω hω =>
            hside_dev t.1 r₀ t true v₀ ω (fun ω' hω' => by simpa [ht] using hside_slot t _ ω' hω') hω
          have hw₀_s : ∀ s : Fin P.L, P.pattern s = false → s < t →
              ∀ ω, w₀ ω ≠ 0 → ω.2.2 s = none ∨ ∃ l, ω.2.2 s = some (sideLab false l) := fun s hs hst ω hω =>
            hside_dev t.1 r₀ s false v₀ ω (fun ω' hω' => by
              obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω')
              rw [slotOp_preserves_ne P VA VB t ω' ω₁ (left_ne_zero_of_mul h1) s (ne_of_lt hst)]
              obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
              have hz : ω₁.2.2 = ω₂.2.2 := by
                have hl := left_ne_zero_of_mul h2; simp only [Matrix.one_apply] at hl
                exact congrArg Prod.snd (by by_contra hc; exact (right_ne_zero_of_mul hl) (if_neg hc))
              rw [hz]; simpa [hs] using hside_hist t.1 s hst ω₂ (right_ne_zero_of_mul h2)) hω
          have hordProj_t_eq : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
              Commute (envRegOpRE (R := LC.Ref k) t (ordProj k)) X →
              Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1)) X →
              liftRunRE P (envRegOpRE t (ordProj k) * X) *ᵥ w₀ =
                liftRunRE P (envRegOpRE t (ordPairOp true 1) * X) *ᵥ w₀ := fun X h1 h2 => by
            rw [h1.eq, h2.eq, liftRunRE_mul_eq, liftRunRE_mul_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              hordProj_eq_pair t true w₀ hw₀_t]
          let F₀ := ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
            (2 : ℂ) • (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
              envRegOpRE (R := LC.Ref k) s (ordProj k) *
              Ji ℛ des P.pattern HP.a s r₀ .ref *
              EstSample ℛ des P.pattern HP.a s t r₀)
          have hF₀_eq : liftRunRE P F₀ *ᵥ w₀ = liftRunRE P (FtRef P rL hrL des HP.a t r₀) *ᵥ w₀ := by
            have hℛ_eq : ℛ = TC.Regs.refEnv rL hrL := rfl
            dsimp only [F₀, FtRef]
            simp only [hℛ_eq]
            rw [liftRunRE_sum_eq, liftRunRE_sum_eq, Matrix.sum_mulVec, Matrix.sum_mulVec]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsp := (Finset.mem_filter.mp hs).2
            have hsne : s ≠ t := ne_of_lt hsp.2.1
            rw [liftRunRE_smul_eq, liftRunRE_smul_eq, Matrix.smul_mulVec, Matrix.smul_mulVec, hsp.1]
            refine congrArg ((2 : ℂ) • ·) ?_
            have hcP : Commute (envRegOpRE (R := LC.Ref k) s (ordProj k))
                (Ji (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ .ref * EstSample (TC.Regs.refEnv rL hrL) des P.pattern HP.a s t r₀) :=
              (hcomm_env_Ji s s r₀ _ hd_ordProj).mul_right (hcomm_env_Est s s t hsne r₀ _ hd_ordProj)
            have hcB : Commute (envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1))
                (Ji (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ .ref * EstSample (TC.Regs.refEnv rL hrL) des P.pattern HP.a s t r₀) := by
              rw [hordPair_diag false]
              exact (hcomm_env_Ji s s r₀ _ (hd_ordPair false)).mul_right (hcomm_env_Est s s t hsne r₀ _ (hd_ordPair false))
            simp only [Matrix.mul_assoc]
            rw [hcP.eq,
              show envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                  ((Ji (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ .ref * EstSample (TC.Regs.refEnv rL hrL) des P.pattern HP.a s t r₀) *
                    envRegOpRE (R := LC.Ref k) s (ordProj k)) =
                (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                  (Ji (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ .ref * EstSample (TC.Regs.refEnv rL hrL) des P.pattern HP.a s t r₀)) *
                envRegOpRE (R := LC.Ref k) s (ordProj k) by simp only [Matrix.mul_assoc],
              liftRunRE_mul_eq, ← Matrix.mulVec_mulVec, hordProj_eq_pair s false w₀ (hw₀_s s hsp.1 hsp.2.1),
              Matrix.mulVec_mulVec, ← liftRunRE_mul_eq,
              show (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                  (Ji (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ .ref * EstSample (TC.Regs.refEnv rL hrL) des P.pattern HP.a s t r₀)) *
                envRegOpRE (R := LC.Ref k) s (ordPairOp false 1) =
                envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                  ((Ji (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ .ref * EstSample (TC.Regs.refEnv rL hrL) des P.pattern HP.a s t r₀) *
                    envRegOpRE (R := LC.Ref k) s (ordPairOp false 1)) by simp only [Matrix.mul_assoc],
              ← hcB.eq]
          have hterm_H : ∀ H : LC.PIdx k,
              liftRunRE P ((LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordProj k) * envRegOpRE t (ordSignOp k) *
                  transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ * F₀)) *
                LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ *
                (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ * envRegOpRE t (ordSignOp k))) *ᵥ v₀ =
              (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                (liftRunRE P ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordPairOp true 1) *
                  (transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ *
                    ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) *
                  FtRef P rL hrL des HP.a t r₀)) *ᵥ w₀) := fun H =>
            derivV_eq_term_H P des HP.a HP.a t r₀ H F₀ v₀
              (by rw [hop1_in_env]; exact hdev_comm_env_ge t.1 r₀ t le_rfl _)
              (hdev_comm_env_ge t.1 r₀ t le_rfl _)
              (Commute.sum_right _ _ _ fun s hs => by
                have hsne : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
                exact ((((hdisj_env t s hsne.symm _ _).mul_right (hdisj_env t s hsne.symm _ _)).mul_right
                  (hcomm_env_Ji t s r₀ _ hd_ordSign)).mul_right
                  (hcomm_env_Est t s t hsne r₀ _ hd_ordSign)).smul_right _)
              (Commute.sum_right _ _ _ fun s hs => by
                have hsne : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
                have hc1 : Commute (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) (envRegOpRE (R := LC.Ref k) s (ordSignOp k)) := by
                  rw [hop1_in_env]; exact hdisj_env t s hsne.symm _ _
                have hc2 : Commute (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) (envRegOpRE (R := LC.Ref k) s (ordProj k)) := by
                  rw [hop1_in_env]; exact hdisj_env t s hsne.symm _ _
                exact (((hc1.mul_right hc2).mul_right
                  (hcomm_op1_in_trans t s hsne r₀ _)).mul_right
                  (hcomm_op1_in_Est t s hsne r₀ _)).smul_right _)
              ((commute_envRegOpRE_diag_bf P des t _ hd_ordSign).1 (.slotIn t) _)
              (hcomm_env_trans t t r₀ H _ hd_ordSign)
              (by rw [hmul_same, hordProj_sq])
              (by rw [hmul_same, hordSign_sq])
              hF₀_eq hordProj_t_eq
              (by have hc := commute_envRegOpRE_diag_bf P des t _ hd_ordProj
                  exact ((hcomm_env_trans t t r₀ H _ hd_ordProj).mul_right (hc.1 (.slotIn t) _)).mul_right (hc.2.2.2.2 HP.a t r₀))
              (by rw [hordPair_diag true]
                  have hc := commute_envRegOpRE_diag_bf P des t _ (hd_ordPair true)
                  exact ((hcomm_env_trans t t r₀ H _ (hd_ordPair true)).mul_right (hc.1 (.slotIn t) _)).mul_right (hc.2.2.2.2 HP.a t r₀))
          simp_rw [hslot_v, Matrix.mulVec_smul, liftRunRE_mul_eq, ← Matrix.mulVec_mulVec,
            ← Finset.smul_sum]
          congr 1
          let M_H (H : LC.PIdx k) :=
            (4 ^ k : ℂ)⁻¹ • (envRegOpRE (R := LC.Ref k) t (ordProj k) *
              envRegOpRE (R := LC.Ref k) t (ordSignOp k) *
              transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ * F₀)
          have hsum_eq_H : (∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                (liftRunRE P (M_H H) *ᵥ
                  (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                    (liftRunRE P (ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) *ᵥ
                      (liftRunRE P (envRegOpRE t (ordSignOp k)) *ᵥ v₀))))) =
            ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                (liftRunRE P ((4 ^ k : ℂ)⁻¹ • (envRegOpRE t (ordPairOp true 1) *
                  (transURef P rL hrL des HP.a t r₀ (LC.pauli H)ᵀ *
                    ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ) *
                  FtRef P rL hrL des HP.a t r₀)) *ᵥ w₀) :=
            Finset.sum_congr rfl fun H _ => by
              have h := hterm_H H
              simp only [liftRunRE_mul_eq, liftRunRE_conjTranspose_eq, ← Matrix.mulVec_mulVec] at h ⊢
              exact h
          dsimp only [M_H, F₀, v₀] at hsum_eq_H
          simp_rw [← Finset.smul_sum] at hsum_eq_H
          simp_rw [← liftRunRE_conjTranspose_eq]
          refine hsum_eq_H.trans ?_
          rw [← Matrix.mulVec_sum]
          congr 1; rw [← Matrix.sum_mulVec]
          conv_rhs => rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          congr 1; dsimp only
          rw [← liftRunRE_sum_eq, ← hlift_env t (ordPairOp true 1),
            ← liftRunRE_mul_eq, ← liftRunRE_mul_eq]
          congr 1
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum]
        · rw [if_neg ht]; exact Finset.sum_eq_zero fun H _ => by
            have h0 : derivBV P des HP.a HP.a H t = 0 := by unfold derivBV; rw [if_neg ht]
            rw [h0, show LC.lift P (0 : CMatrix _) = 0 by ext a b; simp [LC.lift, Matrix.kroneckerMap_apply], Matrix.zero_mulVec]
      have hdg_split : derivDG_B_lt P S des HP.a p θ =
          ∑ t : Fin P.L, if P.pattern t = true then
            LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                  ∑ r₀ ∈ Rlt t,
                    (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                      (Complex.I • (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
                        liftRunRE P (-((1 - (4 ^ k : ℂ)⁻¹) • ℛ.op1 (.slotIn t) 1)) *
                        liftRunRE P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                        (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                          (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1))))))
          else 0 := by
        unfold derivDG_B_lt
        rw [show (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
              ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
                ∑ L, LC.lift P (derivBG P des HP.a L s) *ᵥ
                  LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P t (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) t))
                    (LC.basisInput S false)) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
              ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
                ∑ L, LC.lift P (derivBG P des HP.a L s) *ᵥ
                  LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P t (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) t))
                    (LC.basisInput S false) by
          simp only [Finset.sum_filter]
          rw [show (∑ a : Fin P.L, if P.pattern a = false then
                ∑ a_1 : Fin P.L, if P.pattern a_1 = true ∧ (a : ℕ) < a_1 then
                  ∑ L, LC.lift P (derivBG P des HP.a L a) *ᵥ
                    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                      (LC.insAt P a_1 (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) a_1))
                      (LC.basisInput S false)
                else 0 else 0) =
              ∑ a : Fin P.L, ∑ a_1 : Fin P.L,
                if P.pattern a = false ∧ P.pattern a_1 = true ∧ (a : ℕ) < a_1 then
                  ∑ L, LC.lift P (derivBG P des HP.a L a) *ᵥ
                    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                      (LC.insAt P a_1 (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) a_1))
                      (LC.basisInput S false)
                else 0 from
            Finset.sum_congr rfl fun a _ => by
              by_cases ha : P.pattern a = false <;> simp [ha]]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : P.pattern t = true
          · rw [if_pos ht]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : P.pattern a = false
            · by_cases hlt : (a : ℕ) < t
              · rw [if_pos ⟨ha, ht, hlt⟩, if_pos ⟨ha, hlt⟩]
              · rw [if_neg (fun h => hlt h.2.2), if_neg (fun h => hlt h.2)]
            · rw [if_neg (fun h => ha h.1), if_neg (fun h => ha h.1)]
          · rw [if_neg ht]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [if_neg (fun h => ht h.2.1)]]
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : P.pattern t = true
        · rw [if_pos ht, if_pos ht]
          have hslot_g : ∀ L : LC.PIdx k,
              LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) t =
              LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t := fun L => by
            ext ω' ω; simp only [LC.slotOp_apply]
            split_ifs
            · cases ω'.2.2 t with
              | none => rfl
              | some lab => cases lab <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, ht]
            · rfl
          have hbg_supp : ∀ (s : Fin P.L) (hs : P.pattern s = false) (L : LC.PIdx k),
              SuppLERE s.1 (derivBG P des HP.a L s) := fun s hs L => by
            rw [hbg_eq_prefix s hs L (s.1 + 1) le_rfl]
            refine suppLERE_sum _ fun r₀ _ => ?_
            have hdev_supp : ∀ (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                SuppLERE s.1 M → SuppLERE s.1 ((LAppDerivUVAux.devPrefixRef P.L des (s.1 + 1) r₀)ᴴ * M * LAppDerivUVAux.devPrefixRef P.L des (s.1 + 1) r₀) := by
              intro M hM
              have hd : SuppLERE s.1 (LAppDerivUVAux.devPrefixRef P.L des (s.1 + 1) r₀) := fun r₁ r₂ e₁ e₂ => by
                simp only [LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
                by_cases hgt : ∀ q : Fin P.L, s.1 + 1 ≤ q.1 → e₁ q = e₂ q
                · rw [if_pos hgt]; congr 1; congr 1; funext q
                  by_cases hq : q.1 < s.1 + 1
                  · simp only [hq, if_true]
                  · simp only [hq, if_false, hgt q (not_lt.mp hq), if_true]
                · rw [if_neg hgt]; push_neg at hgt; obtain ⟨q, hqm, hne⟩ := hgt
                  have h0 : ∏ w : Fin P.L, (if w.1 < s.1 + 1 then regKraus des (r₀ w) (e₁ w) (e₂ w)
                      else if e₁ w = e₂ w then 1 else 0) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg (by omega), if_neg hne])
                  rw [h0, mul_zero]
              have hdh : SuppLERE s.1 (LAppDerivUVAux.devPrefixRef P.L des (s.1 + 1) r₀)ᴴ := fun r₁ r₂ e₁ e₂ => by
                simp only [Matrix.conjTranspose_apply]; rw [hd r₂ r₁ e₂ e₁]
                by_cases hgt : ∀ q : Fin P.L, s.1 + 1 ≤ q.1 → e₁ q = e₂ q
                · rw [if_pos (fun q hq => (hgt q hq).symm), if_pos hgt]
                · rw [if_neg (fun h => hgt fun q hq => (h q hq).symm), if_neg hgt, star_zero]
              exact suppLERE_mul (suppLERE_mul hdh hM) hd
            refine hdev_supp _ ?_
            split_ifs
            · exact suppLERE_smul _ (suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
                (henv_supp s.1 s le_rfl _) (henv_supp s.1 s le_rfl _))
                (by rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)]
                    exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                      suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
                        (suppLERE_op1_le P rL hrL (Or.inr ⟨s, Nat.lt_succ_self _, Or.inl rfl⟩) _))))
                (suppLERE_op1_le P rL hrL (Or.inr ⟨s, Nat.lt_succ_self _, Or.inr rfl⟩) _)))
            · intro _ _ _ _; simp
          have hmv_each : ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
              ∀ L : LC.PIdx k,
              LC.lift P (derivBG P des HP.a L s) *ᵥ
                LC.runWith P VA VB (LC.insAt P t (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) t)) ψ =
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                    (liftRunRE P (derivBG P des HP.a L s) *ᵥ
                      (LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t *ᵥ LC.historyWith P slots ψ t.1)))) := fun s hs L => by
            have hsA := (Finset.mem_filter.mp hs).2.1
            have hst := (Finset.mem_filter.mp hs).2.2
            rw [hslot_g L]
            exact hcomm_op_lift t _ (suppLERE_mono (by omega) (hbg_supp s hsA L)) _
          rw [Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun L _ => hmv_each s hs L]
          simp_rw [← Matrix.mulVec_sum]
          refine congrArg (fun x => LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ x))) ?_
          let v₀ := slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1)
          have hslot_g_vec : ∀ L : LC.PIdx k,
              LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t *ᵥ LC.historyWith P slots ψ t.1 =
              Complex.I • (liftRunRE P (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1) *
                ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ) *ᵥ v₀) := fun L => by
            have hkill : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *ᵥ
                  (LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t *ᵥ LC.historyWith P slots ψ t.1) =
                LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t *ᵥ LC.historyWith P slots ψ t.1 := by
              funext ω
              rw [← hlift_env t (ordPairOp true 1), hordPair_diag true]
              have hdg : liftRunRE P (envRegOpRE (R := LC.Ref k) t (Matrix.diagonal fun c =>
                  match ordPart c with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0)) =
                Matrix.diagonal (fun p : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                  match ordPart (p.2.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := by
                ext a b'; simp only [liftRunRE, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
                  Matrix.of_apply, Matrix.diagonal_apply]
                by_cases h : a = b'
                · subst h; simp
                · rw [if_neg h]
                  by_cases h1 : a.1 = b'.1
                  · by_cases h2 : a.2.1 = b'.2.1
                    · by_cases h3 : Function.update a.2.2 t none = Function.update b'.2.2 t none
                      · by_cases h4 : a.2.2 t = b'.2.2 t
                        · exact absurd (Prod.ext h1 (Prod.ext h2 (funext fun q => by
                            by_cases hq : q = t
                            · subst hq; exact h4
                            · have := congrFun h3 q; rw [Function.update_of_ne hq, Function.update_of_ne hq] at this; exact this))) h
                        · simp [h1, h2, h3, h4]
                      · simp [h1, h2, h3]
                    · simp [h1, h2]
                  · simp [h1]
              rw [hdg, Matrix.mulVec_diagonal]
              by_cases h0 : (LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t *ᵥ LC.historyWith P slots ψ t.1) ω = 0
              · simp [h0]
              · obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using h0)
                have hl := left_ne_zero_of_mul h1
                simp only [LC.slotOp_apply] at hl
                split_ifs at hl with hc
                · cases hlab : ω.2.2 t with
                  | none => simp [hlab] at hl
                  | some lab => cases lab with
                    | inl _ => simp [hlab, TC.Protocol.slotKraus, TC.Protocol.boxKraus, ht] at hl
                    | inr b => cases b with
                      | ord f u v => simp [ordPart]
                      | mark f u v =>
                        simp only [hlab, TC.Protocol.slotKraus, TC.Protocol.boxKraus, ht, derivDVB_g, Option.elim_some,
                          Sum.elim_inr, TC.krausOf_apply, Matrix.mul_apply] at hl
                        exfalso; refine hl (Finset.sum_eq_zero fun c _ => by
                          have hb := congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) (.mark f u v)) ω.1.1) c
                          simp [TC.krausOf_apply, LC.branchB2] at hb; simp [hb])
                      | bot =>
                        simp only [hlab, TC.Protocol.slotKraus, TC.Protocol.boxKraus, ht, derivDVB_g, Option.elim_some,
                          Sum.elim_inr, TC.krausOf_apply] at hl
                        have h0' : (S.pathProj .bot * LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ) ω.1.1 ω'.1.1 = 0 := by
                          rw [TC.Sectors.pathProj, LC.rotGen, Finset.mul_sum]; simp [TC.Sectors.coreOp_mul_coreOp,
                            Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.bot ≠ .one)]
                        exfalso; refine hl ?_
                        rw [Matrix.mul_apply] at h0' ⊢
                        convert h0' using 1
                        exact Finset.sum_congr rfl fun c _ => by
                          have hb := congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) .bot) ω.1.1) c
                          simp [TC.krausOf_apply, LC.branchB2] at hb; rw [hb]
                      | unused =>
                        simp only [hlab, TC.Protocol.slotKraus, TC.Protocol.boxKraus, ht, derivDVB_g, Option.elim_some,
                          Sum.elim_inr, TC.krausOf_apply] at hl
                        have h0' : (S.unusedProj * LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ) ω.1.1 ω'.1.1 = 0 := by
                          rw [LC.rotGen, Finset.mul_sum]; simp [TC.Sectors.unusedProj, TC.Sectors.coreOp]
                        exfalso; refine hl ?_
                        rw [Matrix.mul_apply] at h0' ⊢
                        convert h0' using 1
                        exact Finset.sum_congr rfl fun c _ => by
                          have hb := congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) .unused) ω.1.1) c
                          simp [TC.krausOf_apply, LC.branchB2] at hb; rw [hb]
                · exact absurd rfl hl
            rw [← hkill, slotOp_derivDVB_g_eq_local P S p L θ ht, Matrix.smul_mulVec, Matrix.mulVec_smul]
            congr 1
            rw [← hlift_env t (ordPairOp true 1), liftRunRE_mul_eq, ← Matrix.mulVec_mulVec]
            rw [show liftRunRE P (ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ) =
              (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
                TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd).op1 (.slotOut t) (LC.pauli L)ᵀ by
                ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
                simp only [liftRunRE, ℛ, uvRefEnvRegs, TC.Regs.op1_apply, TC.Regs.cfg,
                  TC.cfgLens_of_ne_out _ _ (by simp : (TC.Addr.slotOut t) ≠ .out),
                  TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
                  TC.slotOutLens, TC.Lens.link, Matrix.kroneckerMap_apply,
                  Matrix.one_apply, Prod.mk.injEq]
                cases hg1 : (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (e₁ t) <;>
                cases hg2 : (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (e₂ t) <;>
                  simp only [Option.elim_none, mul_zero]
                by_cases hx : x₁ = x₂ <;> by_cases hr : r₁ = r₂ <;> simp [hx, hr]]
            dsimp only [v₀]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rfl
          have hrw_each : ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
              ∑ L : LC.PIdx k,
                liftRunRE P (derivBG P des HP.a L s) *ᵥ
                  (LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t *ᵥ LC.historyWith P slots ψ t.1) =
              ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                (if r₀ s = none then
                  Complex.I • (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
                    liftRunRE P (-((1 - (4 ^ k : ℂ)⁻¹) • ℛ.op1 (.slotIn t) 1)) *
                    liftRunRE P ((2 : ℂ) • (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                      envRegOpRE (R := LC.Ref k) s (ordPairOp (P.pattern s) 1) *
                      Ji ℛ des P.pattern HP.a s r₀ .ref *
                      EstSample ℛ des P.pattern HP.a s t r₀))) *ᵥ
                    (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀)
                else 0) := fun s hs => by
            have hsp := (Finset.mem_filter.mp hs).2
            have hsne : s ≠ t := fun h => by subst h; exact lt_irrefl _ hsp.2
            have liftRunRE_neg_eq : ∀ X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
                liftRunRE P (-X) = -liftRunRE P X := fun X => by
              ext a b; simp [liftRunRE]
            simp_rw [hbg_eq_prefix s hsp.1 _ t.1 (by omega), hslot_g_vec,
              liftRunRE_sum_eq, Matrix.sum_mulVec]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₀ _ => ?_
            let w₀ := liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ v₀
            by_cases hrs : r₀ s = none
            · simp_rw [if_pos hrs]
              have hpull_L : ∀ L : LC.PIdx k,
                  liftRunRE P ((LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                    ((-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) •
                      (envRegOpRE (R := LC.Ref k) s (ordProj k) *
                        envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                        Ji ℛ des P.pattern HP.a s r₀ .ref *
                        ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r₀ (LC.pauli L))))) *
                    LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                    (Complex.I • (liftRunRE P (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1) *
                      ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ) *ᵥ v₀)) =
                  (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                    ((Complex.I * (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) * 2) •
                      (liftRunRE P (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1) *
                        envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                        envRegOpRE (R := LC.Ref k) s (ordProj k) *
                        Ji ℛ des P.pattern HP.a s r₀ .ref *
                        (ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r₀ (LC.pauli L)) *
                          ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ)) *ᵥ w₀)) := fun L => by
                have hdev_out : Commute (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) (ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ) := by
                  rw [hop1_out_env]; exact hdev_comm_env_ge t.1 r₀ t le_rfl _
                have hdev_B : Commute (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1)) :=
                  hdev_comm_env_ge t.1 r₀ t le_rfl _
                have hBt_s : Commute (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1))
                    (envRegOpRE s (ordProj k) * envRegOpRE s (ordSignOp k) *
                      Ji ℛ des P.pattern HP.a s r₀ .ref *
                      ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r₀ (LC.pauli L))) := by
                  rw [hordPair_diag true]
                  exact (((hdisj_env t s hsne.symm _ _).mul_right (hdisj_env t s hsne.symm _ _)).mul_right
                    (hcomm_env_Ji t s r₀ _ (hd_ordPair true))).mul_right
                    ((commute_envRegOpRE_diag_bf P des t _ (hd_ordPair true)).1 (.slotOut s) _)
                have hPs_Zs : envRegOpRE (R := LC.Ref k) s (ordProj k) * envRegOpRE s (ordSignOp k) =
                    envRegOpRE s (ordSignOp k) * envRegOpRE s (ordProj k) :=
                  (hsame_comm s (ordProj k) (ordSignOp k) (by
                    rw [hordProj_diag, hordSign_diag]; show _ * _ = _ * _
                    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext x; ring)).eq
                exact mat_pull_L P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)
                  (envRegOpRE (R := LC.Ref k) s (ordProj k))
                  (envRegOpRE (R := LC.Ref k) s (ordSignOp k))
                  (Ji ℛ des P.pattern HP.a s r₀ .ref)
                  (ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r₀ (LC.pauli L)))
                  (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1))
                  (ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ)
                  ((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹) v₀
                  hdev_out hdev_B hBt_s hPs_Zs
              simp_rw [hpull_L, ← Matrix.mulVec_sum, ← Finset.smul_sum, ← Matrix.sum_mulVec,
                ← liftRunRE_sum_eq, ← Matrix.mul_sum]
              have hEst_sum : ∑ L : LC.PIdx k,
                    ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r₀ (LC.pauli L)) *
                      ℛ.op1 (.slotOut t) (LC.pauli L)ᵀ =
                  (4 ^ k : ℂ) • EstSample ℛ des P.pattern HP.a s t r₀ := by
                rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hsne r₀, smul_smul,
                  mul_inv_cancel₀ (by positivity : (4 ^ k : ℂ) ≠ 0), one_smul]
              rw [hEst_sum]; simp only [Matrix.mul_smul, liftRunRE_smul_eq, Matrix.smul_mulVec, smul_smul]
              congr 1
              have hsc : Complex.I * (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) * 2 * (4 ^ k : ℂ) =
                  Complex.I * (-(1 - (4 ^ k : ℂ)⁻¹)) * 2 := by
                have h4 : (4 ^ k : ℂ) ≠ 0 := by positivity
                field_simp [h4]
              rw [hsc, hordPair_mul_op1_in_one t true |>.symm]
              have hw₀_s : ∀ ω, w₀ ω ≠ 0 → ω.2.2 s = none ∨ ∃ l, ω.2.2 s = some (sideLab false l) := fun ω hω =>
                hside_dev t.1 r₀ s false v₀ ω (fun ω' hω' => by
                  obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω')
                  rw [slotOp_preserves_ne P VA VB t ω' ω₁ (left_ne_zero_of_mul h1) s hsne]
                  obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
                  have hz : ω₁.2.2 = ω₂.2.2 := by
                    have hl := left_ne_zero_of_mul h2; simp only [Matrix.one_apply] at hl
                    exact congrArg Prod.snd (by by_contra hc; exact (right_ne_zero_of_mul hl) (if_neg hc))
                  rw [hz]; simpa [hsp.1] using hside_hist t.1 s hsp.2 ω₂ (right_ne_zero_of_mul h2)) hω
              have hrep_s : liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordProj k) *
                    (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀)) *ᵥ w₀ =
                  liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordPairOp (P.pattern s) 1) *
                    (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀)) *ᵥ w₀ := by
                rw [hsp.1]
                have hcP : Commute (envRegOpRE (R := LC.Ref k) s (ordProj k))
                    (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀) :=
                  (hcomm_env_Ji s s r₀ _ hd_ordProj).mul_right (hcomm_env_Est s s t hsne r₀ _ hd_ordProj)
                have hcB : Commute (envRegOpRE (R := LC.Ref k) s (ordPairOp false 1))
                    (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀) := by
                  rw [hordPair_diag false]
                  exact (hcomm_env_Ji s s r₀ _ (hd_ordPair false)).mul_right (hcomm_env_Est s s t hsne r₀ _ (hd_ordPair false))
                rw [hcP.eq, hcB.eq]
                calc liftRunRE P ((Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀) *
                        envRegOpRE (R := LC.Ref k) s (ordProj k)) *ᵥ w₀
                    = liftRunRE P (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀) *ᵥ
                        (liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordProj k)) *ᵥ w₀) := by
                        rw [liftRunRE_mul_eq, ← Matrix.mulVec_mulVec]
                  _ = liftRunRE P (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀) *ᵥ
                        (liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordPairOp false 1)) *ᵥ w₀) := by
                        rw [hordProj_eq_pair s false w₀ hw₀_s]
                  _ = liftRunRE P ((Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀) *
                        envRegOpRE (R := LC.Ref k) s (ordPairOp false 1)) *ᵥ w₀ := by
                        rw [Matrix.mulVec_mulVec, ← liftRunRE_mul_eq]
              simp only [Matrix.mul_assoc]
              have hstep_s : liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordProj k) *
                    (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀)) *ᵥ w₀ =
                  liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordPairOp (P.pattern s) 1) *
                    (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀)) *ᵥ w₀ := hrep_s
              rw [← Matrix.mul_assoc (envRegOpRE s (ordProj k)) (Ji ℛ des P.pattern HP.a s r₀ .ref),
                liftRunRE_mul_eq P (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1))]
              rw [← Matrix.mulVec_mulVec]
              have h1_eq : (Complex.I * -(1 - (4 ^ k : ℂ)⁻¹) * 2) •
                    (liftRunRE P (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1)) *ᵥ
                      liftRunRE P (ℛ.op1 (.slotIn t) 1 *
                        (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
                          (envRegOpRE (R := LC.Ref k) s (ordProj k) *
                            (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀)))) *ᵥ w₀) =
                  (Complex.I * -(1 - (4 ^ k : ℂ)⁻¹) * 2) •
                    (liftRunRE P (envRegOpRE (R := LC.Ref k) t (ordPairOp true 1)) *ᵥ
                      liftRunRE P (ℛ.op1 (.slotIn t) 1 * envRegOpRE (R := LC.Ref k) s (ordSignOp k)) *ᵥ
                        (liftRunRE P (envRegOpRE (R := LC.Ref k) s (ordProj k) *
                          (Ji ℛ des P.pattern HP.a s r₀ .ref * EstSample ℛ des P.pattern HP.a s t r₀)) *ᵥ w₀)) := by
                rw [← Matrix.mul_assoc (ℛ.op1 (.slotIn t) 1), liftRunRE_mul_eq, ← Matrix.mulVec_mulVec]
              simp only [Matrix.mul_assoc] at h1_eq ⊢
              rw [h1_eq, hstep_s, ← hlift_env t (ordPairOp true 1), hsp.1]
              simp only [liftRunRE_mul_eq, ← Matrix.mulVec_mulVec]
              rw [show -((1 - (4 ^ k : ℂ)⁻¹) • ℛ.op1 (.slotIn t) 1) = (-(1 - (4 ^ k : ℂ)⁻¹)) • ℛ.op1 (.slotIn t) 1 by rw [neg_smul],
                liftRunRE_smul_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
              dsimp only [w₀]
              rw [show Complex.I * -(1 - (4 ^ k : ℂ)⁻¹) * 2 = Complex.I * 2 * -(1 - (4 ^ k : ℂ)⁻¹) by ring]
            · simp only [if_neg hrs, Matrix.mul_zero, Matrix.zero_mul,
                show liftRunRE P (0 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 by
                  ext a b; simp [liftRunRE],
                Matrix.zero_mulVec, Matrix.mulVec_zero, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hrw_each, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₀ _ => ?_
          rw [← Matrix.mulVec_sum]
          have hpullI : ∀ (sfin : Finset (Fin P.L)) (p : Fin P.L → Prop) [DecidablePred p]
              (f : Fin P.L → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
              (∑ i ∈ sfin, if p i then Complex.I • f i else 0) =
                Complex.I • ∑ i ∈ sfin, if p i then f i else 0 := fun sfin p _ f => by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [hpullI]
          congr 1; dsimp only [FtRef]
          rw [show Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none) =
              (Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t)).filter (fun s => r₀ s = none) by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩]
          conv_lhs =>
            rw [Finset.sum_filter (s := Finset.univ)]
          conv_rhs =>
            rw [Finset.sum_filter (s := Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t)),
              liftRunRE_sum_eq, Matrix.mul_sum, Matrix.sum_mulVec,
              Finset.sum_filter (s := Finset.univ)]
          simp only [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hpf : P.pattern s = false ∧ (s : ℕ) < t
          · rw [if_pos hpf, if_pos hpf]
            by_cases hrs : r₀ s = none
            · rw [if_pos hrs, if_pos hrs]; rfl
            · rw [if_neg hrs, if_neg hrs]
              simp only [show liftRunRE P (0 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 by
                ext a b; simp [liftRunRE], Matrix.mul_zero, Matrix.zero_mulVec, smul_zero]
          · rw [if_neg hpf, if_neg hpf]
        · rw [if_neg ht, if_neg ht]
      rw [hdv_split, hdg_split, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [w]
      by_cases ht : P.pattern t = true
      · rw [if_pos ht, if_pos ht, if_pos ht, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
          ← Matrix.mulVec_add, ← Finset.sum_add_distrib]
        apply congrArg (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ ·)
        apply congrArg (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ ·)
        apply congrArg (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ ·)
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        have haddL : ∀ A B : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
            liftRunRE P A + liftRunRE P B = liftRunRE P (A + B) := fun A B => by
          ext a b; simp only [liftRunRE, Matrix.add_apply, Matrix.kroneckerMap_apply, mul_add]
        rw [← Matrix.mulVec_add, ← smul_add, ← Matrix.add_mulVec, ← Matrix.add_mul,
          ← Matrix.mul_add, haddL]
        congr 2
      · simp [ht]
    have horth : ∀ t₁ t₂ : Fin P.L, t₁.1 < t₂.1 → star (w t₁) ⬝ᵥ w t₂ = 0 := fun t₁ t₂ hlt => by
      by_cases h1 : P.pattern t₁ = true <;> by_cases h2 : P.pattern t₂ = true
      · dsimp only [w]; rw [if_pos h1, if_pos h2]
        rw [Matrix.star_mulVec (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
          ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
          show (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ *
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) = 1 from
            postOp_adj_mul P,
          Matrix.one_mulVec]
        let inner (t : Fin P.L) (r₀ : SampleSeq P.L des) :=
          Complex.I • (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
            liftRunRE P (transCalibDiffRef P des HP.a t r₀) *
            liftRunRE P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
            (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
              (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1)))
        let z (t : Fin P.L) := ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner t r₀
        have hz_b : ∀ t : Fin P.L, ∀ ω, z t ω ≠ 0 → ∀ j : Fin P.L, t.1 + 1 ≤ j.1 → ω.2.2 j = none := fun t ω hω j hj => by
          obtain ⟨r₀, _, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [z, Finset.sum_apply] using hω)
          obtain ⟨ω₁, _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hrne)
          have hdev_eq : ω.2.2 j = ω₁.2.2 j := by
            have hl := left_ne_zero_of_mul h1'
            simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.of_apply] at hl
            have hp' : ∏ q : Fin P.L, (if q.1 < t.1 then regKraus des (r₀ q) (ω₁.2.2 q) (ω.2.2 q)
                else if ω₁.2.2 q = ω.2.2 q then 1 else 0) ≠ 0 := fun hp0 => hl (by
              by_cases hr' : ω₁.1 = ω.1 <;> by_cases hs' : ω₁.2.1 = ω.2.1
              · simp only [hr', hs', if_true, one_mul, map_eq_zero]
                exact hp0
              · simp [hs']
              · simp [hr']
              · simp [hr'])
            have hqj := Finset.prod_ne_zero_iff.mp hp' j (Finset.mem_univ j)
            rw [if_neg (by omega : ¬ j.1 < t.1)] at hqj
            by_contra hne; exact hqj (if_neg (Ne.symm hne))
          rw [hdev_eq]
          have h1r := right_ne_zero_of_mul h1'
          dsimp only [inner] at h1r; simp only [Pi.smul_apply, smul_eq_mul] at h1r
          obtain ⟨ω₂, _, h2'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
            simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1r)
          have hsupp_l : ∀ (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
              SuppLERE t.1 M → ∀ a b, liftRunRE P M a b ≠ 0 → a.2.2 j = b.2.2 j := fun M hM a b hab => by
            simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply] at hab
            have hm := right_ne_zero_of_mul hab; rw [hM a.2.1 b.2.1 a.2.2 b.2.2] at hm
            by_cases hc : ∀ q : Fin P.L, t.1 + 1 ≤ q.1 → a.2.2 q = b.2.2 q
            · exact hc j hj
            · rw [if_neg hc] at hm; exact absurd rfl hm
          have ho_eq : ∀ a b, envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1) a b ≠ 0 →
              a.2.2 j = b.2.2 j := fun a b hab => by
            simp only [envRegOp, Matrix.of_apply] at hab
            have hjt : j ≠ t := fun h => by subst h; omega
            have hc : Function.update a.2.2 t none = Function.update b.2.2 t none := by
              by_contra h; rw [if_neg (by tauto)] at hab; exact hab rfl
            have := congrFun hc j; simpa [hjt] using this
          have h2l := left_ne_zero_of_mul h2'
          obtain ⟨ω₃, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using h2l)
          obtain ⟨ω₄, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h3)
          rw [ho_eq ω₁ ω₄ (left_ne_zero_of_mul h4),
            hsupp_l _ (suppLERE_sub (suppLERE_smul _ (suppLERE_sum _ fun H _ =>
                suppLERE_mul (suppLE_transURef P rL hrL des HP.a t r₀ _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) _)))
                (suppLERE_smul _ (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) _)))
              ω₄ ω₃ (right_ne_zero_of_mul h4)]
          have hFt_supp : SuppLERE t.1 (FtRef P rL hrL des HP.a t r₀) := by
            unfold FtRef; refine suppLERE_sum _ fun s hs => ?_
            have hst := (Finset.mem_filter.mp hs).2.2.1
            have hs_ne : s ≠ t := fun h => by subst h; exact lt_irrefl _ hst
            exact suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
              (henv_supp t.1 s (by omega) _) (henv_supp t.1 s (by omega) _))
              (by rw [Ji_eq_pauli_sum (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ (by simp)]
                  exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                    suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
                      (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inl rfl⟩) _))))
              (by rw [EstSample_eq_pauli_sum (TC.Regs.refEnv rL hrL) des P.pattern HP.a hs_ne r₀]
                  exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                    suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inr rfl⟩) _)
                      (suppLERE_op1_le P rL hrL (Or.inr ⟨t, by omega, Or.inr rfl⟩) _))))
          rw [hsupp_l _ hFt_supp ω₃ ω₂ (right_ne_zero_of_mul h3)]
          obtain ⟨ω₅, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h2')
          have hd5 : ω₂.2.2 j = ω₅.2.2 j := by
            have hl := left_ne_zero_of_mul h5
            simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at hl
            have hp' : ∏ q : Fin P.L, (if q.1 < t.1 then regKraus des (r₀ q) (ω₂.2.2 q) (ω₅.2.2 q)
                else if ω₂.2.2 q = ω₅.2.2 q then 1 else 0) ≠ 0 := fun hp0 => hl (by
              by_cases hr' : ω₂.1 = ω₅.1 <;> by_cases hs' : ω₂.2.1 = ω₅.2.1
              · simp only [hr', hs', if_true, one_mul]
                exact hp0
              · simp [hs']
              · simp [hr']
              · simp [hr'])
            have hqj := Finset.prod_ne_zero_iff.mp hp' j (Finset.mem_univ j)
            rw [if_neg (by omega : ¬ j.1 < t.1)] at hqj
            by_contra hne; exact hqj (if_neg hne)
          rw [hd5]
          obtain ⟨ω₆, _, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h5)
          have hjt : j ≠ t := fun h => by subst h; omega
          rw [slotOp_preserves_ne P VA VB t ω₅ ω₆ (left_ne_zero_of_mul h6) j hjt]
          obtain ⟨ω₇, _, h7⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h6)
          have hz7 : ω₆.2.2 = ω₇.2.2 := by
            have hl := left_ne_zero_of_mul h7
            simp only [Matrix.one_apply] at hl
            have : ω₆.2 = ω₇.2 := by by_contra hc; exact (right_ne_zero_of_mul hl) (if_neg hc)
            exact congrArg Prod.snd this
          rw [hz7]
          exact historyWith_blank_ge P slots (slotOp_preserves_ne P VA VB) ψ t.1 ω₇ (right_ne_zero_of_mul h7) j (by omega)
        have hmid_blank : ∀ (i : Fin P.L) (u : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
            (∀ ω, u ω ≠ 0 → ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none) →
            ∀ ω, (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω ≠ 0 →
              ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none := fun i u hu ω hω j hj => by
          obtain ⟨ω₁, _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
          have hmid : ω.2.2 = ω₁.2.2 := by
            have hm' := left_ne_zero_of_mul h1'
            simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
            have : ω.2 = ω₁.2 := by by_contra hc; rw [if_neg hc, mul_zero] at hm'; exact hm' rfl
            exact congrArg Prod.snd this
          rw [hmid]; exact hu ω₁ (right_ne_zero_of_mul h1') j hj
        let ξ₁ := propagateFrom P slots (t₁.1 + 1) (t₂.1 - (t₁.1 + 1)) *ᵥ
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₁ *ᵥ z t₁)
        have hξ₁_blank : ∀ ω, ξ₁ ω ≠ 0 → ω.2.2 t₂ = none := fun ω hω =>
          blank_propagateFrom P slots (slotOp_preserves_ne P VA VB) (t₁.1 + 1) (t₂.1 - (t₁.1 + 1)) _
            (hmid_blank t₁ (z t₁) (hz_b t₁)) ω hω t₂ (by omega)
        have hsplit1 : propagateFrom P slots (t₁.1 + 1) (P.L - (t₁.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₁ *ᵥ z t₁) =
            propagateFrom P slots (t₂.1 + 1) (P.L - (t₂.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ (slots t₂ *ᵥ ξ₁)) := by
          have hsp : ∀ a b c : ℕ,
              propagateFrom P slots a (b + c) = propagateFrom P slots (a + b) c * propagateFrom P slots a b := by
            intro a b c; induction c with
            | zero => simp [propagateFrom]
            | succ c ih =>
              by_cases h : (a + b) + c < P.L
              · have h' : a + (b + c) < P.L := by omega
                simp only [Nat.add_eq, propagateFrom, dif_pos h, dif_pos h', ih, Matrix.mul_assoc]
                rw [show (⟨a + (b + c), h'⟩ : Fin P.L) = ⟨a + b + c, h⟩ from Fin.ext (by dsimp; omega)]
              · have h' : ¬ a + (b + c) < P.L := by omega
                simp only [Nat.add_eq, propagateFrom, dif_neg h, dif_neg h', ih]
          rw [show P.L - (t₁.1 + 1) = (t₂.1 - (t₁.1 + 1)) + (1 + (P.L - (t₂.1 + 1))) by omega,
            hsp, hsp, show (t₁.1 + 1) + (t₂.1 - (t₁.1 + 1)) = t₂.1 by omega]
          simp only [propagateFrom, dif_pos (by omega : t₂.1 + 0 < P.L), Matrix.mul_one]
          rw [show (⟨t₂.1 + 0, by omega⟩ : Fin P.L) = t₂ from Fin.ext (Nat.add_zero _)]
          simp only [← Matrix.mulVec_mulVec]; rfl
        change star (propagateFrom P slots (t₁.1 + 1) (P.L - (t₁.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₁ *ᵥ z t₁)) ⬝ᵥ
            (propagateFrom P slots (t₂.1 + 1) (P.L - (t₂.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ z t₂)) = 0
        rw [hsplit1, dot_propagateFrom_eq P slots
            (LC.slotOp_adj_mul P VA VB (LC.boxA2_iso S hp (by norm_num) 0 0 θ) (LC.boxB2_iso S θ))
            (slotOp_preserves_ne P VA VB) (t₂.1 + 1) (P.L - (t₂.1 + 1)) _ _
            (hmid_blank t₂ _ fun ω hω j hj => by
              obtain ⟨ω', _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
              have hjt : j ≠ t₂ := fun h => by subst h; omega
              rw [slotOp_preserves_ne P VA VB t₂ ω ω' (left_ne_zero_of_mul h1') j hjt]
              exact blank_propagateFrom P slots (slotOp_preserves_ne P VA VB) (t₁.1 + 1) (t₂.1 - (t₁.1 + 1)) _
                (hmid_blank t₁ (z t₁) (hz_b t₁)) ω' (right_ne_zero_of_mul h1') j (by omega))
            (hmid_blank t₂ (z t₂) (hz_b t₂)),
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec (z t₂),
          midOp_adj_mul, Matrix.one_mulVec]
        dsimp only [z]; rw [dotProduct_sum]; refine Finset.sum_eq_zero fun r₀ _ => ?_
        rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀))]
        have hcomm_dev := (commute_devPrefixRef_slotOp P des VA VB r₀ t₂.1 t₂ (le_refl t₂.1)).eq
        have hmv_dev : liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ (slots t₂ *ᵥ ξ₁) =
            slots t₂ *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ ξ₁) := by
          rw [Matrix.mulVec_mulVec, hcomm_dev, ← Matrix.mulVec_mulVec]
        have hdev_t2 : ∀ a b, liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) a b ≠ 0 → a.2.2 t₂ = b.2.2 t₂ := fun a b hab => by
          simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at hab
          have hp' := Finset.prod_ne_zero_iff.mp (fun h => hab (by
            by_cases h1 : a.1 = b.1
            · by_cases h2 : a.2.1 = b.2.1
              · rw [if_pos h1, if_pos h2, one_mul, one_mul, h]
              · rw [if_pos h1, if_neg h2, zero_mul, mul_zero]
            · rw [if_neg h1, zero_mul])) t₂ (Finset.mem_univ t₂)
          rw [if_neg (Nat.lt_irrefl _)] at hp'; by_contra hne; exact hp' (if_neg hne)
        have hcomm_Ft_in : ∀ A : CMatrix (TC.Dat k),
            Commute (ℛ.op1 (.slotIn t₂) A) (FtRef P rL hrL des HP.a t₂ r₀) := fun A => by
          unfold FtRef; refine Commute.sum_right _ _ _ fun s hs => ?_
          have hst : s.1 < t₂.1 := (Finset.mem_filter.mp hs).2.2.1
          have hne : s ≠ t₂ := fun h => by subst h; exact lt_irrefl _ hst
          have h1' : Commute (ℛ.op1 (.slotIn t₂) A) (envRegOpRE (R := LC.Ref k) s (ordSignOp k)) := by
            rw [hordSign_diag]
            exact ((commute_envRegOpRE_diag_bf P des s _ hd_ordSign).1 (.slotIn t₂) A).symm
          have h2' : Commute (ℛ.op1 (.slotIn t₂) A) (envRegOpRE (R := LC.Ref k) s (ordPairOp (P.pattern s) 1)) := by
            rw [hordPair_diag (P.pattern s)]
            exact ((commute_envRegOpRE_diag_bf P des s _ (hd_ordPair (P.pattern s))).1 (.slotIn t₂) A).symm
          have h3' : Commute (ℛ.op1 (.slotIn t₂) A) (Ji ℛ des P.pattern HP.a s r₀ .ref) := by
            rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)]
            refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
            exact (ℛ.op1_commute (by simp) A _).mul_right (ℛ.op1_commute (by simp [hne.symm]) A _)
          have h4' : Commute (ℛ.op1 (.slotIn t₂) A) (EstSample ℛ des P.pattern HP.a s t₂ r₀) := by
            rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hne r₀]
            refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
            exact (ℛ.op1_commute (by simp) A _).mul_right
              (ℛ.op1_commute (by simp) A _)
          exact (((h1'.mul_right h2').mul_right h3').mul_right h4').smul_right _
        have hav_TF : ℛ.avAt (.slotIn t₂) (transCalibDiffRef P des HP.a t₂ r₀ *
            FtRef P rL hrL des HP.a t₂ r₀) = 0 := by
          rw [TC.Regs.avAt_apply]
          have hpull : ∀ X Y, Commute X (FtRef P rL hrL des HP.a t₂ r₀) →
              Commute Y (FtRef P rL hrL des HP.a t₂ r₀) →
              X * (transCalibDiffRef P des HP.a t₂ r₀ * FtRef P rL hrL des HP.a t₂ r₀) * Y =
              (X * transCalibDiffRef P des HP.a t₂ r₀ * Y) * FtRef P rL hrL des HP.a t₂ r₀ := fun X Y _ hY => by
            calc X * (transCalibDiffRef P des HP.a t₂ r₀ * FtRef P rL hrL des HP.a t₂ r₀) * Y
                = X * transCalibDiffRef P des HP.a t₂ r₀ * (FtRef P rL hrL des HP.a t₂ r₀ * Y) := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hY.eq.symm]; simp only [Matrix.mul_assoc]
          have hterm_pull : (2 ^ k : ℂ)⁻¹ • ∑ v : TC.Dat k, ∑ w : TC.Dat k,
                ℛ.op1 (.slotIn t₂) (Matrix.single v w 1) * (transCalibDiffRef P des HP.a t₂ r₀ *
                  FtRef P rL hrL des HP.a t₂ r₀) * ℛ.op1 (.slotIn t₂) (Matrix.single w v 1) +
              (1 - ℛ.op1 (.slotIn t₂) 1) * (transCalibDiffRef P des HP.a t₂ r₀ *
                FtRef P rL hrL des HP.a t₂ r₀) * (1 - ℛ.op1 (.slotIn t₂) 1) =
              ℛ.avAt (.slotIn t₂) (transCalibDiffRef P des HP.a t₂ r₀) *
                FtRef P rL hrL des HP.a t₂ r₀ := by
            rw [TC.Regs.avAt_apply, Matrix.add_mul, Matrix.smul_mul, Finset.sum_mul]
            congr 1
            · congr 1; refine Finset.sum_congr rfl fun v _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ =>
                  hpull _ _ (hcomm_Ft_in _) (hcomm_Ft_in _)
            · exact hpull _ _ ((Commute.one_left _).sub_left (hcomm_Ft_in _))
                ((Commute.one_left _).sub_left (hcomm_Ft_in _))
          rw [hterm_pull,
            avAt_transCalibDiffRef P des HP.a t₂ r₀, Matrix.zero_mul]
        have hbf_TF : ∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
            (transCalibDiffRef P des HP.a t₂ r₀ * FtRef P rL hrL des HP.a t₂ r₀) (r₁, e₁) (r₂, e₂) ≠ 0 →
            (ordPart (e₁ t₂)).map (fun x => (x.1, x.2.1)) = (ordPart (e₂ t₂)).map (fun x => (x.1, x.2.1)) := by
          intro r₁ r₂ e₁ e₂ hnz
          have hdg : ∀ (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
              envRegOpRE (R := LC.Ref k) t₂ (Matrix.diagonal d) =
                Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 t₂)) := fun d => by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
            by_cases h : (a1, b1) = (a2, b2)
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
            · rw [if_neg h]; split_ifs with ha hb hc'
              · exact absurd (Prod.ext ha (funext fun q => by by_cases hq : q = t₂; subst hq; exact hc'; have := congrFun hb q; simpa [hq] using this)) h
              all_goals simp
          have hind : ∀ bf : Bool × Fin 2,
              ((ordPart (e₁ t₂)).map (fun x => (x.1, x.2.1)) = some bf) ↔
              ((ordPart (e₂ t₂)).map (fun x => (x.1, x.2.1)) = some bf) := fun bf => by
            have hd : ∀ c' c, (ordPart c').map (fun x : Bool × Fin 2 × TC.Dat k × TC.Dat k => (x.1, x.2.1)) =
                (ordPart c).map (fun x : Bool × Fin 2 × TC.Dat k × TC.Dat k => (x.1, x.2.1)) →
                (if (ordPart c').map (fun x : Bool × Fin 2 × TC.Dat k × TC.Dat k => (x.1, x.2.1)) = some bf then (1 : ℂ) else 0) =
                (if (ordPart c).map (fun x : Bool × Fin 2 × TC.Dat k × TC.Dat k => (x.1, x.2.1)) = some bf then 1 else 0) :=
              fun c' c h => by rw [h]
            have hc := commute_envRegOpRE_diag_bf P des t₂
              (fun c => if (ordPart c).map (fun x : Bool × Fin 2 × TC.Dat k × TC.Dat k => (x.1, x.2.1)) = some bf then (1 : ℂ) else 0) hd
            have hcm := (hc.2.2.2.1 HP.a t₂ r₀).mul_right (hc.2.2.2.2 HP.a t₂ r₀)
            have heq := congrFun (congrFun hcm.eq (r₁, e₁)) (r₂, e₂)
            rw [hdg _, Matrix.diagonal_mul, Matrix.mul_diagonal] at heq
            have hdeq : (if (ordPart (e₁ t₂)).map (fun x => (x.1, x.2.1)) = some bf then (1 : ℂ) else 0) =
                (if (ordPart (e₂ t₂)).map (fun x => (x.1, x.2.1)) = some bf then 1 else 0) :=
              mul_left_cancel₀ hnz (by rw [mul_comm]; exact heq)
            constructor <;> intro hbf
            · by_contra hne; rw [if_pos hbf, if_neg hne] at hdeq; exact one_ne_zero hdeq
            · by_contra hne; rw [if_neg hne, if_pos hbf] at hdeq; exact zero_ne_one hdeq
          cases ho1 : (ordPart (e₁ t₂)).map (fun x => (x.1, x.2.1)) with
          | none =>
            cases ho2 : (ordPart (e₂ t₂)).map (fun x => (x.1, x.2.1)) with
            | none => rfl
            | some bf => have := (hind bf).mpr ho2; rw [ho1] at this; exact absurd this (by simp)
          | some bf => exact ((hind bf).mp ho1).symm
        change star (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ (slots t₂ *ᵥ ξ₁)) ⬝ᵥ
            (Complex.I • ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (ordPairOp true 1) *
              liftRunRE P (transCalibDiffRef P des HP.a t₂ r₀) *
              liftRunRE P (FtRef P rL hrL des HP.a t₂ r₀)) *ᵥ
              (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ
                (slots t₂ *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t₂.1))))) = 0
        rw [hmv_dev, dotProduct_smul, Matrix.mul_assoc, ← liftRunRE_mul_eq]
        rw [show (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ
              (slots t₂ *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t₂.1))) =
            slots t₂ *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ
              ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t₂.1)) from by
          rw [Matrix.mulVec_mulVec, hcomm_dev, ← Matrix.mulVec_mulVec]]
        rw [dot_slotOp_ordPair_liftRunRE_slotOp_eq_zero P S p θ h2 _ hav_TF hbf_TF _ _
          (fun ω hω => by
            obtain ⟨ω', _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
            rw [hdev_t2 ω ω' (left_ne_zero_of_mul h1')]
            exact hξ₁_blank ω' (right_ne_zero_of_mul h1'))
          (fun ω hω => by
            obtain ⟨ω', _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
            rw [hdev_t2 ω ω' (left_ne_zero_of_mul h1')]
            obtain ⟨ω'', _, h2'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1')
            have hz : ω'.2.2 = ω''.2.2 := by
              have hl := left_ne_zero_of_mul h2'
              simp only [Matrix.one_apply] at hl
              exact congrArg Prod.snd (by by_contra hc; exact (right_ne_zero_of_mul hl) (if_neg hc))
            rw [hz]
            exact historyWith_blank_ge P slots (slotOp_preserves_ne P VA VB) ψ t₂.1 ω'' (right_ne_zero_of_mul h2') t₂ le_rfl)
          (fun ω hω => by
            obtain ⟨ω', _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
            have hx : ω.1 = ω'.1 := by
              have hl := left_ne_zero_of_mul h1'
              simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply] at hl
              by_contra hc; exact (left_ne_zero_of_mul hl) (if_neg hc)
            rw [hx]
            obtain ⟨ω'', _, h2'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1')
            have hz := left_ne_zero_of_mul h2'
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, LAppDerivUVAux.zetaInsOp, LAppDerivUVAux.zetaDataOp] at hz
            have hpl := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
            rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨pa, ha, da, hpa⟩ | ⟨ja, hja⟩
            · rw [hpa] at hpl; rw [Matrix.mul_apply] at hpl
              obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpl
              rcases S.lvl_or_unusedLvl c with ⟨pc, hc1, dc, rfl⟩ | ⟨jc, rfl⟩
              · by_cases hpa1 : pa = .one
                · subst hpa1; exact ⟨ha, da, hpa⟩
                · simp [TC.Sectors.pathProj_apply, hpa1] at hc
              · simp [TC.Sectors.pathProj_apply] at hc
            · rw [hja, Matrix.mul_apply] at hpl; simp [TC.Sectors.pathProj_apply] at hpl),
          smul_zero]
      · simp [w, h2]
      · simp [w, h1]
      · simp [w, h1]
    have hpyth : ∑ ω, ‖(∑ t : Fin P.L, w t) ω‖ ^ 2 = ∑ t : Fin P.L, ∑ ω, ‖w t ω‖ ^ 2 := by
      simp_rw [sum_normSq_eq_re_dot]
      rw [show star (∑ t : Fin P.L, w t) = ∑ t : Fin P.L, star (w t) from by funext ω; simp [Finset.sum_apply],
        sum_dotProduct]
      simp_rw [dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_eq_single t₁]
      · intro t₂ _ hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · have h' := congrArg star (horth t₂ t₁ h)
          rw [star_zero, star_dotProduct, star_star] at h'
          rw [h', Complex.zero_re]
        · rw [horth t₁ t₂ h, Complex.zero_re]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hdiag : ∀ t : Fin P.L, P.pattern t = true →
        ∑ ω, ‖w t ω‖ ^ 2 ≤
          100 * ∑ r₀ ∈ Rlt t,
            ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r₀ *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (P.pattern t) 1) *ᵥ
                (slots t *ᵥ recHistory P des VA VB ψ r₀ t))) ω‖ ^ 2 := fun t ht => by
      dsimp only [w]; rw [if_pos ht]
      let inner (r₀ : SampleSeq P.L des) :=
        Complex.I • (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
          liftRunRE P (transCalibDiffRef P des HP.a t r₀) *
          liftRunRE P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
          (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
            (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1)))
      have hdrop : ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner r₀))) ω‖ ^ 2 =
          ∑ ω, ‖(∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner r₀) ω‖ ^ 2 := by
        let z := ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner r₀
        have hz_blank : ∀ ω, z ω ≠ 0 → ∀ j : Fin P.L, t.1 + 1 ≤ j.1 → ω.2.2 j = none := by
          intro ω hω j hj
          obtain ⟨r₀, hr₀, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [z, Finset.sum_apply] using hω)
          obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hrne)
          have hdev_eq : ω.2.2 j = ω₁.2.2 j := by
            have hl := left_ne_zero_of_mul h1
            simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.of_apply] at hl
            have hp : ∏ q : Fin P.L, (if q.1 < t.1 then regKraus des (r₀ q) (ω₁.2.2 q) (ω.2.2 q)
                else if ω₁.2.2 q = ω.2.2 q then 1 else 0) ≠ 0 := fun hp0 => hl (by
              by_cases hr' : ω₁.1 = ω.1 <;> by_cases hs' : ω₁.2.1 = ω.2.1
              · simp only [hr', hs', if_true, one_mul, map_eq_zero]
                exact hp0
              · simp [hs']
              · simp [hr']
              · simp [hr'])
            have hqj := Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j)
            rw [if_neg (by omega : ¬ j.1 < t.1)] at hqj
            by_contra hne; exact hqj (if_neg (Ne.symm hne))
          rw [hdev_eq]
          have h1r := right_ne_zero_of_mul h1
          dsimp only [inner] at h1r
          simp only [Pi.smul_apply, smul_eq_mul] at h1r
          obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
            simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1r)
          have hsupp_l : ∀ (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
              SuppLERE t.1 M → ∀ a b, liftRunRE P M a b ≠ 0 → a.2.2 j = b.2.2 j := fun M hM a b hab => by
            simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply] at hab
            have hm := right_ne_zero_of_mul hab; rw [hM a.2.1 b.2.1 a.2.2 b.2.2] at hm
            by_cases hc : ∀ q : Fin P.L, t.1 + 1 ≤ q.1 → a.2.2 q = b.2.2 q
            · exact hc j hj
            · rw [if_neg hc] at hm; exact absurd rfl hm
          have ho_eq : ∀ a b, envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1) a b ≠ 0 →
              a.2.2 j = b.2.2 j := fun a b hab => by
            simp only [envRegOp, Matrix.of_apply] at hab
            have hjt : j ≠ t := fun h => by subst h; omega
            have hc : Function.update a.2.2 t none = Function.update b.2.2 t none := by
              by_contra h; rw [if_neg (by tauto)] at hab; exact hab rfl
            have := congrFun hc j; simpa [hjt] using this
          have h2l := left_ne_zero_of_mul h2
          obtain ⟨ω₃, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using h2l)
          obtain ⟨ω₄, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h3)
          rw [ho_eq ω₁ ω₄ (left_ne_zero_of_mul h4),
            hsupp_l _ (suppLERE_sub (suppLERE_smul _ (suppLERE_sum _ fun H _ =>
                suppLERE_mul (suppLE_transURef P rL hrL des HP.a t r₀ _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) _)))
                (suppLERE_smul _ (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) _)))
              ω₄ ω₃ (right_ne_zero_of_mul h4)]
          have hFt_supp : SuppLERE t.1 (FtRef P rL hrL des HP.a t r₀) := by
            unfold FtRef; refine suppLERE_sum _ fun s hs => ?_
            have hst := (Finset.mem_filter.mp hs).2.2.1
            have hs_ne : s ≠ t := fun h => by subst h; exact lt_irrefl _ hst
            have hJi : SuppLERE t.1 (Ji ℛ des P.pattern HP.a s r₀ .ref) := by
              rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inl rfl⟩) _))
            have hEst : SuppLERE t.1 (EstSample ℛ des P.pattern HP.a s t r₀) := by
              rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hs_ne r₀]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inr rfl⟩) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨t, by omega, Or.inr rfl⟩) _))
            have henv : ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                SuppLERE t.1 (envRegOpRE (R := LC.Ref k) s M) := fun M q₁ q₂ e₁ e₂ => by
              simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
              by_cases hgt : ∀ w : Fin P.L, t.1 + 1 ≤ w.1 → e₁ w = e₂ w
              · rw [if_pos hgt, if_pos (by omega : s.1 < t.1 + 1)]
                refine congrArg (fun x => (if q₁ = q₂ then (1 : ℂ) else 0) * x)
                  (if_congr ?_ (by simp [show s.1 < t.1 + 1 by omega]) rfl)
                constructor
                · intro h; funext w; by_cases hws : w = s
                  · subst hws; simp
                  · by_cases hw : w.1 < t.1 + 1
                    · have := congrFun h w
                      simp only [Function.update_of_ne hws, if_pos hw] at this ⊢; exact this
                    · simp only [Function.update_of_ne hws, if_neg hw]
                · intro h; funext w; by_cases hws : w = s
                  · subst hws; simp
                  · by_cases hw : w.1 < t.1 + 1
                    · have := congrFun h w
                      simp only [Function.update_of_ne hws, if_pos hw] at this ⊢; exact this
                    · simp only [Function.update_of_ne hws]
                      exact hgt w (Nat.le_of_not_lt hw)
              · rw [if_neg hgt]
                by_cases hr : q₁ = q₂
                · by_cases hu : Function.update e₁ s none = Function.update e₂ s none
                  · exact (hgt fun w hw => by
                      have hne : w ≠ s := fun he => by subst he; omega
                      simpa [Function.update_of_ne hne] using congrFun hu w).elim
                  · simp [hr, hu]
                · simp [hr]
            exact suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul (henv _) (henv _)) hJi) hEst)
          rw [hsupp_l _ hFt_supp ω₃ ω₂ (right_ne_zero_of_mul h3)]
          obtain ⟨ω₅, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h2)
          have hd5 : ω₂.2.2 j = ω₅.2.2 j := by
            have hl := left_ne_zero_of_mul h5
            simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at hl
            have hp : ∏ q : Fin P.L, (if q.1 < t.1 then regKraus des (r₀ q) (ω₂.2.2 q) (ω₅.2.2 q)
                else if ω₂.2.2 q = ω₅.2.2 q then 1 else 0) ≠ 0 := fun hp0 => hl (by
              by_cases h1 : ω₂.1 = ω₅.1 <;> by_cases h2 : ω₂.2.1 = ω₅.2.1
              · simp only [h1, h2, if_true, one_mul]
                exact hp0
              · simp [h2]
              · simp [h1]
              · simp [h1])
            have hqj := Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j)
            rw [if_neg (by omega : ¬ j.1 < t.1)] at hqj
            by_contra hne; exact hqj (if_neg hne)
          rw [hd5]
          obtain ⟨ω₆, _, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h5)
          have hjt : j ≠ t := fun h => by subst h; omega
          rw [slotOp_preserves_ne P VA VB t ω₅ ω₆ (left_ne_zero_of_mul h6) j hjt]
          obtain ⟨ω₇, _, h7⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h6)
          have hz7 : ω₆.2.2 = ω₇.2.2 := by
            have hl := left_ne_zero_of_mul h7
            simp only [Matrix.one_apply] at hl
            have := right_ne_zero_of_mul hl
            have : ω₆.2 = ω₇.2 := by by_contra hc; exact this (if_neg hc)
            exact congrArg Prod.snd this
          rw [hz7]
          exact historyWith_blank_ge P slots (slotOp_preserves_ne P VA VB) ψ t.1 ω₇ (right_ne_zero_of_mul h7) j (by omega)
        have hmz_blank : ∀ ω, (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ z) ω ≠ 0 →
            ∀ j : Fin P.L, t.1 + 1 ≤ j.1 → ω.2.2 j = none := fun ω hω j hj => by
          obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
          have hmid : ω.2.2 = ω₁.2.2 := by
            have hm' := left_ne_zero_of_mul h1
            simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
            have : ω.2 = ω₁.2 := by by_contra hc; rw [if_neg hc, mul_zero] at hm'; exact hm' rfl
            exact congrArg Prod.snd this
          rw [hmid]; exact hz_blank ω₁ (right_ne_zero_of_mul h1) j hj
        change ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P slots (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ z))) ω‖ ^ 2 = ∑ ω, ‖z ω‖ ^ 2
        simp_rw [sum_normSq_eq_re_dot]; congr 1
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
          postOp_adj_mul, Matrix.one_mulVec]
        rw [dot_propagateFrom_eq P slots
            (LC.slotOp_adj_mul P VA VB (LC.boxA2_iso S hp (by norm_num) 0 0 θ) (LC.boxB2_iso S θ))
            (slotOp_preserves_ne P VA VB) (t.1 + 1) (P.L - (t.1 + 1)) _ _ hmz_blank hmz_blank,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t)ᴴ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t),
          midOp_adj_mul, Matrix.one_mulVec]
      rw [hdrop]
      have hcontr : ∑ ω, ‖(∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner r₀) ω‖ ^ 2 ≤
          ∑ r₀ ∈ Rlt t, ∑ ω, ‖inner r₀ ω‖ ^ 2 := by
        have h := devPrefixRef_conjTranspose_sum_mulVec_normSq_le P des t.1 (fun r₀ =>
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ inner r₀)
        have hp' : ∀ v, ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ v) ω‖ ^ 2 =
            ∑ ω, ‖v ω‖ ^ 2 := fun v => by
          simp_rw [sum_normSq_eq_re_dot]; congr 1
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            postOp_adj_mul P, Matrix.one_mulVec]
        have hcomm : ∑ r₀ ∈ Rlt t, (LC.lift P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
              (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ inner r₀) =
            LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner r₀ := by
          rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun r₀ _ => ?_
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have := (liftRE_postOp_eq P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ).symm
          exact congrArg (· *ᵥ inner r₀) (by
            simpa [show LC.lift P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) = liftRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) from rfl,
              liftRE_conjTranspose_eq, ← liftRunRE_conjTranspose_eq] using this.symm)
        dsimp only [Rlt] at h ⊢
        rw [show (∑ ω, ‖(∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t.1 ≤ j.1 → r j = none),
            (LC.lift P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ inner r₀) ω‖ ^ 2) =
          ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t.1 ≤ j.1 → r j = none),
              (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ inner r₀) ω‖ ^ 2 by
          rw [hcomm], hp'] at h
        simp_rw [hp'] at h; exact h
      refine hcontr.trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r₀ _ => ?_
      have hT_le : ‖liftRunRE P (transCalibDiffRef P des HP.a t r₀)‖ ≤ 10 := by
        have h1 := norm_transCalibDiffRef_le P des HP hk hL (by linarith) t r₀
        refine (TC.norm_le_of_sum_norm_sq_le (c := 10) (by norm_num) fun v => ?_).trans (by linarith)
        have hlift_apply : ∀ (u : (Fin D × P.Mem) × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) → ℂ) x y,
            (liftRunRE P (transCalibDiffRef P des HP.a t r₀) *ᵥ u) (x, y) =
            (transCalibDiffRef P des HP.a t r₀ *ᵥ fun z => u (x, z)) y := fun u x y => by
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun z _ => ?_
            simp [liftRunRE, Matrix.kroneckerMap_apply]
          · intro x' _ hx'; exact Finset.sum_eq_zero fun z _ => by
              simp [liftRunRE, Matrix.kroneckerMap_apply, hx'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_p : ∀ f : (Fin D × P.Mem) × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) → ℝ,
            ∑ p, f p = ∑ x, ∑ y, f (x, y) := fun f => Fintype.sum_prod_type f
        have : ∑ x : Fin D × P.Mem, ∑ y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ‖(transCalibDiffRef P des HP.a t r₀ *ᵥ fun z => v (x, z)) y‖ ^ 2 ≤
          10 ^ 2 * ∑ x : Fin D × P.Mem, ∑ y, ‖v (x, y)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ =>
            (sum_normSq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        rw [hsum_p, hsum_p]; simp_rw [hlift_apply]; exact this
      have hord_comm_T : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1))
          (liftRunRE P (transCalibDiffRef P des HP.a t r₀)) := by
        rw [← hlift_env t (ordPairOp (k := k) true 1)]
        show _ * _ = _ * _; rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
          (commute_envRegOpRE_ordPairOp_true_T P des HP.a t r₀).eq]
      have hord_comm_Ft : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1))
          (liftRunRE P (FtRef P rL hrL des HP.a t r₀)) := by
        rw [← hlift_env t (ordPairOp (k := k) true 1)]
        show _ * _ = _ * _; rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
          (commute_envRegOpRE_ordPairOp_true_Ft P des HP.a t r₀).eq]
      have hdropI : ∀ ω, ‖inner r₀ ω‖ = ‖((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *
          liftRunRE P (transCalibDiffRef P des HP.a t r₀) *
          liftRunRE P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
          (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
            (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1)))) ω‖ := fun ω => by
        dsimp only [inner]; rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      simp_rw [hdropI]
      rw [Matrix.mul_assoc (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1)),
        ← Matrix.mul_assoc (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1)),
        hord_comm_T.eq, Matrix.mul_assoc, hord_comm_Ft.eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc (liftRunRE P (transCalibDiffRef P des HP.a t r₀)),
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      let u_step := liftRunRE P (FtRef P rL hrL des HP.a t r₀) *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1) *ᵥ
          (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
            (slots t *ᵥ ((LAppDerivUVAux.zetaInsOp P S ⊗ₖ 1) *ᵥ LC.historyWith P slots ψ t.1))))
      have h1 : ∑ ω, ‖(liftRunRE P (transCalibDiffRef P des HP.a t r₀) *ᵥ u_step) ω‖ ^ 2 ≤
          100 * ∑ ω, ‖u_step ω‖ ^ 2 := by
        refine (sum_normSq_mulVec_le _ u_step).trans (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        nlinarith [hT_le, norm_nonneg (liftRunRE P (transCalibDiffRef P des HP.a t r₀))]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      dsimp only [u_step]
      rw [Matrix.mulVec_mulVec _ (slots t), slotOp_mul_zetaInsOp P S p θ ht]
      let K_z := (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t
      have hK_norm : ‖K_z‖ ≤ 1 := by
        have hz : ‖((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
            (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))‖ ≤ 1 := by
          refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
          rw [one_pow, one_mul]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hv : ((((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
                (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ v) ω =
              if ∃ h d, ω.1.1 = S.lvl .zero h d then
                (if ∃ d, ω.1.1 = S.lvl .zero 0 d then (1 : ℂ) else -1) * v ω else 0 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single ω]
            · rcases S.lvl_or_unusedLvl ω.1.1 with ⟨pa, ha, da, hpa⟩ | ⟨ja, hja⟩
              · rw [hpa]; simp only [if_true, mul_one, Matrix.mul_apply, TC.Sectors.pathProj_apply]
                rw [Finset.sum_eq_single (S.lvl pa ha da)]
                · by_cases hpa0 : pa = .zero
                  · subst hpa0; simp only [S.path_lvl, and_self, if_true, one_mul, Zh_apply_lvl]
                    rw [if_pos ⟨ha, da, rfl⟩]; fin_cases ha
                    · rw [if_pos ⟨da, rfl⟩]; simp [LC.flowSign]
                    · rw [if_neg (by rintro ⟨d, hd⟩; exact absurd (S.lvl_inj.mp hd).2.1 (by decide))]; simp [LC.flowSign]
                  · simp [S.path_lvl, hpa0]
                · intro c _ hc; rcases S.lvl_or_unusedLvl c with ⟨pc, hc1, dc, rfl⟩ | ⟨jc, rfl⟩ <;> simp [hc, Ne.symm hc]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · rw [hja]; simp [Matrix.mul_apply, TC.Sectors.pathProj_apply]
            · intro ω' _ hne
              by_cases h2 : (ω.1.2, ω.2) = (ω'.1.2, ω'.2)
              · rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
                have h1' : ω.1.1 ≠ ω'.1.1 := fun h => hne (Prod.ext (Prod.ext h h2a) h2b).symm
                have hz0 : (S.pathProj .zero * S.Zh) ω.1.1 ω'.1.1 = 0 := by
                  rw [pathProj_mul_Zh_eq_coreOp]
                  rcases S.lvl_or_unusedLvl ω.1.1 with ⟨pa, ha, da, hpa⟩ | ⟨ja, hja⟩ <;>
                  rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨pb, hb, db, hpb⟩ | ⟨jb, hjb⟩
                  · rw [hpa, hpb] at h1' ⊢
                    rw [TC.Sectors.coreOp_apply_lvl_lvl]
                    by_cases hp : pa = .zero ∧ pb = .zero
                    · rcases hp with ⟨rfl, rfl⟩
                      by_cases hh : ha = hb
                      · subst hh
                        have hd : da ≠ db := fun he => h1' (by subst he; rfl)
                        simp [Matrix.one_apply, hd]
                      · fin_cases ha <;> fin_cases hb <;> first | exact absurd rfl hh | simp
                    · simp only [Matrix.single_apply]
                      split_ifs with h
                      · exact absurd ⟨h.1.symm, h.2.symm⟩ hp
                      · exact zero_mul _
                  · rw [hpa, hjb]; exact TC.Sectors.coreOp_apply_unusedLvl_right _ _ _ _ _ _
                  · rw [hja, hpb]; exact TC.Sectors.coreOp_apply_unusedLvl_left _ _ _ _ _ _
                  · rw [hja, hjb]; exact TC.Sectors.coreOp_apply_unusedLvl_left _ _ _ _ _ _
                simp [hz0]
              · have hor : ω.1.2 ≠ ω'.1.2 ∨ ω.2 ≠ ω'.2 := by
                  by_contra h; push Not at h; exact h2 (Prod.ext h.1 h.2)
                rcases hor with hm | hr
                · simp [hm]
                · simp [hr]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hv]; split_ifs <;> simp
        exact (Matrix.l2_opNorm_mul _ _).trans (by
          have h1s := norm_slotSignOpCfg_le (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t
          have hnn : 0 ≤ ‖((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
              (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))‖ := norm_nonneg _
          nlinarith [hz, h1s, hnn])
      have h1k : ∀ (A : CMatrix (Fin D × P.Mem)) (B : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
          Commute ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ B) (A ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) :=
        fun A B => by
          show ((1 : CMatrix _) ⊗ₖ B) * (A ⊗ₖ (1 : CMatrix _)) = (A ⊗ₖ (1 : CMatrix _)) * ((1 : CMatrix _) ⊗ₖ B)
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
      have envRegOp_diag : ∀ (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (Matrix.diagonal d) =
            Matrix.diagonal fun ω => d (ω.2.2 j) := fun j d => by
        ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
        simp only [envRegOp_apply, Matrix.diagonal_apply]
        by_cases he : (x₁, r₁, e₁) = (x₂, r₂, e₂)
        · rcases Prod.mk.inj he with ⟨rfl, hre⟩
          rcases Prod.mk.inj hre with ⟨rfl, rfl⟩
          simp
        · rw [if_neg he]
          split_ifs with h1 h2
          · exfalso; apply he
            refine Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => ?_))
            by_cases hq : q = j
            · subst hq; exact h2
            · simpa [hq] using congrFun h1.2.2 q
          · rfl
          · rfl
      have hcomm_K_ord : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1)) K_z := by
        have h1 : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1))
            (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
              (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
          rw [← hlift_env t (ordPairOp (k := k) true 1)]
          exact h1k _ _
        have h2 : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1))
            (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t) := by
          have hp_d : ordPairOp (k := k) true 1 = Matrix.diagonal (fun c => match ordPart c with | some (b', _, _, _) => if b' = true then 1 else 0 | none => 0) := by
            ext c' c; simp only [ordPairOp_apply, Matrix.diagonal_apply]
            cases c' with
            | none => cases c <;> simp [ordPart]
            | some l1 => cases c with
              | none => simp [ordPart]
              | some l2 =>
                cases l1 with
                | inl a1 => cases a1 <;> cases l2 with
                  | inl a2 => cases a2 <;> (simp [ordPart, Matrix.one_apply]; try (split_ifs <;> simp_all))
                  | inr b2 => cases b2 <;> (simp [ordPart, Matrix.one_apply]; try (split_ifs <;> simp_all))
                | inr b1 => cases b1 <;> cases l2 with
                  | inl a2 => cases a2 <;> (simp [ordPart, Matrix.one_apply]; try (split_ifs <;> simp_all))
                  | inr b2 => cases b2 <;> (simp [ordPart, Matrix.one_apply]; try (split_ifs <;> tauto))
          all_goals try exact (by split_ifs <;> tauto)
          have hs_d : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := rfl
          change Commute (envRegOp t (ordPairOp true 1)) (envRegOp t (ordSignOp k))
          rw [hp_d, hs_d, envRegOp_diag, envRegOp_diag]
          show _ * _ = _ * _; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext x; ring
        exact h1.mul_right h2
      have hcomm_K_dev : Commute (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) K_z := by
        have h1 : Commute (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))
            (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
              (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) :=
          h1k _ _
        have h2 : Commute (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))
            (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t) := by
          have hs_d : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := rfl
          change Commute _ (envRegOp t (ordSignOp k))
          rw [hs_d, envRegOp_diag]
          show _ * _ = _ * _; ext a b
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          by_cases h0 : liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) a b = 0
          · simp [h0]
          · have ht_eq : a.2.2 t = b.2.2 t := by
              simp only [liftRunRE, LAppDerivUVAux.devPrefixRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at h0
              have hp : ∏ q : Fin P.L, (if q.1 < t.1 then regKraus des (r₀ q) (a.2.2 q) (b.2.2 q)
                  else if a.2.2 q = b.2.2 q then 1 else 0) ≠ 0 := fun hp0 => h0 (by
                have hpf : (∏ x : Fin P.L, if x < t then regKraus des (r₀ x) (a.2.2 x) (b.2.2 x)
                    else if a.2.2 x = b.2.2 x then 1 else 0) = 0 :=
                  (Finset.prod_congr rfl fun x _ => by simp only [Fin.lt_def]).trans hp0
                simp [hpf])
              have hqt := Finset.prod_ne_zero_iff.mp hp t (Finset.mem_univ t)
              rw [if_neg (Nat.lt_irrefl _)] at hqt
              by_contra hne; exact hqt (if_neg hne)
            rw [ht_eq]; ring
        exact h1.mul_right h2
      have hcomm_K_Ft : Commute (liftRunRE P (FtRef P rL hrL des HP.a t r₀)) K_z := by
        have h1 : Commute (liftRunRE P (FtRef P rL hrL des HP.a t r₀))
            (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
              (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) :=
          h1k _ _
        have h2 : Commute (liftRunRE P (FtRef P rL hrL des HP.a t r₀))
            (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t) := by
          have hs_d : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := rfl
          have hd_bf : ∀ c' c, (ordPart (k := k) c').map (fun x => (x.1, x.2.1)) =
              (ordPart (k := k) c).map (fun x => (x.1, x.2.1)) →
              (match ordPart (k := k) c' with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) =
              (match ordPart (k := k) c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
            intro c' c h
            cases hc1 : ordPart (k := k) c' <;> cases hc2 : ordPart (k := k) c <;> simp [hc1, hc2] at h ⊢
            exact congrArg LC.flowSign h.2
          have hc := ((commute_envRegOpRE_diag_bf P des t _ hd_bf).2.2.2.2 HP.a t r₀).symm
          change Commute _ (envRegOp t (ordSignOp k))
          rw [hs_d, (hlift_env t (Matrix.diagonal _)).symm]
          show _ * _ = _ * _; rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq, hc.eq]
        exact h1.mul_right h2
      have hdev_slot : liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ (slots t *ᵥ LC.historyWith P slots ψ t.1) =
          slots t *ᵥ recHistory P des VA VB ψ r₀ t.1 := by
        have hcomm : Commute (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) (slots t) :=
          commute_devPrefixRef_slotOp P des VA VB r₀ t.1 t (le_refl t.1)
        rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
          devPrefixRef_mulVec_historyWith_eq P des VA VB ψ r₀ t.1 (Nat.le_of_lt t.2)]
      have hFt_eq : liftRunRE P (FtRef P rL hrL des HP.a t r₀) =
          FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r₀ := by
        have hlift_op1 : ∀ (a : TC.Addr P.L), a ≠ .out → ∀ M : CMatrix (TC.Dat k),
            liftRunRE P ((TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a M) =
              (TC.Regs.cfg (Lab := LC.Lab2 k ⊕ LC.Lab2 k) TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 a M :=
          fun a ha M => (TC.Regs.cfg_op1_of_ne_out (Lab := LC.Lab2 k ⊕ LC.Lab2 k) TC.Lens.empty rL TC.Lens.Lawful.empty hrL ha M).symm
        have hlift_Ji : ∀ s : Fin P.L,
            liftRunRE P (Ji (TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL) des P.pattern HP.a s r₀ .ref) =
              Ji (TC.Regs.cfg (Lab := LC.Lab2 k ⊕ LC.Lab2 k) TC.Lens.empty rL TC.Lens.Lawful.empty hrL) des P.pattern HP.a s r₀ .ref := fun s => by
          rw [Ji_eq_pauli_sum _ des P.pattern HP.a s r₀ (by simp),
            Ji_eq_pauli_sum _ des P.pattern HP.a s r₀ (by simp), liftRunRE_smul_eq, liftRunRE_sum_eq]
          congr 1; exact Finset.sum_congr rfl fun Q _ => by
            rw [liftRunRE_mul_eq, hlift_op1 .ref (by simp), hlift_op1 (.slotIn s) (by simp)]
        have hlift_Est : ∀ s : Fin P.L, s ≠ t →
            liftRunRE P (EstSample (TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL) des P.pattern HP.a s t r₀) =
              EstSample (TC.Regs.cfg (Lab := LC.Lab2 k ⊕ LC.Lab2 k) TC.Lens.empty rL TC.Lens.Lawful.empty hrL) des P.pattern HP.a s t r₀ := fun s hst => by
          rw [EstSample_eq_pauli_sum _ des P.pattern HP.a hst r₀,
            EstSample_eq_pauli_sum _ des P.pattern HP.a hst r₀, liftRunRE_smul_eq, liftRunRE_sum_eq]
          congr 1; exact Finset.sum_congr rfl fun Q _ => by
            rw [liftRunRE_mul_eq, hlift_op1 (.slotOut s) (by simp), hlift_op1 (.slotOut t) (by simp)]
        unfold FtRef FtCfg
        dsimp only
        rw [liftRunRE_sum_eq]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
        rw [liftRunRE_smul_eq, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRunRE_mul_eq,
          hlift_env s (ordSignOp k), hlift_env s (ordPairOp (P.pattern s) 1), hlift_Ji s, hlift_Est s hst]
        convert rfl
      have hK_fold : (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t = K_z := rfl
      rw [hK_fold, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) K_z,
        hcomm_K_dev.eq, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp true 1)) K_z,
        hcomm_K_ord.eq, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ (liftRunRE P (FtRef P rL hrL des HP.a t r₀)) K_z,
        hcomm_K_Ft.eq, ← Matrix.mulVec_mulVec]
      refine (sum_normSq_mulVec_le K_z _).trans ?_
      have h1K : ‖K_z‖ ^ 2 ≤ 1 := by nlinarith [hK_norm, norm_nonneg K_z]
      calc ‖K_z‖ ^ 2 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1K (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = _ := by rw [one_mul, hFt_eq, hdev_slot, ht]
    rw [hdecomp, hpyth]
    calc ∑ t : Fin P.L, ∑ ω, ‖w t ω‖ ^ 2
        = ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true), ∑ ω, ‖w t ω‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [w, ht]
      _ ≤ 100 * ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
            ∑ r₀ ∈ Rlt t,
              ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r₀ *ᵥ
                (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (P.pattern t) 1) *ᵥ
                  (slots t *ᵥ recHistory P des VA VB ψ r₀ t))) ω‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht => hdiag t (Finset.mem_filter.mp ht).2
      _ ≤ 100 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (costtwo_F_prefix P rL hrL des HP hL hlam S hp 0 0 θ VB (LC.boxB2_iso S θ) ψ
              (normSq_basisInput_eq_one S false))
            (by norm_num)
      _ = 200 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by ring
  have hRHS : 200 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 ≤ (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := by
    have hpos : 0 ≤ HP.b ^ 2 / cs.lam := div_nonneg (sq_nonneg HP.b) cs.lam_pos.le
    calc 200 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2
        = (200 * 10 ^ 16) * (HP.b ^ 2 / cs.lam) := by ring
      _ ≤ (10 ^ 20 * 1) * (HP.b ^ 2 / cs.lam) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ ≤ (10 ^ 20 * HP.β) * (HP.b ^ 2 / cs.lam) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HP.one_le_β (by norm_num)) hpos
      _ = (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := by ring
  have hint := (integrable_derivVG_terms P S des HP.a p).2.2.1
  calc ∫ θ, ∑ ω, ‖(derivDV_eq P S des HP.a HP.a p θ +
        derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ ∫ _θ, 200 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 ∂(LC.haar2 k) :=
        integral_mono hint (integrable_const _) hpt
    _ = 200 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by simp
    _ ≤ (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := hRHS

end LAppDerivUVAux

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

set_option maxHeartbeats 800000 in
/-- The centered difference controls the sum of the derivative at the slot and earlier G terms. -/
theorem derivV_eq_add_derivG_B_lt_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω,
        ‖(derivDV_eq P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) :=
  LAppDerivUVAux.derivV_eq_add_derivG_B_lt_sq_le_aux P S des HP hk hc hlam hp

end

end Indefinite.LApp.Sampled
