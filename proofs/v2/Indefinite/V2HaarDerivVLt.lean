import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarDerivVIntegrals

/-!
# V derivative strictly before the test slot

Before the test slot the sign is separated prior to using the common supply.
The sampled operator on the current input costs at most 8 in norm and 64 in
squared norm, uniformly over the sample and the prefix.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open Indefinite.LApp.LAppDerivUVAux

open private
  Fproj_eq_FtRef_on_side FtRef_indep_u blank_propagateFrom commute_envRegOpRE_ordPairOp_true_Ft
  commute_liftRunRE_propagateFrom continuous_boxA2_fn continuous_boxB2_fn
  continuous_prefDerivV_fn continuous_setThetaV continuous_slotOp_fn countSideBefore_lt_of_eq
  LAppDerivUVAux.devPrefixRef devPrefixRef_conjTranspose_sum_mulVec_normSq_le devPrefixRef_preserves_envSide
  devPrefixRef_zero_eq_one dot_propagateFrom_eq envRegOpRE_commute_disj envRegOpRE_diag_comm
  envRegOpRE_ordProj_eq_ordPairOp_on_side envSideOnly historyWith_blank_ge
  historyWith_supSlot_eq_genRecHistory integral_haar2_setThetaV isOrdB liftRE_conjTranspose_eq
  liftRE_postOp_eq liftRunRE_conjTranspose_eq liftRunRE_envRegOpRE_eq liftRunRE_midOp_comm
  liftRunRE_mul_eq liftRunRE_smul_eq liftRunRE_sum_eq liftSupRE liftSupRE_FtRef_eq_FtCfg
  liftSupRE_envRegOpRE liftSupRE_mul liftSupRE_slotOp midOp_adj_mul normSq_basisInput_eq_one
  normSq_eq_dot op1_preserves_envSide_iff op1_preserves_isOrdB_iff ordPairOp_one_eq_diagonal
  postOp_adj_mul prefDerivV_envSideOnly prefDerivV_eq_sum prop_add_eq propagateFrom
  regKraus_none_commute_of_ord regKraus_none_conjTranspose_mul_ordProj_mul
  runWith_insAt_eq_propagate slotOp_preserves_envSide slotOp_preserves_ne
  sum_devOutRef_conj_mul_eq_prefix sum_normSq_liftSupRE_mulVec_le supSlot_history_counter_le
  suppLERE_commute_slotOp_gt suppLERE_devPrefixRef suppLERE_envRegOpRE_le suppLERE_mul
  suppLERE_op1_le suppLERE_smul suppLERE_sum
  from Indefinite.LAppDerivV

namespace LAppDerivUVAux

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

set_option maxHeartbeats 4000000 in
private theorem derivBV_eq_prefix_lt (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) {t : Fin P.L} (ht : P.pattern t = true) :
    let ℛ := uvRefEnvRegs P.L k
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let Rlt := Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t.1 ≤ j.1 → r j = none)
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
  intro ℛ rL hrL Rlt
  have henv_supp : ∀ (m : ℕ) (s : Fin P.L), s.1 ≤ m → ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      SuppLERE m (envRegOpRE (R := LC.Ref k) s M) := fun m s hsm M r₁ r₂ e₁ e₂ => by
    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hgt : ∀ j : Fin P.L, m + 1 ≤ j.1 → e₁ j = e₂ j
    · rw [if_pos hgt]
      congr 1; refine if_congr (by
        simp only [funext_iff]; constructor <;> intro hall j
        · by_cases hjs : j = s
          · subst hjs; simp
          · by_cases hlt : j.1 < m + 1
            · rw [Function.update_of_ne hjs, Function.update_of_ne hjs, if_pos hlt, if_pos hlt]
              simpa [Function.update_of_ne hjs] using hall j
            · rw [Function.update_of_ne hjs, Function.update_of_ne hjs, if_neg hlt, if_neg hlt]
        · by_cases hjs : j = s
          · subst hjs; simp
          · by_cases hlt : j.1 < m + 1
            · have hj := hall j
              rw [Function.update_of_ne hjs, Function.update_of_ne hjs, if_pos hlt, if_pos hlt] at hj
              simpa [Function.update_of_ne hjs] using hj
            · simpa [Function.update_of_ne hjs] using hgt j (Nat.le_of_not_lt hlt))
        (by simp [show s.1 < m + 1 by omega])
        (by simp [show s.1 < m + 1 by omega])
    · rw [if_neg hgt]
      by_cases hrr : r₁ = r₂
      · subst hrr; simp only [if_true, one_mul]
        exact if_neg fun hall => hgt fun j hj => by
          have hjs : j ≠ s := fun he => by subst he; omega
          simpa [Function.update_of_ne hjs] using congrFun hall j
      · simp [hrr]
  let F (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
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
      have hJi_eq : Ji ℛ des P.pattern a s r .ref = Ji ℛ des P.pattern a s r' .ref := by simp [Ji, hCu_eq]
      have hEst_eq : EstSample ℛ des P.pattern a s t r = EstSample ℛ des P.pattern a s t r' := by simp [EstSample, hCv_eq]
      have hT_eq : transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ =
          transURef P rL hrL des θ_val t r' (LC.pauli H)ᵀ := by
        unfold transURef
        exact congrArg (ℛ.op1 (.slotIn t)) (Ui_dependsBefore des P.pattern θ_val t (LC.pauli H)ᵀ
          r r' fun j hj => hrr j (by omega))
      rw [hrr s (by omega), hrr t (Nat.lt_succ_self _), hJi_eq, hT_eq, hEst_eq])]
  have hsplit_t : ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t.1 + 1 ≤ j.1 → r j = none),
        (LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀)ᴴ * F r₀ * LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀ =
      ∑ r₀ ∈ Rlt, (LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀)ᴴ * F r₀ * LAppDerivUVAux.devPrefixRef P.L des (t.1 + 1) r₀ := by
    symm; refine Finset.sum_subset (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj =>
      (Finset.mem_filter.mp hr).2 j (by omega)⟩) fun r₀ hr₀ hnot => ?_
    have hrt : r₀ t ≠ none := fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
      by_cases hjt : j = t; · subst hjt; exact h
      · exact (Finset.mem_filter.mp hr₀).2 j (by have : j.1 ≠ t.1 := fun he => hjt (Fin.ext he); omega)⟩)
    have henv0 : envRegOpRE (R := LC.Ref k) t (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by ext x y; simp [envRegOpRE]
    have hF0 : F r₀ = 0 := Finset.sum_eq_zero fun s _ => by simp [F, hrt, henv0]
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
              by_cases hq' : q = t; · subst hq'; simpa using hj
              · have := congrFun hupd q; simpa [hq'] using this.symm)
            rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hne]), mul_zero]
          · simp [hupd]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hq]
    · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hstep_none, Matrix.conjTranspose_mul]
  have hsame_comm : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute A B → Commute (envRegOpRE (R := LC.Ref k) j A) (envRegOpRE (R := LC.Ref k) j B) :=
    fun j A B hAB => by
      show _ * _ = _ * _; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hrr : r₁ = r₂
      · subst hrr; rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · simp only [if_true, one_mul]
          by_cases hupd : Function.update e₁ j none = Function.update e₂ j none
          · have hside : ∀ (X Y : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                ∑ e', (if Function.update e₁ j none = Function.update e' j none then X (e₁ j) (e' j) else 0) *
                  (if Function.update e' j none = Function.update e₂ j none then Y (e' j) (e₂ j) else 0) =
                (X * Y) (e₁ j) (e₂ j) := fun X Y => by
              rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun l => Function.update e₁ j l))]
              · rw [Finset.sum_image (fun l₁ _ l₂ _ h => by simpa using congrFun h j)]
                refine Finset.sum_congr rfl fun l _ => by simp [Function.update_idem, hupd]
              · intro e' _ hnot
                by_cases h1 : Function.update e₁ j none = Function.update e' j none
                · exfalso; apply hnot; refine Finset.mem_image.2 ⟨e' j, Finset.mem_univ _, funext fun q => ?_⟩
                  by_cases hq : q = j
                  · subst hq; simp
                  · simpa [hq] using congrFun h1 q
                · simp [h1]
            rw [hside A B, hside B A, hAB.eq]
          · rw [Finset.sum_eq_zero fun e' _ => by
                split_ifs with h1 h2
                · exact absurd (h1.trans h2) hupd
                · exact mul_zero _
                · exact zero_mul _
                · exact zero_mul _,
              Finset.sum_eq_zero fun e' _ => by
                split_ifs with h1 h2
                · exact absurd (h1.trans h2) hupd
                · exact mul_zero _
                · exact zero_mul _
                · exact zero_mul _]
        all_goals (first | exact fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [hq, Ne.symm hq] | exact fun h => absurd (Finset.mem_univ _) h)
      · exact (Finset.sum_eq_zero fun ⟨q, _⟩ _ => by by_cases h1 : r₁ = q <;> simp_all).trans
          (Finset.sum_eq_zero fun ⟨q, _⟩ _ => by by_cases h1 : r₁ = q <;> simp_all).symm
  have hdisj_env : ∀ (j₁ j₂ : Fin P.L), j₁ ≠ j₂ → ∀ A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (envRegOpRE (R := LC.Ref k) j₁ A) (envRegOpRE (R := LC.Ref k) j₂ B) :=
    fun j₁ j₂ hne A B => by
      show _ * _ = _ * _; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hrr : r₁ = r₂
      · subst hrr; rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · simp only [if_true, one_mul]
          rw [Finset.sum_eq_single (Function.update e₁ j₁ (e₂ j₁)),
              Finset.sum_eq_single (Function.update e₁ j₂ (e₂ j₂))]
          · have h1 : Function.update e₁ j₁ none = Function.update (Function.update e₁ j₁ (e₂ j₁)) j₁ none := by simp [Function.update_idem]
            have h2 : Function.update e₁ j₂ none = Function.update (Function.update e₁ j₂ (e₂ j₂)) j₂ none := by simp [Function.update_idem]
            simp only [h1, h2, if_true, Function.update_self, Function.update_of_ne hne.symm, Function.update_of_ne hne]
            have hiff : Function.update (Function.update e₁ j₁ (e₂ j₁)) j₂ none = Function.update e₂ j₂ none ↔
                Function.update (Function.update e₁ j₂ (e₂ j₂)) j₁ none = Function.update e₂ j₁ none := by
              constructor <;> intro h <;> funext q <;> by_cases h1' : q = j₁ <;> by_cases h2' : q = j₂
              · subst h1'; subst h2'; exact absurd rfl hne
              · subst h1'; simp
              · subst h2'; simp [hne.symm]
              · simpa [h1', h2'] using congrFun h q
              · subst h1'; subst h2'; exact absurd rfl hne
              · subst h1'; simp [hne]
              · subst h2'; simp
              · simpa [h1', h2'] using congrFun h q
            by_cases hcond : Function.update (Function.update e₁ j₂ (e₂ j₂)) j₁ none = Function.update e₂ j₁ none
            · rw [if_pos (hiff.mpr hcond), if_pos hcond]; ring
            · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]; ring
          · intro e' _ he'; split_ifs with h1 h2
            · exfalso; apply he'; funext q
              by_cases hq1 : q = j₁
              · rw [hq1, Function.update_of_ne hne]
                have ht := congrFun h1 j₁
                rw [Function.update_of_ne hne, Function.update_of_ne hne] at ht; exact ht.symm
              · by_cases hq2 : q = j₂
                · rw [hq2, Function.update_self]
                  have ht := congrFun h2 j₂
                  rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm] at ht; exact ht
                · rw [Function.update_of_ne hq2]
                  have ht := congrFun h1 q
                  rw [Function.update_of_ne hq2, Function.update_of_ne hq2] at ht; exact ht.symm
            all_goals simp
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro e' _ he'; split_ifs with h1 h2
            · exfalso; apply he'; funext q
              by_cases hq1 : q = j₁
              · rw [hq1, Function.update_self]
                have ht := congrFun h2 j₁
                rw [Function.update_of_ne hne, Function.update_of_ne hne] at ht; exact ht
              · by_cases hq2 : q = j₂
                · rw [hq2, Function.update_of_ne hne.symm]
                  have ht := congrFun h1 j₂
                  rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm] at ht; exact ht.symm
                · rw [Function.update_of_ne hq1]
                  have ht := congrFun h1 q
                  rw [Function.update_of_ne hq1, Function.update_of_ne hq1] at ht; exact ht.symm
            all_goals simp
          · intro h; exact absurd (Finset.mem_univ _) h
        all_goals (first | exact fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [hq, Ne.symm hq] | exact fun h => absurd (Finset.mem_univ _) h)
      · exact (Finset.sum_eq_zero fun ⟨q, _⟩ _ => by by_cases h1 : r₁ = q <;> simp_all).trans
          (Finset.sum_eq_zero fun ⟨q, _⟩ _ => by by_cases h1 : r₁ = q <;> simp_all).symm
  have hd_ordProj : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (ordPart c').map (fun x => (x.1, x.2.1)) = (ordPart c).map (fun x => (x.1, x.2.1)) →
      (match ordPart c' with | some _ => (1 : ℂ) | none => 0) = (match ordPart c with | some _ => 1 | none => 0) :=
    fun c' c h => by
      cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
  have hd_ordSign : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (ordPart c').map (fun x => (x.1, x.2.1)) = (ordPart c).map (fun x => (x.1, x.2.1)) →
      (match ordPart c' with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) =
      (match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) :=
    fun c' c h => by
      cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
      exact congrArg LC.flowSign h.2
  have hbf_k : ∀ c' c, (ordPart (k := k) c').map (fun x => (x.1, x.2.1)) = (ordPart (k := k) c).map (fun x => (x.1, x.2.1)) →
      (if (ordPart (k := k) c').isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) =
      (if (ordPart (k := k) c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) :=
    fun c' c h => by cases hc1 : ordPart (k := k) c' <;> cases hc2 : ordPart (k := k) c <;> simp [hc1, hc2] at h ⊢
  have hordProj_diag : ordProj k = Matrix.diagonal (fun c => match ordPart c with | some _ => 1 | none => 0) := by
    ext c' c; simp only [ordProj, Matrix.diagonal_apply]; cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
  have hordSign_diag : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
    ext c' c; simp only [ordSignOp, Matrix.diagonal_apply]; cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
  have hcomm_diag_T : ∀ (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
      (hd : ∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) = (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
        (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) := fun j d hd => by
    have hc := commute_envRegOpRE_diag_bf P des j d hd
    exact hc.1 (.slotIn t) _
  have hK_comm_F : Commute (envRegOpRE (R := LC.Ref k) t (regKraus des none)) (F r₀) := by
    have hK_eq : envRegOpRE (R := LC.Ref k) t (regKraus des none) =
        envRegOpRE t (Matrix.diagonal fun c => if (ordPart c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) := rfl
    have hc := commute_envRegOpRE_diag_bf P des t _ hbf_k
    dsimp only [F]; refine Commute.sum_right _ _ _ fun s hs => ?_
    have hst : s ≠ t := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hs).2.2
    have h1 := hdisj_env t s hst.symm (regKraus des none) (if r₀ s = none then ordProj k else 0)
    have h2 : Commute (envRegOpRE (R := LC.Ref k) t (regKraus des none))
        (envRegOpRE (R := LC.Ref k) t (if r₀ t = none then ordProj k else 0)) :=
      hsame_comm t _ _ (regKraus_none_commute_of_ord des _ fun c' c h => by
        rw [hrt_none, if_pos rfl] at h; simp only [ordProj, Matrix.diagonal_apply] at h
        by_cases he : c' = c <;> simp_all)
    have h3 := hdisj_env t s hst.symm (regKraus des none) (ordSignOp k)
    have h4 : Commute (envRegOpRE (R := LC.Ref k) t (regKraus des none))
        (envRegOpRE (R := LC.Ref k) t (ordSignOp k)) :=
      hsame_comm t _ _ (regKraus_none_commute_of_ord des _ fun c' c h => by
        simp only [ordSignOp, Matrix.diagonal_apply] at h
        by_cases he : c' = c <;> simp_all)
    have h5 := hc.2.1 a s r₀
    have h6 := hcomm_diag_T t _ hbf_k
    have h7 := hc.2.2.1 a s t hst r₀
    exact ((((((h1.mul_right h2).mul_right h3).mul_right h4).mul_right h5).mul_right h6).mul_right h7).smul_right _ |>.smul_right _
  have hK2 : (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
      envRegOpRE (R := LC.Ref k) t (ordProj k) *
      envRegOpRE (R := LC.Ref k) t (regKraus des none) = (2 : ℂ)⁻¹ • envRegOpRE (R := LC.Ref k) t (ordProj k) := by
    have hmul_e : ∀ A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        envRegOpRE (L := P.L) (R := LC.Ref k) t A * envRegOpRE (L := P.L) (R := LC.Ref k) t B =
          envRegOpRE (L := P.L) (R := LC.Ref k) t (A * B) := fun A B => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp only [if_true, one_mul]; by_cases hr : r₁ = r₂
        · subst hr; simp only [if_true, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun c => Function.update e₁ t c))]
          · rw [Finset.sum_image (fun c₁ _ c₂ _ h => by simpa using congrFun h t)]
            by_cases hu : Function.update e₁ t none = Function.update e₂ t none
            · rw [if_pos hu]; refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Function.update_self, Function.update_idem, hu, and_self, if_true]
            · rw [if_neg hu]; refine Finset.sum_eq_zero fun c _ => ?_
              simp only [Function.update_idem, hu, if_false, mul_zero]
          · intro e' _ hnot
            have hne : Function.update e₁ t none ≠ Function.update e' t none := fun he =>
              hnot (Finset.mem_image.2 ⟨e' t, Finset.mem_univ _, funext fun q => by
                by_cases hq : q = t
                · subst hq; simp
                · have := congrFun he q; rw [Function.update_of_ne hq, Function.update_of_ne hq] at this; simpa [hq] using this⟩)
            simp [hne]
        · simp [hr]
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hconj_e : ∀ A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        (envRegOpRE (L := P.L) (R := LC.Ref k) t A)ᴴ = envRegOpRE (L := P.L) (R := LC.Ref k) t Aᴴ := fun A => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.conjTranspose_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hu : Function.update e₁ t none = Function.update e₂ t none
        · simp only [if_pos hu, if_pos hu.symm, if_true, one_mul, map_one]
        · simp [hu, Ne.symm hu]
      · simp [hr, Ne.symm hr]
    have hsmul_e : ∀ (c : ℂ) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        c • envRegOpRE (L := P.L) (R := LC.Ref k) t A = envRegOpRE (L := P.L) (R := LC.Ref k) t (c • A) := fun c A => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩; simp only [Matrix.smul_apply, smul_eq_mul, envRegOpRE, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply]; split_ifs <;> ring
    rw [hconj_e, hmul_e, hmul_e, regKraus_none_conjTranspose_mul_ordProj_mul des, ← hsmul_e]
  have hmid_eq : (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ * F r₀ *
        envRegOpRE (R := LC.Ref k) t (regKraus des none) =
      (4 ^ k : ℂ)⁻¹ • (envRegOpRE (R := LC.Ref k) t (ordProj k) *
        envRegOpRE (R := LC.Ref k) t (ordSignOp k) *
        transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
          (2 : ℂ) • (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
            envRegOpRE (R := LC.Ref k) s (ordProj k) *
            Ji ℛ des P.pattern a s r₀ .ref *
            EstSample ℛ des P.pattern a s t r₀)) := by
    rw [Matrix.mul_assoc, ← hK_comm_F.eq, ← Matrix.mul_assoc]
    have hK_mul_F : (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
          envRegOpRE (R := LC.Ref k) t (regKraus des none) * F r₀ = (2 : ℂ)⁻¹ • F r₀ := by
      dsimp only [F]; rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hst : s ≠ t := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hs).2.2
      rw [Matrix.mul_smul, Matrix.mul_smul, smul_comm (2 : ℂ)⁻¹, smul_comm (2 : ℂ)⁻¹]
      refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (congrArg ((4 : ℂ) • ·) ?_)
      have hK_comm_os : Commute ((envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
            envRegOpRE (R := LC.Ref k) t (regKraus des none))
          (envRegOpRE (R := LC.Ref k) s (if r₀ s = none then ordProj k else 0)) := by
        have hconj_t : (envRegOpRE (L := P.L) (R := LC.Ref k) t (regKraus des none))ᴴ =
            envRegOpRE (L := P.L) (R := LC.Ref k) t (regKraus des none)ᴴ := by
          ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
          simp only [Matrix.conjTranspose_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
          by_cases hr : r₁ = r₂
          · subst hr
            by_cases hu : Function.update e₁ t none = Function.update e₂ t none
            · simp only [if_pos hu, if_pos hu.symm, if_true, one_mul, map_one]
            · simp [hu, Ne.symm hu]
          · simp [hr, Ne.symm hr]
        rw [hconj_t]
        exact Commute.mul_left (hdisj_env t s hst.symm _ _) (hdisj_env t s hst.symm _ _)
      have hK_ord : ((envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ *
            envRegOpRE (R := LC.Ref k) t (regKraus des none)) *
          envRegOpRE (R := LC.Ref k) t (if r₀ t = none then ordProj k else 0) =
        (2 : ℂ)⁻¹ • envRegOpRE (R := LC.Ref k) t (ordProj k) := by
        rw [if_pos hrt_none, ← hK2]
        have hK_comm_o : Commute (envRegOpRE (R := LC.Ref k) t (regKraus des none))
            (envRegOpRE (R := LC.Ref k) t (ordProj k)) :=
          hsame_comm t _ _ (regKraus_none_commute_of_ord des _ fun c' c h => by
            simp only [ordProj, Matrix.diagonal_apply] at h; by_cases he : c' = c <;> simp_all)
        rw [Matrix.mul_assoc, hK_comm_o.eq, ← Matrix.mul_assoc]
      set K2 := (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ * envRegOpRE (R := LC.Ref k) t (regKraus des none)
      set Ps := envRegOpRE (R := LC.Ref k) s (if r₀ s = none then ordProj k else 0)
      set Pt := envRegOpRE (R := LC.Ref k) t (if r₀ t = none then ordProj k else 0)
      set Zs := envRegOpRE (R := LC.Ref k) s (ordSignOp k)
      set Zt := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
      set Js := Ji ℛ des P.pattern a s r₀ .ref
      set Tt := transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ
      set Est := EstSample ℛ des P.pattern a s t r₀
      have hreord : ∀ (a b c d e f g x : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
          Commute a b → a * c = x →
          a * (b * c * d * e * f * g) = b * x * d * e * f * g := by
        intro a b c d e f g x hab hac
        rw [← hac, ← Matrix.mul_assoc a (b * c * d * e * f) g,
          ← Matrix.mul_assoc a (b * c * d * e) f,
          ← Matrix.mul_assoc a (b * c * d) e,
          ← Matrix.mul_assoc a (b * c) d,
          ← Matrix.mul_assoc a b c, hab.eq,
          Matrix.mul_assoc b a c]
      have hK_mul_step := hreord K2 Ps Pt Zs Zt Js (Tt * Est)
        ((2 : ℂ)⁻¹ • envRegOpRE (R := LC.Ref k) t (ordProj k)) hK_comm_os hK_ord
      rw [show K2 * (Ps * Pt * Zs * Zt * Js * Tt * Est) =
          K2 * (Ps * Pt * Zs * Zt * Js * (Tt * Est)) by rw [Matrix.mul_assoc (Ps * Pt * Zs * Zt * Js)],
        hK_mul_step, ← Matrix.mul_assoc (Ps * _ * Zs * Zt * Js) Tt Est]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      dsimp only [Pt]; rw [if_pos hrt_none]
    rw [hK_mul_F]; dsimp only [F]
    have hsub : (Finset.univ.filter fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none) ⊆
        (Finset.univ.filter fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t) := fun s hs => by
      have hmem := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, Fin.lt_def.mpr hmem.2.1⟩
    rw [Finset.smul_sum, Matrix.mul_sum, Finset.smul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hrs : r₀ s = none := (Finset.mem_filter.mp hs).2.2.2
      have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
      rw [if_pos hrs, if_pos hrt_none, smul_smul, smul_smul,
        show (2 : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹ * 4 = (4 ^ k : ℂ)⁻¹ * 2 by ring]
      rw [Matrix.mul_smul, ← smul_smul]; congr 1
      have hPt_Ps := hdisj_env t s hst.symm (ordProj k) (ordProj k)
      have hPt_Zs := hdisj_env t s hst.symm (ordProj k) (ordSignOp k)
      have hZt_Ps := hdisj_env t s hst.symm (ordSignOp k) (ordProj k)
      have hZt_Zs := hdisj_env t s hst.symm (ordSignOp k) (ordSignOp k)
      have hPs_Zs := hsame_comm s (ordProj k) (ordSignOp k) (by rw [hordProj_diag, hordSign_diag]; show _ * _ = _ * _; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext c; ring)
      have hT_Ps : Commute (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) (envRegOpRE (R := LC.Ref k) s (ordProj k)) := by
        rw [hordProj_diag]; exact (hcomm_diag_T s _ hd_ordProj).symm
      have hT_Zs : Commute (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) (envRegOpRE (R := LC.Ref k) s (ordSignOp k)) := by
        rw [hordSign_diag]; exact (hcomm_diag_T s _ hd_ordSign).symm
      have hJi_T : Commute (Ji ℛ des P.pattern a s r₀ .ref) (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) := by
        -- The sampled input map acts on the current slot only.
        rw [Ji_eq_pauli_sum ℛ des P.pattern a s r₀ (by simp)]
        have hS_c : ∀ q : TC.Addr P.L, q = .ref ∨ q = .slotIn s → ∀ Q : CMatrix (TC.Dat k),
            Commute (ℛ.op1 q Q) (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) := fun q hq Q => by
          have hq_not_t : q ≠ .slotIn t := by rcases hq with rfl | rfl; simp; simp [hst]
          exact ℛ.op1_commute hq_not_t Q _
        have hJi_comm_T : ∀ {X : Type} [Fintype X] [DecidableEq X]
            (Sidx : Finset (LC.PIdx k)) (c : ℂ) (A : CMatrix X)
            (f g : LC.PIdx k → CMatrix X),
            (∀ Q ∈ Sidx, A * f Q = f Q * A) → (∀ Q ∈ Sidx, A * g Q = g Q * A) →
            (c • ∑ Q ∈ Sidx, f Q * g Q) * A = A * (c • ∑ Q ∈ Sidx, f Q * g Q) := fun Sidx c A f g hf hg => by
          rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Matrix.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun Q hQ => ?_
          rw [Matrix.mul_assoc, ← hg Q hQ, ← Matrix.mul_assoc, ← hf Q hQ, Matrix.mul_assoc]
        exact hJi_comm_T (Finset.univ.erase (0 : LC.PIdx k)) ((4 ^ k : ℂ)⁻¹)
          (transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ)
          (fun Q => ℛ.op1 .ref (LC.pauli Q))
          (fun Q => ℛ.op1 (.slotIn s) (Ui des P.pattern a s r₀ (LC.pauli Q)ᵀ))
          (fun Q _ => (hS_c .ref (Or.inl rfl) (LC.pauli Q)).symm.eq)
          (fun Q _ => (hS_c (.slotIn s) (Or.inr rfl) (Ui des P.pattern a s r₀ (LC.pauli Q)ᵀ)).symm.eq)
      set Ps := envRegOpRE (R := LC.Ref k) s (ordProj k)
      set Zs := envRegOpRE (R := LC.Ref k) s (ordSignOp k)
      set Pt := envRegOpRE (R := LC.Ref k) t (ordProj k)
      set Zt := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
      set Js := Ji ℛ des P.pattern a s r₀ .ref
      set Tt := transURef P rL hrL des θ_val t r₀ (LC.pauli H)ᵀ
      set Est := EstSample ℛ des P.pattern a s t r₀
      have hreord2 : ∀ (a b c d e f g : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
          Commute b a → Commute d c → Commute e f → Commute d a → Commute f c → Commute f a →
          a * b * c * d * e * f * g = b * d * f * (a * c * e * g) := by
        intro a b c d e f g hba hdc hef hda hfc hfa
        calc a * b * c * d * e * f * g
            = b * a * c * d * e * f * g := by rw [hba.eq.symm]
          _ = b * (a * c * d) * e * f * g := by simp only [Matrix.mul_assoc]
          _ = b * (a * d * c) * e * f * g := by rw [Matrix.mul_assoc a c d, hdc.eq.symm, ← Matrix.mul_assoc a d c]
          _ = b * (d * a * c) * e * f * g := by rw [hda.eq.symm]
          _ = b * d * (a * c) * (e * f) * g := by simp only [Matrix.mul_assoc]
          _ = b * d * (a * c) * (f * e) * g := by rw [hef.eq]
          _ = b * d * (a * (c * f)) * e * g := by simp only [Matrix.mul_assoc]
          _ = b * d * (a * (f * c)) * e * g := by rw [hfc.eq.symm]
          _ = b * d * (a * f * c) * e * g := by simp only [Matrix.mul_assoc]
          _ = b * d * (f * a * c) * e * g := by rw [hfa.eq.symm]
          _ = b * d * f * (a * c * e * g) := by simp only [Matrix.mul_assoc]
      exact congrArg ((2 : ℂ) • ·) ((hreord2 Ps Pt Zs Zt Js Tt Est hPt_Ps hZt_Zs hJi_T hZt_Ps hT_Zs hT_Ps).trans (by rw [hPs_Zs.eq]))
    · intro s hs hnot
      have hrs : r₀ s ≠ none := fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp hs).2.2, h⟩)
      have henv0 : envRegOpRE (R := LC.Ref k) s (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by ext x y; simp [envRegOpRE]
      rw [if_neg hrs, henv0]; simp
  calc (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ * (envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ * F r₀ *
          (envRegOpRE (R := LC.Ref k) t (regKraus des none) * LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)
      = (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
          ((envRegOpRE (R := LC.Ref k) t (regKraus des none))ᴴ * F r₀ *
            envRegOpRE (R := LC.Ref k) t (regKraus des none)) * LAppDerivUVAux.devPrefixRef P.L des t.1 r₀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid_eq]

private theorem transURef_preserves_pred {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (θ_val : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des) (M : CMatrix (TC.Dat k))
    (Q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → Prop) [DecidablePred Q]
    (hop1 : ∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) p₁ p₂,
      (uvRefEnvRegs P.L k).op1 a A p₁ p₂ ≠ 0 → (Q p₁ ↔ Q p₂)) :
    ∀ p₁ p₂, transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r₀ M p₁ p₂ ≠ 0 →
      (Q p₁ ↔ Q p₂) := by
  exact hop1 (.slotIn t) (Ui des P.pattern θ_val t r₀ M)

private theorem commute_diag_bf_transURef {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (hd : ∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
        (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c)
    (θ_val : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r₀ M) := by
  let ℛ := uvRefEnvRegs P.L k
  let Dj := envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)
  have hop1 : ∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)), Commute Dj (ℛ.op1 a A) := fun a A => by
    have hD : Dj = Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Dj, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases h : (r₁, e₁) = (r₂, e₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · rw [if_neg h]; split_ifs with h1 h2 h3
        · exfalso; exact h (Prod.ext h1 (funext fun q => by
            by_cases hq : q = j
            · subst hq; exact h3
            · simpa [hq] using congrFun h2 q))
        all_goals simp
    show Dj * ℛ.op1 a A = ℛ.op1 a A * Dj; ext p₁ p₂
    rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : ℛ.op1 a A p₁ p₂ = 0; · simp [h0]
    · rw [mul_comm]; congr 1
      have hlink : (ℛ.lens a).link p₁ p₂ ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
      cases hg1 : (ℛ.lens a).get p₁ <;> cases hg2 : (ℛ.lens a).get p₂ <;> simp [TC.Lens.link, hg1, hg2] at hlink
      have hset := congrFun (congrArg Prod.snd hlink) j
      cases a with
      | out => change p₁.2 j = p₂.2 j at hset; rw [hset]
      | ref => change p₁.2 j = p₂.2 j at hset; rw [hset]
      | slotIn s =>
        by_cases hjs : j = s
        · subst hjs; simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotInLens, Function.update_self] at hset
          rw [← hset]; exact hd _ _ (by
            cases hc : p₁.2 j with
            | none => rfl
            | some l => cases l with
              | inl a => cases a <;> rfl
              | inr b => cases b <;> rfl)
        · simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotInLens, Function.update_of_ne hjs] at hset; rw [hset]
      | slotOut s =>
        by_cases hjs : j = s
        · subst hjs; simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotOutLens, Function.update_self] at hset
          rw [← hset]; exact hd _ _ (by
            cases hc : p₁.2 j with
            | none => rfl
            | some l => cases l with
              | inl a => cases a <;> rfl
              | inr b => cases b <;> rfl)
        · simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotOutLens, Function.update_of_ne hjs] at hset; rw [hset]
  exact hop1 (.slotIn t) _

private def transURef_linear {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (θ_val : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des) :
    CMatrix (TC.Dat k) →ₗ[ℂ]
      CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  { toFun := fun M => transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r₀ M
    map_add' := fun M₁ M₂ => by
      simp only [transURef, Ui, calibU, Matrix.mul_add, Matrix.add_mul, smul_add, TC.Regs.op1_add]
    map_smul' := fun c M => by
      simp only [transURef, Ui, calibU, Matrix.mul_smul, Matrix.smul_mul, TC.Regs.op1_smul,
        RingHom.id_apply]
      exact smul_comm _ _ _ }

private theorem integrable_inner_setThetaV (k : ℕ) (h₀ : Fin 2)
    (F : LC.Theta2 k → ℝ) (hF : Continuous F) :
    Integrable (fun θ => ∫ U, F (setThetaV θ h₀ U) ∂QIT.unitaryHaarMeasure (a := LC.Bits k))
      (LC.haar2 k) := by
  let μU : Measure (LC.U (LC.Bits k)) := QIT.unitaryHaarMeasure (a := LC.Bits k)
  have hcont_inner : Continuous (fun θ : LC.Theta2 k => ∫ U, F (setThetaV θ h₀ U) ∂μU) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro θ
      refine (hF.comp ?_).aestronglyMeasurable
      change Continuous (fun U : LC.U (LC.Bits k) => (θ.1, (if h₀ = 0 then (U, θ.2.1.2) else (θ.2.1.1, U), θ.2.2)))
      split_ifs <;> fun_prop
    · intro θ; exact Filter.Eventually.of_forall fun U => hC _ (Set.mem_univ _)
    · exact Filter.Eventually.of_forall fun U => hF.comp (by
        change Continuous (fun θ : LC.Theta2 k => (θ.1, (if h₀ = 0 then (U, θ.2.1.2) else (θ.2.1.1, U), θ.2.2)))
        split_ifs <;> fun_prop)
  exact hcont_inner.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 3600000 in
private theorem derivV_lt_sq_le_aux (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω, ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 24 / cs.lam * (HP.β * HP.b ^ 2) := by
  let θ_val : ℝ := HP.a
  let rL := uvRefDataLens k
  let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
  let ℛ := uvRefEnvRegs P.L k
  let ψ := LC.basisInput S false
  let Bset : Finset (Fin P.L) := Finset.univ.filter fun t : Fin P.L => P.pattern t = true
  let Rlt (t : Fin P.L) : Finset (SampleSeq P.L des) :=
    Finset.univ.filter fun r : SampleSeq P.L des => ∀ j : Fin P.L, t.1 ≤ j.1 → r j = none
  have hL_le : P.L ≤ 2 * HP.m := by
    have hℓ_le_m : HP.ℓ ≤ HP.m := by
      have h1 : (HP.ℓ : ℝ) ≤ (HP.m : ℝ) := by
        rw [HP.hℓ, HP.hm]; exact mul_le_mul_of_nonneg_right HP.β_le_b (by positivity)
      exact_mod_cast h1
    have hsum : P.countA + P.countB = P.L := by
      have h1 : (Finset.univ.filter fun j : Fin P.L => P.pattern j = false).card +
          (Finset.univ.filter fun j : Fin P.L => P.pattern j = true).card = Fintype.card (Fin P.L) := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext j; simp
        · rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
      simpa [TC.Protocol.countA, TC.Protocol.countB] using h1
    have := hc.countA_le; have := hc.countB_le; omega
  have hcard_dat : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
  have hcard_sq : (Fintype.card (TC.Dat k)) ^ 2 = 4 ^ k := by
    rw [hcard_dat, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hm_sq : (Fintype.card (TC.Dat k)) ^ 2 ≤ HP.ℓ := by
    have h1 : ((Fintype.card (TC.Dat k)) : ℝ) ^ 2 ≤ (HP.ℓ : ℝ) := by
      rw [show ((Fintype.card (TC.Dat k)) : ℝ) ^ 2 = (((Fintype.card (TC.Dat k)) ^ 2 : ℕ) : ℝ) by push_cast; rfl,
        hcard_sq, HP.hℓ]
      push_cast; exact le_mul_of_one_le_left (by positivity) HP.one_le_β
    exact_mod_cast h1
  let slots (θ : LC.Theta2 k) := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
  let Pt (t : Fin P.L) := envRegOpRE (R := LC.Ref k) t (ordProj k)
  let Zt (t : Fin P.L) := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
  let Ot (t : Fin P.L) := envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)
  let Tref (t : Fin P.L) (r₀ : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :=
    transURef P rL hrL des θ_val t r₀ M
  let Fproj (t : Fin P.L) (r₀ : SampleSeq P.L des) :
      CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
      (2 : ℂ) • (envRegOpRE (R := LC.Ref k) s (ordSignOp k) *
        envRegOpRE (R := LC.Ref k) s (ordProj k) *
        Ji ℛ des P.pattern HP.a s r₀ .ref *
        EstSample ℛ des P.pattern HP.a s t r₀)
  let f_h (h₀ : Fin 2) (θ : LC.Theta2 k) :
      LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    ∑ t ∈ Bset, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      LC.lift P (derivBV P des HP.a θ_val H t) *ᵥ
        (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ
            prefDerivV P S p h₀ H θ ψ t.1))
  let x_vec (h₀ : Fin 2) (θ : LC.Theta2 k) (t : Fin P.L) (r₀ : SampleSeq P.L des) :
      LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      (4 ^ k : ℂ)⁻¹ • (liftRunRE P (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) *ᵥ
        (slots θ t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θ ψ t.1)))
  have hslot_iso : ∀ θ (j : Fin P.L),
      (slots θ j)ᴴ * slots θ j = LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j := fun θ j => by
    have hbox : ∀ x₁ x₂ : Fin D,
        ∑ y : Fin D, ∑ l : LC.Lab2 k ⊕ LC.Lab2 k,
          star (P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j l y x₁) *
            P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j l y x₂ =
          if x₁ = x₂ then 1 else 0 := fun x₁ x₂ => by
      rw [Finset.sum_comm, Fintype.sum_sum_type]
      cases hpj : P.pattern j
      · have hB0 : ∀ b : LC.Lab2 k, ∑ y : Fin D,
            star (P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j (.inr b) y x₁) *
              P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j (.inr b) y x₂ = 0 :=
          fun b => Finset.sum_eq_zero fun y _ => by simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpj]
        simp_rw [hB0, Finset.sum_const_zero, add_zero]
        have hA := congrFun (congrFun (LC.boxA2_iso S hp (τ := 0) (by norm_num) 0 0 θ) x₁) x₂
        rw [Finset.sum_comm]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
          TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpj, TC.krausOf_apply] using hA
      · have hA0 : ∀ a : LC.Lab2 k, ∑ y : Fin D,
            star (P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j (.inl a) y x₁) *
              P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j (.inl a) y x₂ = 0 :=
          fun a => Finset.sum_eq_zero fun y _ => by simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpj]
        simp_rw [hA0, Finset.sum_const_zero, zero_add]
        have hB := congrFun (congrFun (LC.boxB2_iso S θ) x₁) x₂
        rw [Finset.sum_comm]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
          TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpj, TC.krausOf_apply] using hB
    ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
    rw [Matrix.mul_apply, LC.blankProj, Matrix.diagonal_apply]
    by_cases hmrk : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂ ∧ κ₁ j = none
    · rcases hmrk with ⟨rfl, rfl, rfl, hb⟩
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun p : Fin D × (LC.Lab2 k ⊕ LC.Lab2 k) => ((p.1, m₁), r₁, Function.update κ₁ j (some p.2))))]
      · rw [Finset.sum_image (by
          rintro ⟨y₁, l₁⟩ _ ⟨y₂, l₂⟩ _ h
          exact Prod.ext (congrArg (fun z => z.1.1) h)
            (Option.some.inj (by simpa using congrFun (congrArg (fun z => z.2.2) h) j)))]
        simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, slots, LC.slotOp_apply,
          Function.update_self, Function.update_idem, Option.elim_some, and_self, if_true,
          show Function.update κ₁ j none = κ₁ from Function.update_eq_self_iff.mpr hb.symm]
        simpa [Prod.mk.injEq, hb] using hbox x₁ x₂
      · intro ⟨⟨y, m'⟩, r', κ'⟩ _ hnot
        simp only [Matrix.conjTranspose_apply, slots, LC.slotOp_apply]
        by_cases hcond : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁
        · cases hl' : κ' j with
          | none => simp [hl']
          | some l' =>
            exfalso; apply hnot
            refine Finset.mem_image.2 ⟨(y, l'), Finset.mem_univ _,
              Prod.ext (Prod.ext rfl hcond.1.symm) (Prod.ext hcond.2.1.symm (funext fun q =>
                if hq : q = j then by subst hq; simp [hl'] else by simpa [hq] using (congrFun hcond.2.2 q).symm))⟩
        · simp [hcond]
    · have hrhs : (if ((x₁, m₁), r₁, κ₁) = ((x₂, m₂), r₂, κ₂) then if κ₁ j = none then (1 : ℂ) else 0 else 0) = 0 := by
        split_ifs with he hb
        · rcases Prod.mk.inj he with ⟨hx, hrk⟩
          exact absurd ⟨(Prod.mk.inj hx).2, (Prod.mk.inj hrk).1, (Prod.mk.inj hrk).2, hb⟩ hmrk
        · rfl
        · rfl
      rw [hrhs]
      refine Finset.sum_eq_zero fun ⟨⟨y, m'⟩, r', κ'⟩ _ => ?_
      simp only [Matrix.conjTranspose_apply, slots, LC.slotOp_apply]
      by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁
      · by_cases h2 : m' = m₂ ∧ r' = r₂ ∧ Function.update κ' j none = κ₂
        · exact absurd ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2,
            by simpa using (congrFun h1.2.2 j).symm⟩ hmrk
        · simp [h2]
      · simp [h1]
  have hsupp_M_of : ∀ (t : Fin P.L) (r₀ : SampleSeq P.L des) (M : CMatrix (TC.Dat k)),
      SuppLERE t.1 (Pt t * Zt t * Tref t r₀ M * Fproj t r₀) := fun t r₀ M =>
    suppLERE_mul (suppLERE_mul (suppLERE_mul
      (suppLERE_envRegOpRE_le t.1 t le_rfl _) (suppLERE_envRegOpRE_le t.1 t le_rfl _))
      (suppLE_transURef P rL hrL des θ_val t r₀ M))
      (suppLERE_sum _ fun s hs => by
        have hsp := (Finset.mem_filter.mp hs).2
        have hst : s ≠ t := ne_of_lt hsp.2.1
        exact suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
          (suppLERE_envRegOpRE_le t.1 s (by omega) _) (suppLERE_envRegOpRE_le t.1 s (by omega) _))
          (by rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inl rfl⟩) _))))
          (by rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hst r₀]
              exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
                suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inr rfl⟩) _)
                  (suppLERE_op1_le P rL hrL (Or.inr ⟨t, by omega, Or.inr rfl⟩) _)))))
  have hFproj_side : ∀ (t : Fin P.L) (r₀ : SampleSeq P.L des) p₁ p₂,
      Fproj t r₀ p₁ p₂ ≠ 0 → (envSideOnly P p₁.2 ↔ envSideOnly P p₂.2) := fun t r₀ p₁ p₂ hne => by
    obtain ⟨s, hs, hns⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Fproj, Matrix.sum_apply] using hne)
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    simp only [Matrix.smul_apply, smul_eq_mul] at hns
    obtain ⟨p3, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using right_ne_zero_of_mul hns)
    obtain ⟨p4, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h3)
    obtain ⟨p5, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h4)
    have hEst : envSideOnly P p3.2 ↔ envSideOnly P p₂.2 := by
      have he0 := right_ne_zero_of_mul h3
      rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hst r₀] at he0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at he0
      obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he0)
      obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hQ)
      exact (op1_preserves_envSide_iff P (.slotOut s) _ _ _ (left_ne_zero_of_mul hm)).trans
        (op1_preserves_envSide_iff P (.slotOut t) _ _ _ (right_ne_zero_of_mul hm))
    have hJi : envSideOnly P p4.2 ↔ envSideOnly P p3.2 := by
      have hj0 := right_ne_zero_of_mul h4
      rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)] at hj0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at hj0
      obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj0)
      obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hQ)
      exact (op1_preserves_envSide_iff P .ref _ _ _ (left_ne_zero_of_mul hm)).trans
        (op1_preserves_envSide_iff P (.slotIn s) _ _ _ (right_ne_zero_of_mul hm))
    have hd1 : p5.2 = p4.2 := by
      have h' := right_ne_zero_of_mul h5
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ordProj, Matrix.diagonal_apply] at h'
      by_cases he : p5.2 = p4.2
      · exact he
      · exfalso; apply h'
        by_cases hrr : p5.1 = p4.1
        · by_cases hup : Function.update p5.2 s none = Function.update p4.2 s none
          · have hns : p5.2 s ≠ p4.2 s := fun hs => he (funext fun q =>
                if hq : q = s then hq ▸ hs else by simpa [hq] using congrFun hup q)
            simp [hrr, hup, hns]
          · simp [hrr, hup]
        · simp [hrr]
    have hd2 : p₁.2 = p5.2 := by
      have h' := left_ne_zero_of_mul h5
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ordSignOp, Matrix.diagonal_apply] at h'
      by_cases he : p₁.2 = p5.2
      · exact he
      · exfalso; apply h'
        by_cases hrr : p₁.1 = p5.1
        · by_cases hup : Function.update p₁.2 s none = Function.update p5.2 s none
          · have hns : p₁.2 s ≠ p5.2 s := fun hs => he (funext fun q =>
                if hq : q = s then hq ▸ hs else by simpa [hq] using congrFun hup q)
            simp [hrr, hup, hns]
          · simp [hrr, hup]
        · simp [hrr]
    rw [hd2, hd1]; exact hJi.trans hEst
  have hFproj_isOrdB : ∀ (t : Fin P.L) (r₀ : SampleSeq P.L des) p₁ p₂,
      Fproj t r₀ p₁ p₂ ≠ 0 → (isOrdB t p₁.2 ↔ isOrdB t p₂.2) := fun t r₀ p₁ p₂ hne => by
    obtain ⟨s, hs, hns⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Fproj, Matrix.sum_apply] using hne)
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    simp only [Matrix.smul_apply, smul_eq_mul] at hns
    obtain ⟨p3, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using right_ne_zero_of_mul hns)
    obtain ⟨p4, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h3)
    obtain ⟨p5, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h4)
    have hEst : isOrdB t p3.2 ↔ isOrdB t p₂.2 := by
      have he0 := right_ne_zero_of_mul h3
      rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hst r₀] at he0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at he0
      obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he0)
      obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hQ)
      exact (op1_preserves_isOrdB_iff t (.slotOut s) (by simp) _ _ _ (left_ne_zero_of_mul hm)).trans
        (op1_preserves_isOrdB_iff t (.slotOut t) (by simp) _ _ _ (right_ne_zero_of_mul hm))
    have hJi : isOrdB t p4.2 ↔ isOrdB t p3.2 := by
      have hj0 := right_ne_zero_of_mul h4
      rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp)] at hj0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at hj0
      obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj0)
      obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hQ)
      exact (op1_preserves_isOrdB_iff t .ref (by simp) _ _ _ (left_ne_zero_of_mul hm)).trans
        (op1_preserves_isOrdB_iff t (.slotIn s) (by simp) _ _ _ (right_ne_zero_of_mul hm))
    have hd1 : p5.2 = p4.2 := by
      have h' := right_ne_zero_of_mul h5
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ordProj, Matrix.diagonal_apply] at h'
      by_cases he : p5.2 = p4.2
      · exact he
      · exfalso; apply h'
        by_cases hrr : p5.1 = p4.1
        · by_cases hup : Function.update p5.2 s none = Function.update p4.2 s none
          · have hns : p5.2 s ≠ p4.2 s := fun hs => he (funext fun q =>
                if hq : q = s then hq ▸ hs else by simpa [hq] using congrFun hup q)
            simp [hrr, hup, hns]
          · simp [hrr, hup]
        · simp [hrr]
    have hd2 : p₁.2 = p5.2 := by
      have h' := left_ne_zero_of_mul h5
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ordSignOp, Matrix.diagonal_apply] at h'
      by_cases he : p₁.2 = p5.2
      · exact he
      · exfalso; apply h'
        by_cases hrr : p₁.1 = p5.1
        · by_cases hup : Function.update p₁.2 s none = Function.update p5.2 s none
          · have hns : p₁.2 s ≠ p5.2 s := fun hs => he (funext fun q =>
                if hq : q = s then hq ▸ hs else by simpa [hq] using congrFun hup q)
            simp [hrr, hup, hns]
          · simp [hrr, hup]
        · simp [hrr]
    rw [hd2, hd1]; exact hJi.trans hEst
  -- Step 1: split `derivDV_lt = f_h 0 + f_h 1`.
  have hsplit_h : ∀ θ, derivDV_lt P S des HP.a θ_val p θ = f_h 0 θ + f_h 1 θ := fun θ => by
    have hsum_t : derivDV_lt P S des HP.a θ_val p θ =
        ∑ t ∈ Bset, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBV P des HP.a θ_val H t) *ᵥ
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1),
              LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i)) ψ := by
      unfold derivDV_lt
      calc ∑ t : Fin P.L, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1),
              ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), _
          = ∑ t : Fin P.L, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t : Fin P.L, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              LC.lift P (derivBV P des HP.a θ_val H t) *ᵥ
                ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Matrix.mulVec_sum _ _ _).symm
        _ = ∑ t ∈ Bset, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              LC.lift P (derivBV P des HP.a θ_val H t) *ᵥ
                ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1),
                  LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i)) ψ := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
            have hA : P.pattern t = false := by
              simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              cases h : P.pattern t
              · rfl
              · exact absurd h ht
            refine Finset.sum_eq_zero fun H _ => ?_
            have h0 : derivBV P des HP.a θ_val H t = 0 := by unfold derivBV; simp [hA]
            have hl0 : LC.lift P (0 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
              ext a b; simp [LC.lift, Matrix.kroneckerMap_apply]
            rw [h0, hl0, Matrix.zero_mulVec]
    rw [hsum_t]
    have hpref_run : ∀ (t : Fin P.L) (H : LC.PIdx k) (h₀ : Fin 2),
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1),
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v_h S h₀ H θ) i)) ψ =
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ prefDerivV P S p h₀ H θ ψ t.1) := fun t H h₀ => by
      rw [prefDerivV_eq_sum P S p h₀ H θ ψ t.1 t.2.le, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i.1 < t.1 := (Finset.mem_filter.mp hi).2
      rw [runWith_insAt_eq_propagate]; congr 1
      have hpa := prop_add_eq P (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)) (i.1 + 1) (t.1 - (i.1 + 1)) (P.L - t.1)
      rw [show (i.1 + 1) + (t.1 - (i.1 + 1)) = t.1 by omega,
          show (t.1 - (i.1 + 1)) + (P.L - t.1) = P.L - (i.1 + 1) by omega] at hpa
      rw [← hpa]; simp only [slots, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hsplit_slot : ∀ (i : Fin P.L) (H : LC.PIdx k),
        LC.slotOp P (LC.Ref k) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (derivDVB_v S H θ) i =
          LC.slotOp P (LC.Ref k) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (derivDVB_v_h S 0 H θ) i +
          LC.slotOp P (LC.Ref k) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (derivDVB_v_h S 1 H θ) i := fun i H => by
      classical
      ext ω' ω; simp only [LC.slotOp_apply, Matrix.add_apply]
      split_ifs with hc
      · cases hωi : ω'.2.2 i with
        | none => simp [hωi]
        | some l => cases l with
          | inl _ => cases hi : P.pattern i <;> simp [hωi, TC.Protocol.slotKraus, TC.Protocol.boxKraus, hi]
          | inr b => cases hi : P.pattern i <;> simp [hωi, TC.Protocol.slotKraus, TC.Protocol.boxKraus, hi,
              TC.krausOf_apply, derivDVB_v_eq_sum, Matrix.sum_apply, Fin.sum_univ_two]
      · simp
    have hterm_eq : ∀ (t : Fin P.L) (H : LC.PIdx k),
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t.1),
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i)) ψ =
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ prefDerivV P S p 0 H θ ψ t.1) +
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ prefDerivV P S p 1 H θ ψ t.1) := fun t H => by
      rw [← hpref_run t H 0, ← hpref_run t H 1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [runWith_insAt_eq_propagate, runWith_insAt_eq_propagate, runWith_insAt_eq_propagate,
        hsplit_slot i H, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    simp_rw [hterm_eq, Matrix.mulVec_add, Finset.sum_add_distrib]; rfl
  -- Step 2: for fixed `h₀` and `θ`, reduce `‖f_h h₀ θ‖²` to `∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ‖x_vec h₀ θ t r₀‖²`.
  have hstep_le : ∀ h₀ θ,
      ∑ ω, ‖f_h h₀ θ ω‖ ^ 2 ≤ ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∑ ω, ‖x_vec h₀ θ t r₀ ω‖ ^ 2 := by
    intro h₀ θ
    let term (t : Fin P.L) : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
      ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBV P des HP.a θ_val H t) *ᵥ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ prefDerivV P S p h₀ H θ ψ t.1))
    have hsupp_devH : ∀ (t : Fin P.L) (r₀ : SampleSeq P.L des),
        SuppLERE (t.1 - 1) (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ := fun t r₀ r₁ r₂ e₁ e₂ => by
      rw [Matrix.conjTranspose_apply, suppLERE_devPrefixRef P.L des t.1 r₀ r₂ r₁ e₂ e₁]
      by_cases hgt : ∀ j : Fin P.L, t.1 - 1 + 1 ≤ j.1 → e₁ j = e₂ j
      · rw [if_pos hgt, if_pos fun j hj => (hgt j hj).symm]; rfl
      · rw [if_neg hgt, if_neg fun h => hgt fun j hj => (h j hj).symm, star_zero]
    have hterm_push : ∀ t ∈ Bset,
        term t = LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
              (∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ x_vec h₀ θ t r₀))) := by
      intro t ht; have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2
      have hprop_split : propagateFrom P (slots θ) t.1 (P.L - t.1) =
          propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t * slots θ t) := by
        have h1 := prop_add_eq P (slots θ) t.1 1 (P.L - (t.1 + 1))
        rw [show 1 + (P.L - (t.1 + 1)) = P.L - t.1 by omega] at h1
        rw [← h1]; congr 1; simp only [propagateFrom, dif_pos t.2, Matrix.mul_one, Nat.add_zero, Fin.eta]
      have hpush_H : ∀ H : LC.PIdx k,
          LC.lift P (derivBV P des HP.a θ_val H t) *ᵥ
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ prefDerivV P S p h₀ H θ ψ t.1)) =
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                (∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
                  ((4 ^ k : ℂ)⁻¹ • (liftRunRE P (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) *ᵥ
                    (slots θ t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                      prefDerivV P S p h₀ H θ ψ t.1))))))) := fun H => by
        change (liftRE P (derivBV P des HP.a θ_val H t) *ᵥ
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (propagateFrom P (slots θ) t.1 (P.L - t.1) *ᵥ prefDerivV P S p h₀ H θ ψ t.1))) = _
        rw [Matrix.mulVec_mulVec, liftRE_postOp_eq, ← Matrix.mulVec_mulVec,
          derivBV_eq_prefix_lt P des HP.a θ_val H hpt,
          liftRunRE_sum_eq]
        conv_lhs => rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
        conv_rhs => rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        have hsupp_dev := suppLERE_devPrefixRef P.L des t.1 r₀
        have hcomm_p_devH := commute_liftRunRE_propagateFrom P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (by omega : t.1 - 1 < t.1 + 1) (hsupp_devH t r₀) (P.L - (t.1 + 1))
        have hcomm_p_M := commute_liftRunRE_propagateFrom P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (Nat.lt_succ_self t.1) (hsupp_M_of t r₀ (LC.pauli H)ᵀ) (P.L - (t.1 + 1))
        have hcomm_p_dev := commute_liftRunRE_propagateFrom P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (by omega : t.1 - 1 < t.1 + 1) hsupp_dev (P.L - (t.1 + 1))
        have hcomm_s_dev : Commute (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) (slots θ t) := by
          by_cases ht0 : t.1 = 0
          · rw [ht0, devPrefixRef_zero_eq_one,
              show liftRunRE P (1 : CMatrix _) = 1 by ext a b; simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply]; by_cases h1' : a.1 = b.1 <;> by_cases h2' : a.2 = b.2 <;> simp [h1', h2', Prod.ext_iff]]
            exact Commute.one_left _
          · exact suppLERE_commute_slotOp_gt P _ _ (by omega : t.1 - 1 < t.1) hsupp_dev
        rw [hprop_split, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRunRE_conjTranspose_eq]
        congr 1
        have hmat :
            propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *
              (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) =
            (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) *
              propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t := by
          -- move propagateFrom right, then midOp right
          calc propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *
                (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                  liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                  liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))
              = propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
                  (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                    liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                    liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) *
                  LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (LC.midOp P _ _ _ t), (liftRunRE_midOp_comm P _ t).eq.symm,
                  Matrix.mul_assoc, ← Matrix.mul_assoc (LC.midOp P _ _ _ t), (liftRunRE_midOp_comm P _ t).eq.symm,
                  Matrix.mul_assoc, (liftRunRE_midOp_comm P _ t).eq.symm]
            _ = _ := by
                congr 1; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (propagateFrom P _ _ _), hcomm_p_devH.eq.symm,
                  Matrix.mul_assoc, ← Matrix.mul_assoc (propagateFrom P _ _ _),
                  show propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
                      liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * (Zt t * (Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)))) =
                    liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * (Zt t * (Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)))) *
                      propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) by
                    rw [liftRunRE_smul_eq, Matrix.mul_smul, Matrix.smul_mul]; congr 1
                    simpa only [Nat.succ_eq_add_one, Matrix.mul_assoc, slots] using hcomm_p_M.eq.symm,
                  Matrix.mul_assoc, hcomm_p_dev.eq.symm]
        conv_lhs =>
          arg 2
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        calc (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) *ᵥ
              (propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                  (slots θ t *ᵥ prefDerivV P S p h₀ H θ ψ t.1)))
            = ((liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                  liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                  liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) *
                propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t) *ᵥ
                (slots θ t *ᵥ prefDerivV P S p h₀ H θ ψ t.1) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *
                (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *
                  liftRunRE P ((4 ^ k : ℂ)⁻¹ • (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) *
                  liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))) *ᵥ
                (slots θ t *ᵥ prefDerivV P S p h₀ H θ ψ t.1) := by
                rw [← hmat]
          _ = propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
                  (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ *ᵥ
                    ((4 ^ k : ℂ)⁻¹ • (liftRunRE P (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) *ᵥ
                      (slots θ t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                        prefDerivV P S p h₀ H θ ψ t.1)))))) := by
                have hsd_v : liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                      (slots θ t *ᵥ prefDerivV P S p h₀ H θ ψ t.1) =
                    slots θ t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
                      prefDerivV P S p h₀ H θ ψ t.1) := by
                  rw [Matrix.mulVec_mulVec, hcomm_s_dev.eq, ← Matrix.mulVec_mulVec]
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  ← Matrix.mulVec_mulVec, liftRunRE_smul_eq, Matrix.smul_mulVec, hsd_v]
      dsimp only [term]
      rw [Finset.sum_congr rfl fun H _ => hpush_H H, ← Matrix.mulVec_sum, ← Matrix.mulVec_sum,
        ← Matrix.mulVec_sum, Finset.sum_comm]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun r₀ _ => (Matrix.mulVec_sum _ _ _).symm
    have hblank_pref : ∀ (H : LC.PIdx k) (n : ℕ) (ω),
        prefDerivV P S p h₀ H θ ψ n ω ≠ 0 → ∀ q : Fin P.L, n ≤ q.1 → ω.2.2 q = none := by
      intro H n; induction n with
      | zero => intro ω h; simp [prefDerivV] at h
      | succ n ih =>
        intro ω hne q hq; by_cases hn : n < P.L
        · simp only [prefDerivV, dif_pos hn, Matrix.mulVec_add, Pi.add_apply] at hne
          have hqne : q ≠ ⟨n, hn⟩ := fun he => by have := congrArg Fin.val he; dsimp at this; omega
          have hbranch : ∀ (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
              (hmid_v : (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨n, hn⟩ *ᵥ v) ω ≠ 0)
              (hv_b : ∀ ω₁, v ω₁ ≠ 0 → ω₁.2.2 q = none), ω.2.2 q = none := fun v hmv hvb => by
            obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hmv)
            have hmid : ω.2.2 = ω₁.2.2 := by
              have hm' := left_ne_zero_of_mul h1; simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
              have : ω.2 = ω₁.2 := by by_contra h; rw [if_neg h, mul_zero] at hm'; exact hm' rfl
              exact congrArg Prod.snd this
            rw [hmid]; exact hvb ω₁ (right_ne_zero_of_mul h1)
          by_cases hL : (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨n, hn⟩ *ᵥ
              (LC.slotOp P (LC.Ref k) 0 (derivDVB_v_h S h₀ H θ) ⟨n, hn⟩ *ᵥ LC.historyWith P (slots θ) ψ n)) ω ≠ 0
          · refine hbranch _ hL fun ω₁ ha => ?_
            obtain ⟨ω₂, _, h2'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using ha)
            rw [slotOp_preserves_ne P _ _ ⟨n, hn⟩ ω₁ ω₂ (left_ne_zero_of_mul h2') q hqne]
            exact historyWith_blank_ge P (slots θ) (slotOp_preserves_ne P _ _) ψ n ω₂ (right_ne_zero_of_mul h2') q (by omega)
          · push_neg at hL; rw [hL, zero_add] at hne
            refine hbranch _ hne fun ω₁ hb => ?_
            obtain ⟨ω₂, _, h2'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hb)
            rw [slotOp_preserves_ne P _ _ ⟨n, hn⟩ ω₁ ω₂ (left_ne_zero_of_mul h2') q hqne]
            exact ih ω₂ (right_ne_zero_of_mul h2') q (by omega)
        · simp only [prefDerivV, dif_neg hn] at hne; exact ih ω hne q (by omega)
    have hblank_mid_sum : ∀ (t : Fin P.L) ω,
        (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
          ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ x_vec h₀ θ t r₀) ω ≠ 0 →
        ∀ q : Fin P.L, t.1 + 1 ≤ q.1 → ω.2.2 q = none := by
      intro t ω hne q hq
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
      have hmid : ω.2.2 = ω₁.2.2 := by
        have hm' := left_ne_zero_of_mul h1; simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
        have : ω.2 = ω₁.2 := by by_contra h; rw [if_neg h, mul_zero] at hm'; exact hm' rfl
        exact congrArg Prod.snd this
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Finset.sum_apply] using right_ne_zero_of_mul h1)
      obtain ⟨ω₂, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hr₀)
      obtain ⟨H, _, hH⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          ((4 ^ k : ℂ)⁻¹ • (liftRunRE P (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) *ᵥ
            (slots θ t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θ ψ t.1)))) ω₂) ≠ 0 by
        simpa only [x_vec, Finset.sum_apply] using right_ne_zero_of_mul h4)
      have hH' : (4 ^ k : ℂ)⁻¹ * (liftRunRE P (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) *ᵥ
          (slots θ t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θ ψ t.1))) ω₂ ≠ 0 := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hH
      obtain ⟨ω₃, _, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul hH')
      obtain ⟨ω₄, _, h7⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h6)
      obtain ⟨ω₅, _, h8⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h7)
      have hgt1 := left_ne_zero_of_mul h4; simp only [liftRunRE_apply] at hgt1
      split_ifs at hgt1
      · change (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)ᴴ (ω₁.2.1, ω₁.2.2) (ω₂.2.1, ω₂.2.2) ≠ 0 at hgt1
        rw [hsupp_devH t r₀ ω₁.2.1 ω₂.2.1 ω₁.2.2 ω₂.2.2] at hgt1; split_ifs at hgt1 with hall1
        · have hgt2 := left_ne_zero_of_mul h6; simp only [liftRunRE_apply] at hgt2
          split_ifs at hgt2
          · rw [hsupp_M_of t r₀ (LC.pauli H)ᵀ ω₂.2.1 ω₃.2.1 ω₂.2.2 ω₃.2.2] at hgt2; split_ifs at hgt2 with hall2
            · have hgt3 := left_ne_zero_of_mul h8; simp only [liftRunRE_apply] at hgt3
              split_ifs at hgt3
              · rw [suppLERE_devPrefixRef P.L des t.1 r₀ ω₄.2.1 ω₅.2.1 ω₄.2.2 ω₅.2.2] at hgt3; split_ifs at hgt3 with hall3
                · rw [hmid, hall1 q (by omega), hall2 q hq,
                    slotOp_preserves_ne P _ _ t ω₃ ω₄ (left_ne_zero_of_mul h7) q (fun he => by subst he; omega),
                    hall3 q (by omega)]
                  exact hblank_pref H t.1 ω₅ (right_ne_zero_of_mul h8) q (by omega)
                · simp at hgt3
              · simp at hgt3
            · simp at hgt2
          · simp at hgt2
        · simp at hgt1
      · simp at hgt1
    have horth : ∀ t₁ ∈ Bset, ∀ t₂ ∈ Bset, t₁.1 < t₂.1 → star (term t₁) ⬝ᵥ term t₂ = 0 := by
      intro t₁ ht₁ t₂ ht₂ hlt
      have hpt2 : P.pattern t₂ = true := (Finset.mem_filter.mp ht₂).2
      have hpull_t1 : term t₁ =
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P (slots θ) (t₂.1 + 1) (P.L - (t₂.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
                (slots θ t₂ *ᵥ
                  (∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                    liftRunRE P (derivBV P des HP.a θ_val H t₁) *ᵥ
                      (propagateFrom P (slots θ) t₁.1 (t₂.1 - t₁.1) *ᵥ prefDerivV P S p h₀ H θ ψ t₁.1))))) := by
        dsimp only [term]
        have hsplit1 : propagateFrom P (slots θ) t₁.1 (P.L - t₁.1) =
            propagateFrom P (slots θ) (t₂.1 + 1) (P.L - (t₂.1 + 1)) *
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂ * slots θ t₂) *
              propagateFrom P (slots θ) t₁.1 (t₂.1 - t₁.1) := by
          have h1 := prop_add_eq P (slots θ) t₁.1 (t₂.1 - t₁.1) (P.L - t₂.1)
          have h2 := prop_add_eq P (slots θ) t₂.1 1 (P.L - (t₂.1 + 1))
          rw [show t₁.1 + (t₂.1 - t₁.1) = t₂.1 by omega, show (t₂.1 - t₁.1) + (P.L - t₂.1) = P.L - t₁.1 by omega] at h1
          rw [show 1 + (P.L - (t₂.1 + 1)) = P.L - t₂.1 by omega] at h2
          rw [← h1, ← h2]; congr 1; congr 1; simp [propagateFrom, dif_pos t₂.2]
        rw [show (∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              LC.lift P (derivBV P des HP.a θ_val H t₁) *ᵥ
                (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                  (propagateFrom P (slots θ) t₁.1 (P.L - t₁.1) *ᵥ prefDerivV P S p h₀ H θ ψ t₁.1))) =
            ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                (propagateFrom P (slots θ) (t₂.1 + 1) (P.L - (t₂.1 + 1)) *ᵥ
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
                    (slots θ t₂ *ᵥ
                      (liftRunRE P (derivBV P des HP.a θ_val H t₁) *ᵥ
                        (propagateFrom P (slots θ) t₁.1 (t₂.1 - t₁.1) *ᵥ prefDerivV P S p h₀ H θ ψ t₁.1))))) from
          Finset.sum_congr rfl fun H _ => by
            have hsupp1 : SuppLERE t₁.1 (derivBV P des HP.a θ_val H t₁) := derivBV_eq_prefix P des HP.a θ_val H t₁
            have hcp := commute_liftRunRE_propagateFrom P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (by omega : t₁.1 < t₂.1 + 1) hsupp1 (P.L - (t₂.1 + 1))
            have hcs := suppLERE_commute_slotOp_gt P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) hlt hsupp1
            change (liftRE P (derivBV P des HP.a θ_val H t₁) *ᵥ
              (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                (propagateFrom P (slots θ) t₁.1 (P.L - t₁.1) *ᵥ prefDerivV P S p h₀ H θ ψ t₁.1))) = _
            rw [Matrix.mulVec_mulVec, liftRE_postOp_eq, ← Matrix.mulVec_mulVec, hsplit1,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            dsimp only [slots] at hcp ⊢
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (liftRunRE P (derivBV P des HP.a θ_val H t₁))
                  (propagateFrom P _ (t₂.1 + 1) (P.L - (t₂.1 + 1))),
              hcp.eq, Matrix.mul_assoc,
              ← Matrix.mul_assoc (liftRunRE P (derivBV P des HP.a θ_val H t₁))
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂),
              (liftRunRE_midOp_comm P _ t₂).eq, Matrix.mul_assoc,
              ← Matrix.mul_assoc (liftRunRE P (derivBV P des HP.a θ_val H t₁))
                  (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂),
              hcs.eq, Matrix.mul_assoc]
            simp only [← Matrix.mulVec_mulVec]]
        simp only [← Matrix.mulVec_sum]
      rw [hpull_t1, hterm_push t₂ ht₂,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
        postOp_adj_mul, Matrix.one_mulVec,
        dot_propagateFrom_eq P (slots θ) (hslot_iso θ) (slotOp_preserves_ne P _ _) (t₂.1 + 1) (P.L - (t₂.1 + 1)) _ _
          (fun ω hne q hq => by
            obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
            have hmid : ω.2.2 = ω₁.2.2 := by
              have hm' := left_ne_zero_of_mul h1; simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
              have : ω.2 = ω₁.2 := by by_contra h; rw [if_neg h, mul_zero] at hm'; exact hm' rfl
              exact congrArg Prod.snd this
            obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
            rw [hmid, slotOp_preserves_ne P _ _ t₂ ω₁ ω₂ (left_ne_zero_of_mul h2) q (fun he => by subst he; omega)]
            have hsum_ne := right_ne_zero_of_mul h2
            rw [← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : LC.PIdx k))] at hsum_ne
            obtain ⟨H, _, hH⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            have hH' : (liftRunRE P (derivBV P des HP.a θ_val H t₁) *ᵥ
                (propagateFrom P (slots θ) t₁.1 (t₂.1 - t₁.1) *ᵥ prefDerivV P S p h₀ H θ ψ t₁.1)) ω₂ ≠ 0 := by
              rw [Matrix.mulVec_mulVec]; exact hH
            obtain ⟨ω₃, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hH')
            have hgt := left_ne_zero_of_mul h4; simp only [liftRunRE_apply] at hgt
            split_ifs at hgt
            · rw [derivBV_eq_prefix P des HP.a θ_val H t₁ ω₂.2.1 ω₃.2.1 ω₂.2.2 ω₃.2.2] at hgt
              split_ifs at hgt with hall
              · rw [hall q (by omega)]
                exact blank_propagateFrom P (slots θ) (slotOp_preserves_ne P _ _) t₁.1 (t₂.1 - t₁.1) _
                  (hblank_pref H t₁.1) ω₃ (right_ne_zero_of_mul h4) q (by omega)
              · simp at hgt
            · simp at hgt)
          (hblank_mid_sum t₂),
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂)ᴴ
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t₂),
        midOp_adj_mul, Matrix.one_mulVec,
        dotProduct_sum]
      refine Finset.sum_eq_zero fun r₀ _ => ?_
      have hmove : ∀ (u v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
          (M : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
          star u ⬝ᵥ (Mᴴ *ᵥ v) = star (M *ᵥ u) ⬝ᵥ v := fun u v M => by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      rw [hmove]
      have hsupp_dev := suppLERE_devPrefixRef P.L des t₂.1 r₀
      have hcs_dev := suppLERE_commute_slotOp_gt P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (by omega : t₂.1 - 1 < t₂.1) hsupp_dev
      rw [Matrix.mulVec_mulVec, hcs_dev.eq, ← Matrix.mulVec_mulVec]
      dsimp only [x_vec]; rw [dotProduct_sum]; refine Finset.sum_eq_zero fun H _ => ?_
      rw [dotProduct_smul, smul_eq_mul]; refine mul_eq_zero_of_right _ ?_
      let h1_vec := liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ
        ∑ H₁ ∈ Finset.univ.erase (0 : LC.PIdx k),
          liftRunRE P (derivBV P des HP.a θ_val H₁ t₁) *ᵥ
            (propagateFrom P (slots θ) t₁.1 (t₂.1 - t₁.1) *ᵥ prefDerivV P S p h₀ H₁ θ ψ t₁.1)
      let h2_vec := liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ prefDerivV P S p h₀ H θ ψ t₂.1
      have hh1_blank : ∀ ω, ω.2.2 t₂ ≠ none → h1_vec ω = 0 := fun ω hne => by
        by_contra h0; obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [h1_vec, Matrix.mulVec, dotProduct] using h0)
        have hgt := left_ne_zero_of_mul h1; simp only [liftRunRE_apply] at hgt
        split_ifs at hgt
        · rw [hsupp_dev ω.2.1 ω₁.2.1 ω.2.2 ω₁.2.2] at hgt; split_ifs at hgt with hall
          · have hsum_ne := right_ne_zero_of_mul h1
            rw [← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : LC.PIdx k))] at hsum_ne
            obtain ⟨H₁, _, hH₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            have hH₁' : (liftRunRE P (derivBV P des HP.a θ_val H₁ t₁) *ᵥ
                (propagateFrom P (slots θ) t₁.1 (t₂.1 - t₁.1) *ᵥ prefDerivV P S p h₀ H₁ θ ψ t₁.1)) ω₁ ≠ 0 := by
              rw [Matrix.mulVec_mulVec]; exact hH₁
            obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hH₁')
            have hgt2 := left_ne_zero_of_mul h2; simp only [liftRunRE_apply] at hgt2
            split_ifs at hgt2
            · rw [derivBV_eq_prefix P des HP.a θ_val H₁ t₁ ω₁.2.1 ω₂.2.1 ω₁.2.2 ω₂.2.2] at hgt2; split_ifs at hgt2 with hall2
              · exact hne ((hall t₂ (by omega)).trans ((hall2 t₂ (by omega)).trans
                  (blank_propagateFrom P (slots θ) (slotOp_preserves_ne P _ _) t₁.1 (t₂.1 - t₁.1) _
                    (hblank_pref H₁ t₁.1) ω₂ (right_ne_zero_of_mul h2) t₂ (by omega))))
              · simp at hgt2
            · simp at hgt2
          · simp at hgt
        · simp at hgt
      have hh2_blank : ∀ ω, ω.2.2 t₂ ≠ none → h2_vec ω = 0 := fun ω hne => by
        by_contra h0; obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [h2_vec, Matrix.mulVec, dotProduct] using h0)
        have hgt := left_ne_zero_of_mul h1; simp only [liftRunRE_apply] at hgt
        split_ifs at hgt
        · rw [hsupp_dev ω.2.1 ω₁.2.1 ω.2.2 ω₁.2.2] at hgt; split_ifs at hgt with hall
          · exact hne ((hall t₂ (by omega)).trans (hblank_pref H t₂.1 ω₁ (right_ne_zero_of_mul h1) t₂ le_rfl))
          · simp at hgt
        · simp at hgt
      have hK_eq : (2 : ℂ) • ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (regKraus des none))ᴴ *
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (ordProj k) *
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (regKraus des none)) =
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (ordProj k) := by
        have hk2 := regKraus_none_conjTranspose_mul_ordProj_mul des
        have hmul_e : ∀ A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
            envRegOpRE (L := P.L) (R := LC.Ref k) t₂ A * envRegOpRE (L := P.L) (R := LC.Ref k) t₂ B =
              envRegOpRE (L := P.L) (R := LC.Ref k) t₂ (A * B) := fun A B => by
          ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
          simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
          · simp only [if_true, one_mul]; by_cases hr : r₁ = r₂
            · subst hr; simp only [if_true, one_mul]
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun c => Function.update e₁ t₂ c))]
              · rw [Finset.sum_image (fun c₁ _ c₂ _ h => by simpa using congrFun h t₂)]
                by_cases hu : Function.update e₁ t₂ none = Function.update e₂ t₂ none
                · rw [if_pos hu]; refine Finset.sum_congr rfl fun c _ => ?_
                  simp only [Function.update_self, Function.update_idem, hu, and_self, if_true]
                · rw [if_neg hu]; refine Finset.sum_eq_zero fun c _ => ?_
                  simp only [Function.update_idem, hu, if_false, mul_zero]
              · intro e' _ hnot
                have hne : Function.update e₁ t₂ none ≠ Function.update e' t₂ none := fun he =>
                  hnot (Finset.mem_image.2 ⟨e' t₂, Finset.mem_univ _, funext fun q => by
                    by_cases hq : q = t₂
                    · subst hq; simp
                    · have := congrFun he q; rw [Function.update_of_ne hq, Function.update_of_ne hq] at this; simpa [hq] using this⟩)
                simp [hne]
            · simp [hr]
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hconj_e : ∀ A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
            (envRegOpRE (L := P.L) (R := LC.Ref k) t₂ A)ᴴ = envRegOpRE (L := P.L) (R := LC.Ref k) t₂ Aᴴ := fun A => by
          ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
          simp only [Matrix.conjTranspose_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
          by_cases hr : r₁ = r₂
          · subst hr
            by_cases hu : Function.update e₁ t₂ none = Function.update e₂ t₂ none
            · simp only [if_pos hu, if_pos hu.symm, if_true, one_mul, map_one]
            · simp [hu, Ne.symm hu]
          · simp [hr, Ne.symm hr]
        have hsmul_e : ∀ (c : ℂ) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
            c • envRegOpRE (L := P.L) (R := LC.Ref k) t₂ A = envRegOpRE (L := P.L) (R := LC.Ref k) t₂ (c • A) := fun c A => by
          ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩; simp only [Matrix.smul_apply, smul_eq_mul, envRegOpRE, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.of_apply]; split_ifs <;> ring
        rw [← liftRun_envRegOpRE, ← liftRun_envRegOpRE, liftRunRE_conjTranspose_eq,
          ← liftRunRE_mul_eq, ← liftRunRE_mul_eq, ← liftRunRE_smul_eq,
          hconj_e, hmul_e, hmul_e, hk2, ← hsmul_e, smul_smul]
        norm_num
      let X0 := Tref t₂ r₀ (LC.pauli H)ᵀ * Fproj t₂ r₀
      have hbf_k : ∀ c' c, (ordPart (k := k) c').map (fun x => (x.1, x.2.1)) = (ordPart (k := k) c).map (fun x => (x.1, x.2.1)) →
          (if (ordPart (k := k) c').isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) =
          (if (ordPart (k := k) c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) :=
        fun c' c h => by cases hc1 : ordPart (k := k) c' <;> cases hc2 : ordPart (k := k) c <;> simp [hc1, hc2] at h ⊢
      have hK_c_X0 : Commute (liftRunRE P X0) (envRegOp t₂ (regKraus des none)) := by
        have hT_c := commute_diag_bf_transURef P des t₂ _ hbf_k θ_val t₂ r₀ (LC.pauli H)ᵀ
        have hcK := commute_envRegOpRE_diag_bf P des t₂ _ hbf_k
        have hF_c : Commute (envRegOpRE (R := LC.Ref k) t₂ (Matrix.diagonal fun c => if (ordPart c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)) (Fproj t₂ r₀) :=
          Commute.sum_right _ _ _ fun s hs => by
            have hst : s ≠ t₂ := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
            exact ((((envRegOpRE_commute_disj t₂ s hst.symm _ _).mul_right
              (envRegOpRE_commute_disj t₂ s hst.symm _ _)).mul_right
              (hcK.2.1 HP.a s r₀)).mul_right (hcK.2.2.1 HP.a s t₂ hst r₀)).smul_right _
        rw [← liftRun_envRegOpRE]; show _ * _ = _ * _
        rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq]; congr 1
        exact (hT_c.mul_right hF_c).symm.eq
      have hK_c_ord : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (ordSignOp k) *
          envRegOp t₂ (ordProj k)) (envRegOp t₂ (regKraus des none)) := by
        rw [← liftRun_envRegOpRE, ← liftRun_envRegOpRE, ← liftRun_envRegOpRE, ← liftRunRE_mul_eq]
        show liftRunRE P _ * liftRunRE P _ = liftRunRE P _ * liftRunRE P _
        rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq]
        congr 1; exact (envRegOpRE_diag_comm t₂ _ _).mul_left (envRegOpRE_diag_comm t₂ _ _)
      have hPZ : Pt t₂ * Zt t₂ = Zt t₂ * Pt t₂ := (envRegOpRE_diag_comm t₂ _ _).eq
      have hside_w : ∀ ω, (slots θ t₂ *ᵥ h2_vec) ω ≠ 0 → envSideOnly P ω.2.2 := fun ω hne => by
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
        refine slotOp_preserves_envSide P _ _ t₂ ω ω₁ (left_ne_zero_of_mul h1) ?_
        obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [h2_vec, Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
        have hd := left_ne_zero_of_mul h2; simp only [liftRunRE_apply] at hd
        split_ifs at hd
        · exact (devPrefixRef_preserves_envSide P des t₂.1 r₀ _ _ hd).mpr
            (prefDerivV_envSideOnly P S p h₀ H θ ψ t₂.1 ω₂ (right_ne_zero_of_mul h2))
        · simp at hd
      have hside_X0 : ∀ ω, (liftRunRE P X0 *ᵥ (slots θ t₂ *ᵥ h2_vec)) ω ≠ 0 → envSideOnly P ω.2.2 := fun ω hne => by
        letI : DecidablePred (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => envSideOnly P p.2) := Classical.decPred _
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
        have hX1 := left_ne_zero_of_mul h1; simp only [liftRunRE_apply] at hX1
        split_ifs at hX1
        · obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [X0, Matrix.mul_apply] using hX1)
          exact (transURef_preserves_pred P des θ_val t₂ r₀ _ (fun p => envSideOnly P p.2)
            (fun a A p₁ p₂ h => op1_preserves_envSide_iff P a A p₁ p₂ h) _ _ (left_ne_zero_of_mul hm)).mpr
            ((hFproj_side t₂ r₀ _ _ (right_ne_zero_of_mul hm)).mpr (hside_w ω₁ (right_ne_zero_of_mul h1)))
        · simp at hX1
      have hK_side : ∀ ω, (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (regKraus des none) *ᵥ
          (slots θ t₂ *ᵥ h2_vec)) ω ≠ 0 → envSideOnly P ω.2.2 := fun ω hne => by
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
        have hk1 := left_ne_zero_of_mul h1; simp only [envRegOp_apply, regKraus, Matrix.diagonal_apply] at hk1
        by_cases h1' : ω.1 = ω₁.1 ∧ ω.2.1 = ω₁.2.1 ∧ Function.update ω.2.2 t₂ none = Function.update ω₁.2.2 t₂ none
        · rw [if_pos h1'] at hk1
          by_cases h2' : ω.2.2 t₂ = ω₁.2.2 t₂
          · have heq : ω.2.2 = ω₁.2.2 := funext fun q => by
              by_cases hq : q = t₂
              · subst hq; exact h2'
              · simpa [hq] using congrFun h1'.2.2 q
            rw [heq]; exact hside_w ω₁ (right_ne_zero_of_mul h1)
          · simp [h2'] at hk1
        · rw [if_neg h1'] at hk1; exact absurd rfl hk1
      have hside_vec : liftRunRE P (Pt t₂ * Zt t₂ * X0) *ᵥ (slots θ t₂ *ᵥ h2_vec) =
          (2 : ℂ) • ((envRegOp t₂ (regKraus des none))ᴴ *
            (slotSignOpCfg t₂ * envRegOp t₂ (ordPairOp true 1) * liftRunRE P X0) *
            envRegOp t₂ (regKraus des none)) *ᵥ (slots θ t₂ *ᵥ h2_vec) := by
        have hK_side_X0 : ∀ ω, (liftRunRE P X0 *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ (slots θ t₂ *ᵥ h2_vec))) ω ≠ 0 → envSideOnly P ω.2.2 := fun ω hne => by
          letI : DecidablePred (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => envSideOnly P p.2) := Classical.decPred _
          obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
          have hX1 := left_ne_zero_of_mul h1; simp only [liftRunRE_apply] at hX1
          split_ifs at hX1
          · obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [X0, Matrix.mul_apply] using hX1)
            exact (transURef_preserves_pred P des θ_val t₂ r₀ _ (fun p => envSideOnly P p.2)
              (fun a A p₁ p₂ h => op1_preserves_envSide_iff P a A p₁ p₂ h) _ _ (left_ne_zero_of_mul hm)).mpr
              ((hFproj_side t₂ r₀ _ _ (right_ne_zero_of_mul hm)).mpr (hK_side ω₁ (right_ne_zero_of_mul h1)))
          · simp at hX1
        calc liftRunRE P (Pt t₂ * Zt t₂ * X0) *ᵥ (slots θ t₂ *ᵥ h2_vec)
            = envRegOp t₂ (ordSignOp k) *ᵥ (envRegOp t₂ (ordProj k) *ᵥ (liftRunRE P X0 *ᵥ (slots θ t₂ *ᵥ h2_vec))) := by
              rw [hPZ, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRun_envRegOpRE, liftRun_envRegOpRE,
                ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = envRegOp t₂ (ordSignOp k) *ᵥ
                (((2 : ℂ) • ((envRegOp t₂ (regKraus des none))ᴴ * envRegOp t₂ (ordProj k) *
                  envRegOp t₂ (regKraus des none))) *ᵥ (liftRunRE P X0 *ᵥ (slots θ t₂ *ᵥ h2_vec))) := by rw [hK_eq]
          _ = (2 : ℂ) • ((envRegOp t₂ (regKraus des none))ᴴ *
                (envRegOp t₂ (ordSignOp k) * envRegOp t₂ (ordProj k) * envRegOp t₂ (regKraus des none) *
                  liftRunRE P X0)) *ᵥ (slots θ t₂ *ᵥ h2_vec) := by
              rw [Matrix.smul_mulVec, Matrix.mulVec_smul]; congr 1
              have hfold : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (ordSignOp k) *ᵥ
                    (((envRegOp t₂ (regKraus des none))ᴴ * envRegOp t₂ (ordProj k) *
                      envRegOp t₂ (regKraus des none)) *ᵥ (liftRunRE P X0 *ᵥ (slots θ t₂ *ᵥ h2_vec))) =
                  (envRegOp t₂ (ordSignOp k) * ((envRegOp t₂ (regKraus des none))ᴴ * envRegOp t₂ (ordProj k) *
                    envRegOp t₂ (regKraus des none)) * liftRunRE P X0) *ᵥ (slots θ t₂ *ᵥ h2_vec) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              rw [hfold]; congr 1
              have hKZ : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (ordSignOp k))
                  (envRegOp t₂ (regKraus des none))ᴴ := by
                have hKh : (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (regKraus des none))ᴴ =
                    envRegOp t₂ (regKraus des none) := by
                  rw [← liftRun_envRegOpRE, liftRunRE_conjTranspose_eq]; congr 1; ext ⟨ra, ea⟩ ⟨rb, eb⟩
                  simp only [Matrix.conjTranspose_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, regKraus, Matrix.diagonal_apply]
                  by_cases hrr : ra = rb <;> by_cases he : ea = eb
                  · subst hrr; subst he; simp only [if_true, one_mul, star_mul']; split_ifs <;> simp
                  · subst hrr
                    by_cases h1 : Function.update ea t₂ none = Function.update eb t₂ none
                    · by_cases h2 : ea t₂ = eb t₂
                      · exfalso; apply he; funext q
                        by_cases hq : q = t₂
                        · subst hq; exact h2
                        · simpa [hq] using congrFun h1 q
                      · rw [if_pos h1.symm, if_pos h1, if_neg (Ne.symm h2), if_neg h2]; simp
                    · simp [h1, Ne.symm h1]
                  · simp [hrr, Ne.symm hrr]
                  · simp [hrr, Ne.symm hrr]
                rw [hKh, ← liftRun_envRegOpRE, ← liftRun_envRegOpRE]
                show _ * _ = _ * _
                rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
                  show ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) from rfl,
                  show regKraus des none = Matrix.diagonal (fun c => if (ordPart c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) from rfl,
                  (envRegOpRE_diag_comm t₂ _ _).eq]
              simp only [← Matrix.mul_assoc]; rw [hKZ.eq]
          _ = (2 : ℂ) • ((envRegOp t₂ (regKraus des none))ᴴ *
                (slotSignOpCfg t₂ * envRegOp t₂ (ordPairOp true 1) * liftRunRE P X0) *
                envRegOp t₂ (regKraus des none)) *ᵥ (slots θ t₂ *ᵥ h2_vec) := by
              congr 1
              calc ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ (regKraus des none))ᴴ *
                    (envRegOp t₂ (ordSignOp k) * envRegOp t₂ (ordProj k) * envRegOp t₂ (regKraus des none) * liftRunRE P X0)) *ᵥ
                      (slots θ t₂ *ᵥ h2_vec)
                  = (envRegOp t₂ (regKraus des none))ᴴ *ᵥ (envRegOp t₂ (ordSignOp k) *ᵥ (envRegOp t₂ (ordProj k) *ᵥ
                      (liftRunRE P X0 *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ (slots θ t₂ *ᵥ h2_vec))))) := by
                    rw [show envRegOp t₂ (ordSignOp k) * envRegOp t₂ (ordProj k) * envRegOp t₂ (regKraus des none) * liftRunRE P X0 =
                        envRegOp t₂ (ordSignOp k) * envRegOp t₂ (ordProj k) * (liftRunRE P X0 * envRegOp t₂ (regKraus des none)) by
                      rw [Matrix.mul_assoc, hK_c_X0.symm.eq, ← Matrix.mul_assoc]]
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
                _ = (envRegOp t₂ (regKraus des none))ᴴ *ᵥ (envRegOp t₂ (ordSignOp k) *ᵥ (envRegOp t₂ (ordPairOp true 1) *ᵥ
                      (liftRunRE P X0 *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ (slots θ t₂ *ᵥ h2_vec))))) := by
                    rw [← liftRun_envRegOpRE P t₂ (ordProj k),
                      envRegOpRE_ordProj_eq_ordPairOp_on_side P t₂ true hpt2 _ hK_side_X0,
                      liftRun_envRegOpRE]
                _ = ((envRegOp t₂ (regKraus des none))ᴴ *
                      (slotSignOpCfg t₂ * envRegOp t₂ (ordPairOp true 1) * liftRunRE P X0) *
                      envRegOp t₂ (regKraus des none)) *ᵥ (slots θ t₂ *ᵥ h2_vec) := by
                    simp only [slotSignOpCfg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hcomm_env_Tref : ∀ (M₀ : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
          (∀ (b : TC.Addr P.L) (A : CMatrix (TC.Dat k)),
            Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ M₀)
              ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
                (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL).op1 b A)) →
          Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t₂ M₀) (liftRunRE P (Tref t₂ r₀ (LC.pauli H)ᵀ)) :=
        fun M₀ hM₀ => by
          haveI : Nonempty (Fin D × P.Mem) := by
            let x₀ : Fin 2 × Fin D := (0, S.e.symm (Sum.inl (TC.Path.zero, 0, fun _ => 0)))
            have hi1 : (P.preᴴ * P.pre) x₀ x₀ = 1 := by
              simpa [Matrix.one_apply] using congrFun (congrFun P.pre_iso x₀) x₀
            have ⟨m₀, hm₀⟩ : ∃ m₀, P.pre m₀ x₀ ≠ 0 := by
              by_contra h; push Not at h; rw [Matrix.mul_apply] at hi1; simp [h] at hi1
            exact ⟨m₀⟩
          have hlift_inj : ∀ A B : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
              liftRunRE P A = liftRunRE P B → A = B := fun A B h => by
            let x₀ : Fin D × P.Mem := Classical.arbitrary _
            ext r₁ r₂
            have := congrFun (congrFun h (x₀, r₁)) (x₀, r₂)
            simpa [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply] using this
          have hE_op1 : ∀ (b : TC.Addr P.L), b ≠ .out → ∀ A : CMatrix (TC.Dat k),
              Commute (envRegOpRE (R := LC.Ref k) t₂ M₀) (ℛ.op1 b A) := fun b hb A => by
            apply hlift_inj
            show liftRunRE P (envRegOpRE (R := LC.Ref k) t₂ M₀ * ℛ.op1 b A) =
              liftRunRE P (ℛ.op1 b A * envRegOpRE (R := LC.Ref k) t₂ M₀)
            rw [liftRunRE_mul_eq, liftRunRE_mul_eq, liftRun_envRegOpRE,
              show ℛ.op1 b A = (TC.Regs.refEnv rL hrL).op1 b A from rfl]
            change envRegOp t₂ M₀ * kroneckerMap (fun x1 x2 => x1 * x2) 1 ((TC.Regs.refEnv rL hrL).op1 b A) =
              kroneckerMap (fun x1 x2 => x1 * x2) 1 ((TC.Regs.refEnv rL hrL).op1 b A) * envRegOp t₂ M₀
            rw [← TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL hb A]
            exact (hM₀ b A).eq
          have hT_re := hE_op1 (.slotIn t₂) (by simp)
            (Ui des P.pattern θ_val t₂ r₀ (LC.pauli H)ᵀ)
          rw [← liftRun_envRegOpRE]
          show liftRunRE P _ * liftRunRE P _ = liftRunRE P _ * liftRunRE P _
          rw [← liftRunRE_mul_eq, ← liftRunRE_mul_eq]
          exact congrArg (liftRunRE P) hT_re.eq
      have hflip_X0 : Commute (flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t₂) (liftRunRE P X0) := by
        have hT := hcomm_env_Tref (flipOrdBReg k) (fun b A => commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ b A)
        dsimp only [X0]; rw [liftRunRE_mul_eq]; refine hT.mul_right ?_
        rw [liftRunRE_sum_eq]; refine Commute.sum_right _ _ _ fun s hs => ?_
        have hst : s < t₂ := (Finset.mem_filter.mp hs).2.2.1
        rw [liftRunRE_smul_eq, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRun_envRegOpRE, liftRun_envRegOpRE]
        refine Commute.smul_right (((envRegOp_commute (ne_of_gt hst) _ _).mul_right (envRegOp_commute (ne_of_gt hst) _ _)).mul_right ?_ |>.mul_right ?_) _
        · rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp), liftRunRE_smul_eq, liftRunRE_sum_eq]
          refine (Commute.sum_right _ _ _ fun Q _ => by
            rw [liftRunRE_mul_eq, show liftRunRE P (ℛ.op1 .ref _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm,
              show liftRunRE P (ℛ.op1 (.slotIn s) _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm]
            exact (commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ .ref _).mul_right
              (commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ (.slotIn s) _)).smul_right _
        · rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a (ne_of_lt hst) r₀, liftRunRE_smul_eq, liftRunRE_sum_eq]
          refine (Commute.sum_right _ _ _ fun Q _ => by
            rw [liftRunRE_mul_eq, show liftRunRE P (ℛ.op1 (.slotOut s) _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm,
              show liftRunRE P (ℛ.op1 (.slotOut t₂) _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm]
            exact (commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ (.slotOut s) _).mul_right
              (commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ (.slotOut t₂) _)).smul_right _
      have hsign_X0 : Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) t₂) (liftRunRE P X0) := by
        have hT := hcomm_env_Tref (ordSignOp k) (fun b A => commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ b A)
        dsimp only [X0]; rw [liftRunRE_mul_eq]; refine hT.mul_right ?_
        rw [liftRunRE_sum_eq]; refine Commute.sum_right _ _ _ fun s hs => ?_
        have hst : s < t₂ := (Finset.mem_filter.mp hs).2.2.1
        rw [liftRunRE_smul_eq, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRunRE_mul_eq, liftRun_envRegOpRE, liftRun_envRegOpRE]
        refine Commute.smul_right (((envRegOp_commute (ne_of_gt hst) _ _).mul_right (envRegOp_commute (ne_of_gt hst) _ _)).mul_right ?_ |>.mul_right ?_) _
        · rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a s r₀ (by simp), liftRunRE_smul_eq, liftRunRE_sum_eq]
          refine (Commute.sum_right _ _ _ fun Q _ => by
            rw [liftRunRE_mul_eq, show liftRunRE P (ℛ.op1 .ref _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm,
              show liftRunRE P (ℛ.op1 (.slotIn s) _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm]
            exact (commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ .ref _).mul_right
              (commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ (.slotIn s) _)).smul_right _
        · rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a (ne_of_lt hst) r₀, liftRunRE_smul_eq, liftRunRE_sum_eq]
          refine (Commute.sum_right _ _ _ fun Q _ => by
            rw [liftRunRE_mul_eq, show liftRunRE P (ℛ.op1 (.slotOut s) _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm,
              show liftRunRE P (ℛ.op1 (.slotOut t₂) _) = _ from (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL (by simp) _).symm]
            exact (commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ (.slotOut s) _).mul_right
              (commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t₂ (.slotOut t₂) _)).smul_right _
      have hvec_fold : liftRunRE P (Pt t₂ * Zt t₂ * Tref t₂ r₀ (LC.pauli H)ᵀ * Fproj t₂ r₀) *ᵥ
            (slots θ t₂ *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t₂.1 r₀) *ᵥ prefDerivV P S p h₀ H θ ψ t₂.1)) =
          liftRunRE P (Pt t₂ * Zt t₂ * X0) *ᵥ (slots θ t₂ *ᵥ h2_vec) := by
        have hX0' : Pt t₂ * Zt t₂ * Tref t₂ r₀ (LC.pauli H)ᵀ * Fproj t₂ r₀ = Pt t₂ * Zt t₂ * X0 := by
          simp only [X0, Matrix.mul_assoc]
        rw [hX0']
      rw [hvec_fold, hside_vec, dotProduct_smul, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmove]
      exact B_sign_cancel_slot P S des (LC.boxA2 S p 0 0 0 θ) θ hpt2 X0 hflip_X0 hsign_X0 hh1_blank hh2_blank
    have hpyth : ∑ ω, ‖f_h h₀ θ ω‖ ^ 2 = ∑ t ∈ Bset, ∑ ω, ‖term t ω‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [normSq_eq_dot, show ((∑ t ∈ Bset, ∑ ω, ‖term t ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ t ∈ Bset, ((∑ ω, ‖term t ω‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      simp_rw [normSq_eq_dot]
      change star (∑ t ∈ Bset, term t) ⬝ᵥ (∑ t ∈ Bset, term t) = _
      rw [star_sum, sum_dotProduct]; refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single t₁]
      · intro t₂ ht₂ hne
        rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he).symm : t₁.1 ≠ t₂.1) with hlt | hgt
        · exact horth t₁ ht₁ t₂ ht₂ hlt
        · have h := congrArg star (horth t₂ ht₂ t₁ ht₁ hgt)
          rw [star_zero, star_dotProduct, star_star] at h
          exact h
      · intro h; exact absurd ht₁ h
    rw [hpyth]; refine Finset.sum_le_sum fun t ht => ?_
    rw [hterm_push t ht]
    have hiso_t : ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        (propagateFrom P (slots θ) (t.1 + 1) (P.L - (t.1 + 1)) *ᵥ
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
            ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ x_vec h₀ θ t r₀))) ω‖ ^ 2 =
        ∑ ω, ‖(∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ x_vec h₀ θ t r₀) ω‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [normSq_eq_dot, normSq_eq_dot,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
        postOp_adj_mul, Matrix.one_mulVec,
        dot_propagateFrom_eq P (slots θ) (hslot_iso θ) (slotOp_preserves_ne P _ _) (t.1 + 1) (P.L - (t.1 + 1)) _ _
          (hblank_mid_sum t) (hblank_mid_sum t),
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t)ᴴ
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) t),
        midOp_adj_mul, Matrix.one_mulVec]
    rw [hiso_t]
    have hl := devPrefixRef_conjTranspose_sum_mulVec_normSq_le P des t.1
      (fun r₀ => LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ x_vec h₀ θ t r₀)
    have hL_eq : ∑ ω, ‖(∑ r₀ ∈ Rlt t, (LC.lift P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ x_vec h₀ θ t r₀)) ω‖ ^ 2 =
        ∑ ω, ‖(∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ x_vec h₀ θ t r₀) ω‖ ^ 2 := by
      have h1 : ∑ r₀ ∈ Rlt t, (LC.lift P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ x_vec h₀ θ t r₀) =
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            ∑ r₀ ∈ Rlt t, (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀))ᴴ *ᵥ x_vec h₀ θ t r₀ := by
        rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun r₀ _ => ?_
        rw [Matrix.mulVec_mulVec,
          show LC.lift P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) = liftRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) from rfl,
          liftRE_conjTranspose_eq, liftRE_postOp_eq,
          ← Matrix.mulVec_mulVec, ← liftRunRE_conjTranspose_eq]
      rw [h1]; apply Complex.ofReal_injective; rw [normSq_eq_dot, normSq_eq_dot,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
        postOp_adj_mul, Matrix.one_mulVec]
    have hR_eq : ∀ r₀, ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ x_vec h₀ θ t r₀) ω‖ ^ 2 =
        ∑ ω, ‖x_vec h₀ θ t r₀ ω‖ ^ 2 := fun r₀ => by
      apply Complex.ofReal_injective; rw [normSq_eq_dot, normSq_eq_dot,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
        postOp_adj_mul, Matrix.one_mulVec]
    exact (le_of_eq hL_eq.symm).trans (hl.trans_eq (Finset.sum_congr rfl fun r₀ _ => hR_eq r₀))
  -- Step 3: continuity of `x_vec` and `F_sup`.
  have hcont_x_pt : ∀ h₀ t r₀, Continuous (fun θ => ∑ ω, ‖x_vec h₀ θ t r₀ ω‖ ^ 2) := fun h₀ t r₀ => by
    refine continuous_finsetSum _ fun ω _ => ?_
    have hx_eq : ∀ θ, x_vec h₀ θ t r₀ ω =
        ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          (4 ^ k : ℂ)⁻¹ * ∑ ω₁, liftRunRE P (Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) ω ω₁ *
            ∑ ω₂, slots θ t ω₁ ω₂ * ∑ ω₃, liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) ω₂ ω₃ *
              prefDerivV P S p h₀ H θ ψ t.1 ω₃ := fun θ => by
      simp only [x_vec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp_rw [hx_eq]
    exact (continuous_finsetSum _ fun H _ => continuous_const.mul (continuous_finsetSum _ fun ω₁ _ =>
      continuous_const.mul (continuous_finsetSum _ fun ω₂ _ =>
        ((continuous_apply_apply ω₁ ω₂).comp (continuous_slotOp_fn P _ _ (continuous_boxA2_fn S p) (continuous_boxB2_fn S) t)).mul
          (continuous_finsetSum _ fun ω₃ _ => continuous_const.mul
            ((continuous_apply ω₃).comp (continuous_prefDerivV_fn P S p h₀ H ψ t.1)))))).norm.pow 2
  have hcont_x : ∀ h₀, Continuous (fun θ => ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∑ ω, ‖x_vec h₀ θ t r₀ ω‖ ^ 2) := fun h₀ =>
    continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun r₀ _ => hcont_x_pt h₀ t r₀
  -- Step 4: for fixed `h₀`, bound `∫ θ, ∑ t, ∑ r₀, ‖x_vec h₀ θ t r₀‖²`.
  have hbound_h : ∀ h₀ : Fin 2,
      ∫ θ, ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∑ ω, ‖x_vec h₀ θ t r₀ ω‖ ^ 2 ∂(LC.haar2 k) ≤
        64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) * (72000 * HP.β) := by
    intro h₀
    rw [integral_haar2_setThetaV k h₀ _ (hcont_x h₀)]
    let μU : Measure (LC.U (LC.Bits k)) := QIT.unitaryHaarMeasure (a := LC.Bits k)
    let Cbd : ℝ := 64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) * (72000 * HP.β)
    have hpt_θ : ∀ θ : LC.Theta2 k,
        ∫ U, ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∑ ω, ‖x_vec h₀ (setThetaV θ h₀ U) t r₀ ω‖ ^ 2 ∂μU ≤ Cbd := by
      intro θ
      have hU_int : ∀ t r₀, Integrable (fun U : LC.U (LC.Bits k) => ∑ ω, ‖x_vec h₀ (setThetaV θ h₀ U) t r₀ ω‖ ^ 2) μU :=
        fun t r₀ => ((hcont_x_pt h₀ t r₀).comp (continuous_setThetaV θ h₀)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun r₀ _ => hU_int t r₀]
      simp_rw [integral_finsetSum _ fun r₀ _ => hU_int _ r₀]
      let w_vec (g : TC.Dat k × TC.Dat k → ℂ) : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.ℓ) → ℂ :=
        ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.ℓ) *ᵥ
          (supplySqrt (c := TC.Dat k) (2 * HP.ℓ) *ᵥ gaussQ (2 * HP.ℓ) g)
      let bs := supSlotB'_toBSlotData P S hp h₀ θ HP.ℓ
      let rL_sup : TC.Lens (LC.Ref k × SupRem k HP.ℓ) (TC.Dat k) := rL.fst
      have hrL_sup : rL_sup.Lawful := TC.Lens.Lawful.whole.fst.snd.fst
      let S_set (t : Fin P.L) := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t
      let F_term (t : Fin P.L) (r₀ : SampleSeq P.L des) (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
        let Φ := liftSupRE (m := HP.ℓ) P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
          LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1
        let O_ord := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp true 1)
        let F_sup := liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)
        let T_sup := liftSupRE (m := HP.ℓ) P (Tref t r₀ (supplyM g))
        let S_set_sup := LC.slotOp P (LC.Ref k × SupRem k HP.ℓ) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t
        ∑ ω, ‖((T_sup * (O_ord * F_sup)) *ᵥ (S_set_sup *ᵥ Φ)) ω‖ ^ 2
      have hterm_U : ∀ t ∈ Bset, ∀ r₀ ∈ Rlt t,
          ∫ U, ∑ ω, ‖x_vec h₀ (setThetaV θ h₀ U) t r₀ ω‖ ^ 2 ∂μU ≤
            ∫ g, F_term t r₀ g ∂cgaussPi (TC.Dat k × TC.Dat k) := by
        intro t ht r₀ _
        have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2
        obtain ⟨L, _, hL_iso, hL_hist⟩ := exists_supHist_supplyMaps P S p true h₀ θ hc.countB_le ψ t.1 t.2.le
        let Wmap : Matrix (TC.Dat k) (TC.Dat k) ℂ →ₗ[ℂ]
            CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
          { toFun := fun M =>
              liftRunRE P (Ot t * transURef P rL hrL des θ_val t r₀ M * FtRef P rL hrL des HP.a t r₀) *
                S_set t * liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)
            map_add' := fun M₁ M₂ => by
              have h : transURef P rL hrL des θ_val t r₀ (M₁ + M₂) =
                  transURef P rL hrL des θ_val t r₀ M₁ + transURef P rL hrL des θ_val t r₀ M₂ :=
                (transURef_linear P des θ_val t r₀).map_add M₁ M₂
              rw [h, Matrix.mul_add, Matrix.add_mul,
                show ∀ X Y : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
                  liftRunRE P (X + Y) = liftRunRE P X + liftRunRE P Y from fun X Y => by
                    ext a b; simp [liftRunRE, Matrix.kroneckerMap_apply, mul_add],
                Matrix.add_mul, Matrix.add_mul]
            map_smul' := fun c M => by
              have h : transURef P rL hrL des θ_val t r₀ (c • M) =
                  c • transURef P rL hrL des θ_val t r₀ M :=
                (transURef_linear P des θ_val t r₀).map_smul c M
              rw [h, Matrix.mul_smul, Matrix.smul_mul, liftRunRE_smul_eq,
                Matrix.smul_mul, Matrix.smul_mul, RingHom.id_apply] }
        have hx_eq_U : ∀ U : LC.U (LC.Bits k),
            ∑ ω, ‖x_vec h₀ (setThetaV θ h₀ U) t r₀ ω‖ ^ 2 =
            ∑ ω, ‖(∑ a : {H : LC.PIdx k // H ≠ 0},
              Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli a.1)ᵀ) *ᵥ
                supplyHistDeriv L (LC.pauli a.1) (U : Matrix (TC.Dat k) (TC.Dat k) ℂ)) ω‖ ^ 2 := by
          intro U
          let θU := setThetaV θ h₀ U
          have hpair : pairAt θU.V h₀ = U := by
            rcases θ with ⟨⟨G, U'⟩, ⟨⟨V0, V1⟩, W⟩⟩; fin_cases h₀ <;> rfl
          have hset1 : setThetaV θU h₀ 1 = setThetaV θ h₀ 1 := by
            rcases θ with ⟨⟨G, U'⟩, ⟨⟨V0, V1⟩, W⟩⟩; fin_cases h₀ <;> rfl
          have hboxA : LC.boxA2 S p 0 0 0 θU = LC.boxA2 S p 0 0 0 θ := by
            rcases θ with ⟨⟨G, U'⟩, ⟨⟨V0, V1⟩, W⟩⟩; fin_cases h₀ <;> rfl
          have hU_deriv : ∀ H : LC.PIdx k,
              supplyHistDeriv L (LC.pauli H) (U : Matrix (TC.Dat k) (TC.Dat k) ℂ) =
                (LC.flowSign h₀ : ℂ) • prefDerivV P S p h₀ H θU ψ t.1 := fun H => by
            have := supplyHistDeriv_eq_deriv_lt P S p h₀ H θU ψ t.1 t.2.le L (fun U' => by
              have h1 : setThetaV θU h₀ U' = setThetaV θ h₀ U' := by
                rcases θ with ⟨⟨G, U''⟩, ⟨⟨V0, V1⟩, W⟩⟩; fin_cases h₀ <;> rfl
              simpa [h1, hboxA] using hL_hist U')
            rwa [hpair] at this
          have hdrop_sign : ∑ ω, ‖x_vec h₀ θU t r₀ ω‖ ^ 2 =
              ∑ ω, ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                (4 ^ k : ℂ)⁻¹ • (liftRunRE P (Ot t * Tref t r₀ (LC.pauli H)ᵀ * FtRef P rL hrL des HP.a t r₀) *ᵥ
                  (slots θU t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θU ψ t.1)))) ω‖ ^ 2 := by
            classical
            have hx_rew : x_vec h₀ θU t r₀ =
                liftRunRE P (Zt t * Ot t) *ᵥ ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                  (4 ^ k : ℂ)⁻¹ • (liftRunRE P (Tref t r₀ (LC.pauli H)ᵀ * FtRef P rL hrL des HP.a t r₀) *ᵥ
                    (slots θU t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θU ψ t.1))) := by
              dsimp only [x_vec]; rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun H _ => ?_
              rw [Matrix.mulVec_smul]; congr 1
              have hw_s : ∀ ω, (slots θU t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θU ψ t.1)) ω ≠ 0 →
                  envSideOnly P ω.2.2 := fun ω hne => by
                obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
                refine slotOp_preserves_envSide P _ _ t ω ω₁ (left_ne_zero_of_mul h1) ?_
                obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
                have hd := left_ne_zero_of_mul h2; simp only [liftRunRE_apply] at hd
                split_ifs at hd
                · exact (devPrefixRef_preserves_envSide P des t.1 r₀ _ _ hd).mpr
                    (prefDerivV_envSideOnly P S p h₀ H θU ψ t.1 ω₂ (right_ne_zero_of_mul h2))
                · simp at hd
              have hF_s : ∀ ω, (liftRunRE P (Fproj t r₀) *ᵥ (slots θU t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θU ψ t.1))) ω ≠ 0 →
                  envSideOnly P ω.2.2 := fun ω hne => by
                obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
                have hf := left_ne_zero_of_mul h1; simp only [liftRunRE_apply] at hf
                split_ifs at hf
                · exact (hFproj_side t r₀ _ _ hf).mpr (hw_s ω₁ (right_ne_zero_of_mul h1))
                · simp at hf
              have hTF_s : ∀ ω, (liftRunRE P (Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀) *ᵥ (slots θU t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θU ψ t.1))) ω ≠ 0 →
                  envSideOnly P ω.2.2 := fun ω hne => by
                obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
                have ht1 := left_ne_zero_of_mul h1; simp only [liftRunRE_apply] at ht1
                split_ifs at ht1
                · obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using ht1)
                  exact (transURef_preserves_pred P des θ_val t r₀ _ (fun p => envSideOnly P p.2)
                    (fun a A p₁ p₂ h => op1_preserves_envSide_iff P a A p₁ p₂ h) _ _ (left_ne_zero_of_mul hm)).mpr
                    ((hFproj_side t r₀ _ _ (right_ne_zero_of_mul hm)).mpr (hw_s ω₁ (right_ne_zero_of_mul h1)))
                · simp at ht1
              rw [show Pt t * Zt t * Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀ =
                  Zt t * (Pt t * (Tref t r₀ (LC.pauli H)ᵀ * Fproj t r₀)) by
                have hPZ : Pt t * Zt t = Zt t * Pt t := by
                  dsimp only [Pt, Zt]
                  rw [show ordProj k = Matrix.diagonal (fun c => if (ordPart c).isSome then (1 : ℂ) else 0) from rfl,
                    show ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) by
                      ext c' c; simp only [ordSignOp, Matrix.diagonal_apply]; cases ordPart c' <;> by_cases h : c' = c <;> simp [h]]
                  exact envRegOpRE_diag_comm t _ _
                rw [← Matrix.mul_assoc (Pt t), hPZ]; simp only [Matrix.mul_assoc]]
              rw [liftRunRE_mul_eq, liftRunRE_mul_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                envRegOpRE_ordProj_eq_ordPairOp_on_side P t true hpt _ hTF_s,
                liftRunRE_mul_eq, ← Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec _ (liftRunRE P (Zt t)),
                ← liftRunRE_mul_eq, liftRunRE_mul_eq P (Tref t r₀ _),
                show liftRunRE P (Fproj t r₀) *ᵥ _ = liftRunRE P (FtRef P rL hrL des HP.a t r₀) *ᵥ _ from
                  Fproj_eq_FtRef_on_side P des HP.a t r₀ _ hw_s]
              rw [← Matrix.mulVec_mulVec]
            have hOT : ∀ H : LC.PIdx k, Commute (Ot t) (Tref t r₀ (LC.pauli H)ᵀ) := fun H => by
              rw [show Ot t = envRegOpRE t (Matrix.diagonal _) from congrArg (envRegOpRE t) (ordPairOp_one_eq_diagonal true)]
              exact commute_diag_bf_transURef P des t _ (fun c' c h => by
                cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢; rw [h.1]) θ_val t r₀ _
            have hZO_norm : ∀ v, ∑ ω, ‖(liftRunRE P (Zt t * Ot t) *ᵥ v) ω‖ ^ 2 = ∑ ω, ‖(liftRunRE P (Ot t) *ᵥ v) ω‖ ^ 2 := fun v => by
              refine Finset.sum_congr rfl fun ⟨x, r, e⟩ _ => ?_
              rw [liftRunRE_mul_eq, ← Matrix.mulVec_mulVec, liftRunRE_envRegOpRE_eq]
              have hdZ : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
                ext c' c; simp only [ordSignOp, Matrix.diagonal_apply]; cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
              rw [hdZ]
              simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
              rw [Finset.sum_eq_single (x, r, e)]
              · simp only [true_and, if_true, Matrix.diagonal_apply]
                have hO_zero : ordPart (e t) = none → (liftRunRE P (Ot t) *ᵥ v) (x, r, e) = 0 := fun hn => by
                  rw [liftRunRE_envRegOpRE_eq, show ordPairOp true 1 = Matrix.diagonal _ from ordPairOp_one_eq_diagonal true]
                  simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
                  exact Finset.sum_eq_zero fun ω _ => by
                    by_cases hb : x = ω.1 ∧ r = ω.2.1 ∧ Function.update e t none = Function.update ω.2.2 t none
                    · simp only [if_pos hb, Matrix.diagonal_apply]
                      by_cases he : e t = ω.2.2 t
                      · rw [if_pos he, hn]; simp
                      · rw [if_neg he, zero_mul]
                    · simp [hb]
                cases ho : ordPart (e t) with
                | none => rw [show (∑ x_1, liftRunRE P (Ot t) (x, r, e) x_1 * v x_1) = 0 from hO_zero ho]; simp
                | some q =>
                  rcases q with ⟨_, f, _, _⟩
                  rw [norm_mul, show ‖(LC.flowSign f : ℂ)‖ = 1 by fin_cases f <;> simp [LC.flowSign], one_mul]
              · intro ω _ hne
                by_cases hb : x = ω.1 ∧ r = ω.2.1 ∧ Function.update e t none = Function.update ω.2.2 t none
                · simp only [if_pos hb, Matrix.diagonal_apply]
                  have : e t ≠ ω.2.2 t := fun he => hne (Prod.ext hb.1.symm (Prod.ext hb.2.1.symm (funext fun q => by
                    by_cases hq : q = t
                    · exact hq ▸ he.symm
                    · have := congrFun hb.2.2 q; rw [Function.update_of_ne hq, Function.update_of_ne hq] at this; exact this.symm)))
                  simp [this]
                · simp [hb]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hx_rew, hZO_norm, Matrix.mulVec_sum]
            refine congrArg (fun u : _ → ℂ => ∑ ω, ‖u ω‖ ^ 2) (Finset.sum_congr rfl fun H _ => ?_)
            rw [Matrix.mulVec_smul]; congr 1; rw [Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, Matrix.mul_assoc]
          rw [hdrop_sign]
          -- Apply `unVOut P S U h₀ t` (isometry!) and pull it onto `slots θU t`.
          have hunV : ∀ v, ∑ ω, ‖(unVOut P S U h₀ t *ᵥ v) ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
            apply Complex.ofReal_injective; rw [normSq_eq_dot, normSq_eq_dot,
              Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec _ (unVOut P S U h₀ t)ᴴ (unVOut P S U h₀ t),
              unVOut_adj_mul, Matrix.one_mulVec]
          rw [← hunV, Matrix.mulVec_sum]
          have hsign_norm : ∀ (u : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
              ∑ ω, ‖((LC.flowSign h₀ : ℂ) • u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := fun u =>
            Finset.sum_congr rfl fun ω _ => by
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
              fin_cases h₀ <;> simp [LC.flowSign]
          rw [← hsign_norm, Finset.smul_sum]
          have hcomm_U : ∀ H : LC.PIdx k,
              Commute (unVOut P S U h₀ t) (liftRunRE P (Ot t * Tref t r₀ (LC.pauli H)ᵀ * FtRef P rL hrL des HP.a t r₀)) := fun H => by
            classical
            refine commute_unVOut_liftRunRE P S U h₀ t _ fun p₁ p₂ hne => ?_
            obtain ⟨pm, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hne)
            obtain ⟨pm2, _, hm2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul hm)
            have hO_i : isOrdB t p₁.2 ↔ isOrdB t pm2.2 := by
              have h' := left_ne_zero_of_mul hm2
              rw [show Ot t = envRegOpRE t (Matrix.diagonal _) from congrArg (envRegOpRE t) (ordPairOp_one_eq_diagonal true)] at h'
              simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply] at h'
              by_cases he : p₁.2 = pm2.2; · rw [he]
              · split_ifs at h' with h1 h2 h3
                · exfalso; exact he (funext fun q => by
                    by_cases hq : q = t
                    · rw [hq]; exact h3
                    · have := congrFun h2 q; rw [Function.update_of_ne hq, Function.update_of_ne hq] at this; exact this)
                all_goals simp at h'
            have hT_i := transURef_preserves_pred P des θ_val t r₀ _ (fun p => isOrdB t p.2)
              (fun a A q₁ q₂ h => by
                cases a with
                | out => exfalso; exact h (by
                    simp [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
                      TC.Lens.link, TC.Lens.empty, TC.Lens.fst, TC.Lens.snd])
                | _ => exact op1_preserves_isOrdB_iff t _ (by simp) A q₁ q₂ h)
              pm2 pm (right_ne_zero_of_mul hm2)
            have hF_i : isOrdB t pm.2 ↔ isOrdB t p₂.2 := by
              have hf := right_ne_zero_of_mul hm; unfold FtRef at hf; simp only [Matrix.sum_apply] at hf
              obtain ⟨s, hs, hns⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
              have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
              simp only [Matrix.smul_apply, smul_eq_mul] at hns
              obtain ⟨p3, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using right_ne_zero_of_mul hns)
              obtain ⟨p4, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h3)
              obtain ⟨p5, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using left_ne_zero_of_mul h4)
              have hEst : isOrdB t p3.2 ↔ isOrdB t p₂.2 := by
                have he0 := right_ne_zero_of_mul h3; rw [EstSample_eq_pauli_sum (TC.Regs.refEnv rL hrL) des P.pattern HP.a hst r₀] at he0
                simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at he0
                obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he0)
                obtain ⟨px, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hQ)
                exact (op1_preserves_isOrdB_iff t (.slotOut s) (by simp) _ _ _ (left_ne_zero_of_mul hx)).trans
                  (op1_preserves_isOrdB_iff t (.slotOut t) (by simp) _ _ _ (right_ne_zero_of_mul hx))
              have hJi : isOrdB t p4.2 ↔ isOrdB t p3.2 := by
                have hj0 := right_ne_zero_of_mul h4; rw [Ji_eq_pauli_sum (TC.Regs.refEnv rL hrL) des P.pattern HP.a s r₀ (by simp)] at hj0
                simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at hj0
                obtain ⟨Q, _, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj0)
                obtain ⟨px, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mul_apply] using hQ)
                exact (op1_preserves_isOrdB_iff t .ref (by simp) _ _ _ (left_ne_zero_of_mul hx)).trans
                  (op1_preserves_isOrdB_iff t (.slotIn s) (by simp) _ _ _ (right_ne_zero_of_mul hx))
              have hd1 : p5.2 t = p4.2 t := by
                have h' := right_ne_zero_of_mul h5; simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at h'
                split_ifs at h' with h1' h2'
                · have := congrFun h2' t; rw [Function.update_of_ne hst.symm, Function.update_of_ne hst.symm] at this; exact this
                all_goals simp at h'
              have hd2 : pm.2 t = p5.2 t := by
                have h' := left_ne_zero_of_mul h5; simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at h'
                split_ifs at h' with h1' h2'
                · have := congrFun h2' t; rw [Function.update_of_ne hst.symm, Function.update_of_ne hst.symm] at this; exact this
                all_goals simp at h'
              rw [isOrdB, hd2, hd1]; exact hJi.trans hEst
            exact hO_i.trans (hT_i.trans hF_i)
          refine congrArg (fun u : _ → ℂ => ∑ ω, ‖u ω‖ ^ 2) ?_
          have hbij : ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                unVOut P S U h₀ t *ᵥ ((4 ^ k : ℂ)⁻¹ • (liftRunRE P (Ot t * Tref t r₀ (LC.pauli H)ᵀ * FtRef P rL hrL des HP.a t r₀) *ᵥ
                  (slots θU t *ᵥ (liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ prefDerivV P S p h₀ H θU ψ t.1)))) =
              ∑ a : {H : LC.PIdx k // H ≠ 0},
                (LC.flowSign h₀ : ℂ) • (Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli a.1)ᵀ) *ᵥ
                  supplyHistDeriv L (LC.pauli a.1) (U : Matrix (TC.Dat k) (TC.Dat k) ℂ)) := by
            refine Finset.sum_bij (fun H hH => ⟨H, (Finset.mem_erase.mp hH).1⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨H, hH⟩ _ => ⟨H, Finset.mem_erase.2 ⟨hH, Finset.mem_univ _⟩, rfl⟩)
              fun H _ => ?_
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hcomm_U H).eq, ← Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec _ (unVOut P S U h₀ t),
              show unVOut P S U h₀ t * slots θU t = S_set t by
                simpa [slots, hpair, hset1, hboxA, S_set] using unVOut_mul_slotOp P S p θU h₀ hpt]
            rw [hU_deriv H, Matrix.mulVec_smul, smul_smul]
            have hcard_c : ((Fintype.card (TC.Dat k) : ℂ) ^ 2) = (4 ^ k : ℂ) := by
              exact_mod_cast hcard_sq
            have hW_eq : Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli H)ᵀ) =
                (4 ^ k : ℂ)⁻¹ • (liftRunRE P (Ot t * Tref t r₀ (LC.pauli H)ᵀ * FtRef P rL hrL des HP.a t r₀) *
                  S_set t * liftRunRE P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) := by
              rw [Wmap.map_smul, hcard_c]; rfl
            rw [hW_eq, Matrix.smul_mulVec, smul_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 1; fin_cases h₀ <;> simp [LC.flowSign]
          rw [← Finset.smul_sum, hbij, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_smul, show ((LC.flowSign h₀ : ℂ) * (LC.flowSign h₀ : ℂ)) = 1 by fin_cases h₀ <;> norm_num [LC.flowSign], one_smul]
        simp_rw [hx_eq_U]
        have hpauli_tr : ∀ a : {H : LC.PIdx k // H ≠ 0}, (LC.pauli a.1).trace = 0 := fun ⟨H, hH⟩ => by
          have h0 := LC.trace_pauli_mul (k := k) 0 H
          rw [LC.pauli_zero, Matrix.one_mul, if_neg hH.symm] at h0; exact h0
        have heq_d := eq_deriv_pauli L (fun a : {H : LC.PIdx k // H ≠ 0} => LC.pauli a.1)
          hpauli_tr (pauli_nonzero_comp k) Wmap
        refine heq_d.trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)))
        -- Reindex `∑ y` via `supOmegaEquiv P k HP.ℓ` and pull out `T_sup`, then swap `S_set_sup → supSlotMatrixB'`.
        have hreind : ∑ y, ‖(supplyIso (fun c_cnt => Wmap (supplyM g) * L c_cnt) *ᵥ w_vec g) y‖ ^ 2 =
            ∑ ω, ‖((liftSupRE (m := HP.ℓ) P (Ot t * Tref t r₀ (supplyM g) * FtRef P rL hrL des HP.a t r₀) *
              LC.slotOp P (LC.Ref k × SupRem k HP.ℓ) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t *
              liftSupRE (m := HP.ℓ) P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀)) *ᵥ
              LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1) ω‖ ^ 2 := by
          rw [← Equiv.sum_comp (supOmegaEquiv P k HP.ℓ).symm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          congr 2
          rcases ω with ⟨x, ⟨r, sr⟩, e⟩
          rw [supplyIso_mul_left]; dsimp only [supOmegaEquiv, Equiv.symm, Equiv.coe_fn_mk]
          have hL_eq : ∀ ω', (supplyIso L *ᵥ w_vec g) ⟨sr.1, (ω', sr.2)⟩ =
              LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1 (ω'.1, (ω'.2.1, sr), ω'.2.2) :=
            fun ω' => (hL_iso (w_vec g) (ω'.1, (ω'.2.1, sr), ω'.2.2)).symm
          rw [Finset.sum_congr rfl fun ω' _ => by rw [hL_eq ω']]
          let A := Ot t * Tref t r₀ (supplyM g) * FtRef P rL hrL des HP.a t r₀
          let Dmat := LAppDerivUVAux.devPrefixRef P.L des t.1 r₀
          have hstep1 : ∑ ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                Wmap (supplyM g) (x, r, e) ω' *
                  LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1 (ω'.1, (ω'.2.1, sr), ω'.2.2) =
              ((liftRunRE P A * S_set t) *ᵥ (liftRunRE P Dmat *ᵥ
                fun ω'' => LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1 (ω''.1, (ω''.2.1, sr), ω''.2.2))) (x, r, e) := by
            rw [Matrix.mulVec_mulVec]; rfl
          dsimp only [S_set] at hstep1
          have hD_eq : ∀ ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              (liftRunRE P Dmat *ᵥ fun ω'' =>
                LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1
                  (ω''.1, (ω''.2.1, sr), ω''.2.2)) ω' =
              (liftSupRE (m := HP.ℓ) P Dmat *ᵥ
                LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1)
                (ω'.1, (ω'.2.1, sr), ω'.2.2) := fun ω' => by
            let emb : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) →
                LC.Omega P (LC.Ref k × SupRem k HP.ℓ) (LC.Lab2 k) (LC.Lab2 k) :=
              fun q => (q.1, (q.2.1, sr), q.2.2)
            simp only [Matrix.mulVec, dotProduct, liftSupRE, liftRunRE, Matrix.of_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply]
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun q₁ _ q₂ _ he => by
                rcases q₁ with ⟨x₁, r₁, e₁⟩; rcases q₂ with ⟨x₂, r₂, e₂⟩
                simp only [emb, Prod.mk.injEq] at he
                exact Prod.ext he.1 (Prod.ext he.2.1.1 he.2.2))]
              exact Finset.sum_congr rfl fun _ _ => by simp [emb]
            · intro ⟨x', ⟨r', s'⟩, e'⟩ _ hnot
              have hne : sr ≠ s' := fun hs => hnot (Finset.mem_image.2 ⟨(x', r', e'), Finset.mem_univ _, by subst hs; rfl⟩)
              simp [hne]
          rw [hstep1, show (liftRunRE P Dmat *ᵥ fun ω'' =>
              LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1
                (ω''.1, (ω''.2.1, sr), ω''.2.2)) =
            fun ω' => (liftSupRE (m := HP.ℓ) P Dmat *ᵥ
              LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1)
              (ω'.1, (ω'.2.1, sr), ω'.2.2) from funext hD_eq]
          refine (liftSupRE_slotOp P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t A
            (liftSupRE (m := HP.ℓ) P Dmat *ᵥ
              LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) t.1)
            x sr (r, e)).symm.trans ?_
          rw [Matrix.mulVec_mulVec]
        change ∑ y, ‖(supplyIso (fun c_cnt => Wmap (supplyM g) * L c_cnt) *ᵥ w_vec g) y‖ ^ 2 = _
        rw [hreind]; dsimp only [F_term]
        have hOT : Ot t * Tref t r₀ (supplyM g) = Tref t r₀ (supplyM g) * Ot t := by
          rw [show Ot t = envRegOpRE t (Matrix.diagonal _) from congrArg (envRegOpRE t) (ordPairOp_one_eq_diagonal true)]
          exact (commute_diag_bf_transURef P des t _ (fun c' c h => by
            cases hc1 : ordPart c' <;> cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢; rw [h.1]) θ_val t r₀ _).eq
        refine congrArg (fun u : LC.Omega P (LC.Ref k × SupRem k HP.ℓ) (LC.Lab2 k) (LC.Lab2 k) → ℂ => ∑ ω, ‖u ω‖ ^ 2) ?_
        rw [show Ot t * Tref t r₀ (supplyM g) * FtRef P rL hrL des HP.a t r₀ =
            Tref t r₀ (supplyM g) * (Ot t * FtRef P rL hrL des HP.a t r₀) by rw [hOT, Matrix.mul_assoc],
          liftSupRE_mul, liftSupRE_mul, liftSupRE_envRegOpRE, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      -- Pointwise bound on `F_term t r₀ g` and integrability w.r.t. `cgaussPi`.
      let μG := cgaussPi (TC.Dat k × TC.Dat k)
      have hF_bd_sum : ∀ g : TC.Dat k × TC.Dat k → ℂ,
          ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, F_term t r₀ g ≤
            64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) *
              (supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g * ‖supplyM g‖ ^ 2) := fun g => by
        let wg := w_vec g
        let ψg := supInitVec HP.ℓ ψ wg
        have hψg_norm : ∑ x, ‖ψg x‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g := by
          rw [Fintype.sum_prod_type]
          calc ∑ i, ∑ rs : LC.Ref k × SupRem k HP.ℓ, ‖ψg (i, rs)‖ ^ 2
              = ∑ i, ∑ r, ∑ sr : SupRem k HP.ℓ, ‖ψg (i, (r, sr))‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
            _ = ∑ i, ∑ r, ‖ψ (i, r)‖ ^ 2 * ∑ v, ‖wg v‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
                rw [Fintype.sum_sigma]
                rw [Finset.sum_eq_single ⟨0, Nat.succ_pos HP.ℓ⟩]
                · simp [ψg, supInitVec, norm_mul, mul_pow, ← Finset.mul_sum]
                · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by
                    by_cases h0 : c.1 = 0
                    · exact absurd (Fin.ext h0) hc
                    · simp [ψg, supInitVec, Fin.ext_iff, h0]
                · intro h; exact absurd (Finset.mem_univ _) h
            _ = (∑ x, ‖ψ x‖ ^ 2) * (∑ v, ‖wg v‖ ^ 2) := by
                simp_rw [← Finset.sum_mul, Fintype.sum_prod_type]
            _ = ∑ v, ‖wg v‖ ^ 2 := by rw [normSq_basisInput_eq_one S false, one_mul]
            _ = supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g := by
                apply Complex.ofReal_injective; rw [normSq_eq_dot, Matrix.star_mulVec,
                  ← Matrix.dotProduct_mulVec,
                  Matrix.mulVec_mulVec _
                    (ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.ℓ))ᴴ
                    (ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.ℓ)),
                  ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec, ← normSq_eq_dot]
                rfl
        have hterm_g : ∀ t ∈ Bset, ∀ r₀ ∈ Rlt t,
            F_term t r₀ g ≤
              64 * ‖supplyM g‖ ^ 2 *
                ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                    (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1))) ω‖ ^ 2 := by
          intro t ht r₀ _; have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2
          dsimp only [F_term]
          have hT_norm : ‖Tref t r₀ (supplyM g)‖ ≤ 8 * ‖supplyM g‖ :=
            norm_transURef_le P rL hrL des HP hk hL_le (by linarith) t r₀ (supplyM g)
          let Φ := liftSupRE (m := HP.ℓ) P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) *ᵥ
            LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) ψg t.1
          have hdrop_T := sum_normSq_liftSupRE_mulVec_le (m := HP.ℓ) P (Tref t r₀ (supplyM g))
            ((envRegOp t (ordPairOp true 1) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
              (LC.slotOp P (LC.Ref k × SupRem k HP.ℓ) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t *ᵥ Φ))
          have hsq_T : ‖Tref t r₀ (supplyM g)‖ ^ 2 ≤ 64 * ‖supplyM g‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hT_norm 2; linarith
          have hΦ_blank : ∀ ω, Φ ω ≠ 0 → ω.2.2 t = none := fun ω hne => by
            have hbl : ∀ (j : Fin P.L) ω' ω'', supSlotMatrix P S p true h₀ θ HP.ℓ j ω' ω'' ≠ 0 →
                ∀ q : Fin P.L, q ≠ j → ω'.2.2 q = ω''.2.2 q := fun j ω' ω'' hne' q hqj => by
              simp only [supSlotMatrix, Matrix.of_apply] at hne'
              by_cases hbase : ω'.1.2 = ω''.1.2 ∧ ω'.2.1.1 = ω''.2.1.1 ∧ ω''.2.2 j = none ∧
                  Function.update ω'.2.2 j none = Function.update ω''.2.2 j none
              · simpa [hqj] using congrFun hbase.2.2.2 q
              · rw [if_neg hbase] at hne'; exact absurd rfl hne'
            obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Φ, Matrix.mulVec, dotProduct] using hne)
            have hd := left_ne_zero_of_mul h1; simp only [liftSupRE, Matrix.of_apply] at hd
            split_ifs at hd
            · by_cases ht0 : t.1 = 0
              · rw [ht0, devPrefixRef_zero_eq_one] at hd
                simp only [Matrix.one_apply, Prod.mk.injEq] at hd
                split_ifs at hd with heq
                · rw [heq.2]
                  exact historyWith_blank_ge P (supSlotMatrix P S p true h₀ θ HP.ℓ) hbl ψg t.1 ω₁ (right_ne_zero_of_mul h1) t le_rfl
                · simp at hd
              · rw [suppLERE_devPrefixRef P.L des t.1 r₀ ω.2.1.1 ω₁.2.1.1 ω.2.2 ω₁.2.2] at hd
                split_ifs at hd with hall
                · rw [hall t (by omega)]
                  exact historyWith_blank_ge P (supSlotMatrix P S p true h₀ θ HP.ℓ) hbl ψg t.1 ω₁ (right_ne_zero_of_mul h1) t le_rfl
                · simp at hd
            · simp at hd
          have hΦ_lt : ∀ ω, Φ ω ≠ 0 → (ω.2.1.2.1 : ℕ) < HP.ℓ := fun ω hne => by
            obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Φ, Matrix.mulVec, dotProduct] using hne)
            have hd := left_ne_zero_of_mul h1
            simp only [liftSupRE, Matrix.of_apply] at hd
            by_cases hxs : ω.1 = ω₁.1 ∧ ω.2.1.2 = ω₁.2.1.2
            · rw [hxs.2]
              exact lt_of_le_of_lt (supSlot_history_counter_le P S p h₀ θ ψ wg t.1 ω₁ (right_ne_zero_of_mul h1))
                (lt_of_lt_of_le (countSideBefore_lt_of_eq (k := k) P hpt) hc.countB_le)
            · rw [if_neg hxs] at hd
              exact absurd rfl hd
          have hF_ind := FtRef_indep_u P des HP.a t r₀
          have hswap := normSq_envRegOpRE_F_slotOp_eq_supSlotB' P S p h₀ θ HP.ℓ hpt
            (FtRef P rL hrL des HP.a t r₀) hF_ind.1 hF_ind.2 Φ hΦ_blank hΦ_lt
          have hΦ_eq : Φ = genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1 :=
            historyWith_supSlot_eq_genRecHistory P S des hp h₀ θ hc.countB_le ψ wg r₀ t.1 t.2.le
          have hOF_comm : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp true 1))
              (liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)) := by
            rw [← liftSupRE_envRegOpRE]
            show liftSupRE (m := HP.ℓ) P (envRegOpRE t (ordPairOp true 1)) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀) =
              liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀) * liftSupRE (m := HP.ℓ) P (envRegOpRE t (ordPairOp true 1))
            rw [← liftSupRE_mul, ← liftSupRE_mul,
              (commute_envRegOpRE_ordPairOp_true_Ft P des HP.a t r₀).eq]
          have hF_cfg_eq : liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀) =
              FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ :=
            liftSupRE_FtRef_eq_FtCfg (m := HP.ℓ) P des HP.a t r₀
          have h1_le : ∑ ω, ‖((liftSupRE (m := HP.ℓ) P (Tref t r₀ (supplyM g)) *
                  (envRegOp t (ordPairOp true 1) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀))) *ᵥ
                  (LC.slotOp P (LC.Ref k × SupRem k HP.ℓ) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t *ᵥ Φ)) ω‖ ^ 2
              ≤ ‖Tref t r₀ (supplyM g)‖ ^ 2 *
                  ∑ ω, ‖((envRegOp t (ordPairOp true 1) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                    (LC.slotOp P (LC.Ref k × SupRem k HP.ℓ) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t *ᵥ Φ)) ω‖ ^ 2 := by
            rw [← Matrix.mulVec_mulVec]; exact hdrop_T
          have h2_le : ‖Tref t r₀ (supplyM g)‖ ^ 2 *
                ∑ ω, ‖((envRegOp t (ordPairOp true 1) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                  (LC.slotOp P (LC.Ref k × SupRem k HP.ℓ) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ 1)) t *ᵥ Φ)) ω‖ ^ 2
              ≤ (64 * ‖supplyM g‖ ^ 2) *
                ∑ ω, ‖((envRegOp t (ordPairOp true 1) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                  (supSlotMatrixB' P S p h₀ θ HP.ℓ t *ᵥ Φ)) ω‖ ^ 2 := by
            dsimp only [liftSupRE]; rw [hswap]; exact mul_le_mul_of_nonneg_right hsq_T (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have h3_eq : (64 * ‖supplyM g‖ ^ 2) *
                ∑ ω, ‖((envRegOp t (ordPairOp true 1) * liftSupRE (m := HP.ℓ) P (FtRef P rL hrL des HP.a t r₀)) *ᵥ
                  (supSlotMatrixB' P S p h₀ θ HP.ℓ t *ᵥ Φ)) ω‖ ^ 2
              = 64 * ‖supplyM g‖ ^ 2 *
                ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                    (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1))) ω‖ ^ 2 := by
            rw [hOF_comm.eq, hF_cfg_eq, ← Matrix.mulVec_mulVec, hΦ_eq, hpt]; rfl
          exact h1_le.trans (h2_le.trans_eq h3_eq)
        have hcost : ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t,
            ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1))) ω‖ ^ 2 ≤
            supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) := by
          set d := supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g
          by_cases hd : d = 0
          · have hψ0 : ψg = 0 := by
              funext x; by_contra hne
              have : 0 < ∑ y, ‖ψg y‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, by positivity⟩
              linarith [hψg_norm, hd]
            have hhist0 : ∀ t r₀, genDevHistory P (sampleDevice P.L des) bs ψg r₀ t = 0 := fun t r₀ => by
              induction t with
              | zero => funext ω; simp [genDevHistory, LC.historyWith_zero, LC.initVec, hψ0]
              | succ t ih =>
                by_cases ht : t < P.L
                · rw [genDevHistory, LC.historyWith_succ P _ _ ht, show LC.historyWith P _ ψg t = 0 from ih]; simp
                · rw [genDevHistory, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
            simp_rw [hhist0, Matrix.mulVec_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
              Finset.sum_const_zero, hd, zero_mul, le_refl]
          · have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ _) (Ne.symm hd)
            let ψn := ((Real.sqrt d)⁻¹ : ℂ) • ψg
            have hψn_norm : ∑ x, ‖ψn x‖ ^ 2 = 1 := by
              simp_rw [ψn, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
                ← Finset.mul_sum, hψg_norm, inv_mul_cancel₀ hd_pos.ne']
            have hcf := costtwo_F_gen_prefix P rL_sup hrL_sup des HP hL_le hlam S hp 0 0 θ bs ψn hψn_norm
            have hhist_smul : ∀ t r₀, genDevHistory P (sampleDevice P.L des) bs ψn r₀ t =
                ((Real.sqrt d)⁻¹ : ℂ) • genDevHistory P (sampleDevice P.L des) bs ψg r₀ t := fun t r₀ => by
              induction t with
              | zero => funext ω; simp only [genDevHistory, LC.historyWith_zero, LC.initVec, ψn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
              | succ t ih =>
                by_cases ht : t < P.L
                · rw [genDevHistory, genDevHistory, LC.historyWith_succ P _ _ ht, LC.historyWith_succ P _ _ ht,
                    show LC.historyWith P (genDevSlot P (sampleDevice P.L des) bs r₀) ψn t =
                      ((Real.sqrt d)⁻¹ : ℂ) • LC.historyWith P (genDevSlot P (sampleDevice P.L des) bs r₀) ψg t from ih,
                    Matrix.mulVec_smul, Matrix.mulVec_smul]
                · rw [genDevHistory, genDevHistory, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht),
                    LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
            have hsc : ∀ t r₀,
                ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                    (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψn r₀ t.1))) ω‖ ^ 2 =
                d⁻¹ * ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                    (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1))) ω‖ ^ 2 := fun t r₀ => by
              rw [hhist_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
              simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
                ← Finset.mul_sum]
            have hcf' : d⁻¹ * ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t,
                ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                    (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1))) ω‖ ^ 2 ≤
                2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2) := by
              simpa only [hsc, ← Finset.mul_sum] using hcf
            calc ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, _
                = d * (d⁻¹ * ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, _) := by rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
              _ ≤ d * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) := mul_le_mul_of_nonneg_left hcf' hd_pos.le
        calc ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, F_term t r₀ g
            ≤ 64 * ‖supplyM g‖ ^ 2 * ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t,
                ∑ ω, ‖(FtCfg TC.Lens.empty rL_sup TC.Lens.Lawful.empty hrL_sup des P.pattern HP.a t r₀ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.ℓ) t (ordPairOp (P.pattern t) 1) *ᵥ
                    (bs.slotOps t *ᵥ genDevHistory P (sampleDevice P.L des) bs ψg r₀ t.1))) ω‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht => ?_
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r₀ hr₀ => hterm_g t ht r₀ hr₀
          _ ≤ 64 * ‖supplyM g‖ ^ 2 * (supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2))) :=
              mul_le_mul_of_nonneg_left hcost (by positivity)
          _ = 64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) * (supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g * ‖supplyM g‖ ^ 2) := by ring
      have hdom_int : Integrable (fun g : TC.Dat k × TC.Dat k → ℂ =>
          supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g * ‖supplyM g‖ ^ 2) μG := by
        have h1 := integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.ℓ) 2
        have hmeas : Measurable (fun g : TC.Dat k × TC.Dat k → ℂ =>
            ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g)) :=
          (continuous_supplyDensity (c := TC.Dat k) (2 * HP.ℓ)).measurable.ennreal_ofReal
        rw [supplyMeasure_eq_withDensity] at h1
        change Integrable (fun g => ‖supplyM g‖ ^ 2)
          (μG.withDensity fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g)) at h1
        rw [integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
        simpa only [smul_eq_mul, ENNReal.toReal_ofReal (supplyDensity_nonneg _ _)] using h1
      have hF_cont : ∀ t r₀, Continuous (F_term t r₀) := fun t r₀ => by
        have hcont_w : Continuous w_vec := continuous_pi fun v =>
          continuous_finsetSum _ fun q _ => continuous_const.mul
            (continuous_finsetSum _ fun q' _ => continuous_const.mul (continuous_gaussQ (2 * HP.ℓ) q'))
        have hcont_M : ∀ a b : TC.Dat k, Continuous (fun g : TC.Dat k × TC.Dat k → ℂ => supplyM (c := TC.Dat k) g a b) := fun a b => by
          simp only [supplyM, Matrix.smul_apply, Matrix.sub_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
          refine continuous_const.mul (Continuous.sub ?_ ((continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)).mul continuous_const))
          · simp only [gaussD, Matrix.mul_apply, Matrix.conjTranspose_apply]
            exact continuous_finsetSum _ fun x _ => (continuous_apply (a, x)).mul (continuous_star.comp (continuous_apply (b, x)))
          · simp only [gaussD, Matrix.mul_apply, Matrix.conjTranspose_apply]
            exact continuous_finsetSum _ fun y _ => (continuous_apply (x, y)).mul (continuous_star.comp (continuous_apply (x, y)))
        have hcont_T : ∀ p₁ p₂, Continuous (fun g : TC.Dat k × TC.Dat k → ℂ => Tref t r₀ (supplyM g) p₁ p₂) := fun p₁ p₂ => by
          have hexp : ∀ g : TC.Dat k × TC.Dat k → ℂ, Tref t r₀ (supplyM g) p₁ p₂ =
              ∑ a : TC.Dat k, ∑ b : TC.Dat k, supplyM g a b * Tref t r₀ (Matrix.single a b 1) p₁ p₂ := fun g => by
            have hM : supplyM g = ∑ a : TC.Dat k, ∑ b : TC.Dat k, supplyM g a b • Matrix.single a b 1 := by
              ext a' b'; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
              rw [Finset.sum_eq_single a']
              · rw [Finset.sum_eq_single b']
                · simp
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            let hL := transURef_linear P des θ_val t r₀
            calc Tref t r₀ (supplyM g) p₁ p₂
                = hL (∑ a, ∑ b, supplyM g a b • Matrix.single a b 1) p₁ p₂ := by rw [← hM]; rfl
              _ = ∑ a, ∑ b, supplyM g a b * Tref t r₀ (Matrix.single a b 1) p₁ p₂ := by
                  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
          simp_rw [hexp]
          exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hcont_M a b).mul continuous_const
        have hcont_hist : ∀ n (ω), Continuous (fun g => LC.historyWith P (supSlotMatrix P S p true h₀ θ HP.ℓ) (supInitVec HP.ℓ ψ (w_vec g)) n ω) := fun n => by
          induction n with
          | zero => intro ω; simp only [LC.historyWith_zero, LC.initVec]
                    split_ifs
                    · exact continuous_finsetSum _ fun i _ => continuous_const.mul (by
                        dsimp only [supInitVec]; split_ifs
                        · exact continuous_const.mul ((continuous_apply _).comp hcont_w)
                        · exact continuous_const)
                    · exact continuous_const
          | succ n ih =>
            intro ω; by_cases hn : n < P.L
            · simp_rw [LC.historyWith_succ P _ _ hn, Matrix.mulVec, dotProduct]
              exact continuous_finsetSum _ fun ω₁ _ => continuous_const.mul
                (continuous_finsetSum _ fun ω₂ _ => continuous_const.mul (ih ω₂))
            · simp_rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih ω
        refine continuous_finsetSum _ fun ω _ => ?_
        simp only [F_term, Matrix.mulVec, dotProduct]
        exact (continuous_finsetSum _ fun ω₁ _ =>
          (continuous_finsetSum _ fun ω₂ _ =>
            (show Continuous (fun g => liftSupRE (m := HP.ℓ) P (Tref t r₀ (supplyM g)) ω ω₂) by
              dsimp only [liftSupRE, Matrix.of_apply]; split_ifs
              · exact hcont_T _ _
              · exact continuous_const).mul continuous_const).mul
          (continuous_finsetSum _ fun ω₃ _ => continuous_const.mul
            (continuous_finsetSum _ fun ω₄ _ =>
              (show Continuous (fun _ => liftSupRE (m := HP.ℓ) P (LAppDerivUVAux.devPrefixRef P.L des t.1 r₀) ω₃ ω₄) from continuous_const).mul
              (hcont_hist t.1 ω₄)))).norm.pow 2
      have hF_int : ∀ t ∈ Bset, ∀ r₀ ∈ Rlt t, Integrable (F_term t r₀) μG := fun t ht r₀ hr₀ => by
        refine (hdom_int.const_mul (64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)))).mono'
          (hF_cont t r₀).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hle1 : F_term t r₀ g ≤ ∑ t' ∈ Bset, ∑ r₀' ∈ Rlt t', F_term t' r₀' g :=
          (Finset.single_le_sum (f := fun r₀' => F_term t r₀' g) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr₀).trans
            (Finset.single_le_sum (f := fun t' => ∑ r₀' ∈ Rlt t', F_term t' r₀' g)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ht)
        exact hle1.trans (hF_bd_sum g)
      calc ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∫ U, ∑ ω, ‖x_vec h₀ (setThetaV θ h₀ U) t r₀ ω‖ ^ 2 ∂μU
          ≤ ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∫ g, F_term t r₀ g ∂μG :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun r₀ hr₀ => hterm_U t ht r₀ hr₀
        _ = ∫ g, ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, F_term t r₀ g ∂μG := by
            calc ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∫ g, F_term t r₀ g ∂μG
                = ∑ t ∈ Bset, ∫ g, ∑ r₀ ∈ Rlt t, F_term t r₀ g ∂μG :=
                  Finset.sum_congr rfl fun t ht => (integral_finsetSum _ fun r₀ hr₀ => hF_int t ht r₀ hr₀).symm
              _ = ∫ g, ∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, F_term t r₀ g ∂μG :=
                  (integral_finsetSum _ fun t ht => integrable_finsetSum _ fun r₀ hr₀ => hF_int t ht r₀ hr₀).symm
        _ ≤ ∫ g, 64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) *
              (supplyDensity (c := TC.Dat k) (2 * HP.ℓ) g * ‖supplyM g‖ ^ 2) ∂μG :=
            integral_mono (integrable_finsetSum _ fun t ht => integrable_finsetSum _ fun r₀ hr₀ => hF_int t ht r₀ hr₀)
              (hdom_int.const_mul _) hF_bd_sum
        _ = 64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) *
              ∫ g, ‖supplyM g‖ ^ 2 ∂supplyMeasure (c := TC.Dat k) (2 * HP.ℓ) := by
            dsimp only [μG, supplyDensity]
            rw [integral_const_mul, integral_supplyMeasure]
        _ ≤ 64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) *
              (72000 * ((HP.ℓ : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2)) := by
            have := cs.lam_pos
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact integral_sq_supplyM_le (c := TC.Dat k) hm_sq
        _ = Cbd := by
            dsimp only [Cbd]
            have hcard_p : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
              exact_mod_cast hcard_sq
            rw [hcard_p, HP.hℓ]; field_simp [show (4 : ℝ) ^ k ≠ 0 by positivity]
    have hint_inner := integrable_inner_setThetaV k h₀ _ (hcont_x h₀)
    calc ∫ θ, _ ∂(LC.haar2 k)
        ≤ ∫ _θ, Cbd ∂(LC.haar2 k) := integral_mono hint_inner (integrable_const Cbd) hpt_θ
      _ = Cbd := by simp
  -- Step 5: combine `h₀ = 0, 1` with `‖f_h 0 + f_h 1‖² ≤ 2 ‖f_h 0‖² + 2 ‖f_h 1‖²`.
  have hint := (integrable_derivVG_terms P S des HP.a p).1
  have hpt : ∀ θ, ∑ ω, ‖derivDV_lt P S des HP.a θ_val p θ ω‖ ^ 2 ≤
      2 * (∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∑ ω, ‖x_vec 0 θ t r₀ ω‖ ^ 2) +
      2 * (∑ t ∈ Bset, ∑ r₀ ∈ Rlt t, ∑ ω, ‖x_vec 1 θ t r₀ ω‖ ^ 2) := fun θ => by
    have h1 : ∑ ω, ‖derivDV_lt P S des HP.a θ_val p θ ω‖ ^ 2 ≤
        2 * ∑ ω, ‖f_h 0 θ ω‖ ^ 2 + 2 * ∑ ω, ‖f_h 1 θ ω‖ ^ 2 := by
      have h2_le : ∀ (a b : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          ∑ ω, ‖(a + b) ω‖ ^ 2 ≤ 2 * ∑ ω, ‖a ω‖ ^ 2 + 2 * ∑ ω, ‖b ω‖ ^ 2 := fun a b => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have ha : ‖(a + b) ω‖ ≤ ‖a ω‖ + ‖b ω‖ := norm_add_le _ _
        have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith [sq_nonneg (‖a ω‖ - ‖b ω‖)]
      rw [hsplit_h θ]
      exact h2_le (f_h 0 θ) (f_h 1 θ)
    linarith [hstep_le 0 θ, hstep_le 1 θ]
  have hint0 := (hcont_x 0).integrable_of_hasCompactSupport (μ := LC.haar2 k) (HasCompactSupport.of_compactSpace _)
  have hint1 := (hcont_x 1).integrable_of_hasCompactSupport (μ := LC.haar2 k) (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono hint ((hint0.const_mul 2).add (hint1.const_mul 2)) hpt
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (hint0.const_mul 2) (hint1.const_mul 2), integral_const_mul, integral_const_mul] at hm
  have h0 := hbound_h 0
  have h1 := hbound_h 1
  have hc_le : (2 * (2 * (64 * (2 * (10 : ℝ) ^ 16 * 72000)))) ≤ (10 : ℝ) ^ 24 := by norm_num
  have hpos : 0 ≤ HP.β * HP.b ^ 2 / cs.lam := div_nonneg (mul_nonneg HP.β_pos.le (sq_nonneg _)) cs.lam_pos.le
  calc ∫ θ, ∑ ω, ‖derivDV_lt P S des HP.a θ_val p θ ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ 2 * (64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) * (72000 * HP.β)) +
        2 * (64 * (2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) * (72000 * HP.β)) := by linarith
    _ = (2 * (2 * (64 * (2 * (10 : ℝ) ^ 16 * 72000)))) * (HP.β * HP.b ^ 2 / cs.lam) := by ring
    _ ≤ (10 : ℝ) ^ 24 * (HP.β * HP.b ^ 2 / cs.lam) := mul_le_mul_of_nonneg_right hc_le hpos
    _ = (10 : ℝ) ^ 24 / cs.lam * (HP.β * HP.b ^ 2) := by ring

end LAppDerivUVAux

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Splitting the sign before using the common supply bounds the derivative before the slot. -/
theorem derivV_lt_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω, ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 24 / cs.lam * (HP.β * HP.b ^ 2) :=
  LAppDerivUVAux.derivV_lt_sq_le_aux P S des HP hk hc hlam hp

end

end Indefinite.LApp.Sampled
