import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarDerivVIntegrals
import Indefinite.V2HaarOutputs

/-!
# V derivative strictly after the test slot

After the test slot, orthogonality on a fresh half reduces the sum to the first
coefficient on the truncated protocol. The sampled weight is invariant under this
truncation because it depends only on earlier measurements.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open Indefinite.LApp.LAppDerivUVAux

open private
  blank_propagateFrom commute_envRegOpRE_ordDiag_devOutRef commute_liftRunRE_propagateFrom
  conjTranspose_boxB2_mul_derivDVB_v dot_propagateFrom_eq embedEnvPrefix historyWith_blank_ge
  historyWith_prefixProto_eq historyWith_side_lt liftPrefix liftPrefix_FtRef
  liftPrefix_envRegOpRE liftPrefix_mul liftPrefix_op1 liftPrefix_smul liftPrefix_sum
  liftRE_postOp_eq liftRunRE_midOp_comm liftRunRE_mul_eq liftRunRE_smul_eq liftRunRE_sum_eq
  midOp_adj_mul normSq_basisInput_eq_one postOp_adj_mul prefixProto prefixProto_countLE
  propagateFrom runWith_insAt_eq_propagate slotOp_derivDVB_v_adj_mul slotOp_preserves_ne
  sum_devOutRef_conj_prefix sum_normSq_eq_re_dot suppLERE_commute_slotOp_gt suppLERE_mono
  suppLERE_mul suppLERE_op1_le suppLERE_smul suppLERE_sum truncEnvPrefix
  from Indefinite.LAppDerivV

namespace LAppDerivUVAux

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

set_option maxHeartbeats 800000 in
private theorem liftPrefix_transURef (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (i : Fin P.L) (des : Design (TC.Dat k)) (θ_val : ℝ)
    (t : Fin i.1) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    let r₀ : SampleSeq i.1 des := fun j => r ⟨j.1, lt_trans j.2 i.2⟩
    let tP : Fin P.L := ⟨t.1, lt_trans t.2 i.2⟩
    liftPrefix P i (transURef (prefixProto P i) (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd
      des θ_val t r₀ M) =
    transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val tP r M := by
  intro r₀ tP

  unfold transURef
  refine (liftPrefix_op1 P i (.slotIn t) (Ui des (prefixProto P i).pattern θ_val t r₀ M)).trans ?_
  have hUi : Ui des (prefixProto P i).pattern θ_val t r₀ M =
      Ui des P.pattern θ_val tP r M := by
    have hSi : Si des (prefixProto P i).pattern (uList ((prefixProto P i).pattern t)) t.1 r₀ =
        Si des P.pattern (uList (P.pattern tP)) tP.1 r := by
      unfold Si
      refine Finset.sum_bij (fun j _ => (⟨j.1, lt_trans j.2 i.2⟩ : Fin P.L)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin P.L => x.1) h)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, lt_trans hj t.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
      · intro j _
        cases h1 : P.pattern ⟨j.1, lt_trans j.2 i.2⟩ <;> cases h2 : P.pattern ⟨t.1, lt_trans t.2 i.2⟩ <;>
          simp [est, uList, prefixProto, r₀, h1, h2]
    have hCu : Cu des (prefixProto P i).pattern θ_val t r₀ = Cu des P.pattern θ_val tP r := by
      classical
      unfold Cu Ci
      rw [hSi]
    unfold Ui; rw [hCu]
  exact congrArg ((uvRefEnvRegs P.L k).op1 (TC.Addr.slotIn tP)) hUi

set_option maxHeartbeats 2000000 in
private theorem commute_envRegOpRE_ordDiag_Z
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (a θ_val : ℝ) (s t : Fin P.L) (hst : s ≠ t) (r : SampleSeq P.L des) (H : LC.PIdx k)
    (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (hd : ∀ c' c, (ordPart c').map (·.1) = (ordPart c).map (·.1) → d c' = d c)
    (j : Fin P.L) :
    let ℛ := uvRefEnvRegs P.L k
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (envRegOpRE (R := LC.Ref k) s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
        Ji ℛ des P.pattern a s r .ref *
        transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ *
        EstSample ℛ des P.pattern a s t r) := by
  intro ℛ rL hrL
  have hdiag_eq : envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d) =
      Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := by
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases h : (r₁, e₁) = (r₂, e₂)
    · rcases Prod.mk.inj h with ⟨hr, he⟩; simp [hr, he]
    · rw [if_neg h]; split_ifs with hr hu hej
      · exact absurd (Prod.ext hr (funext fun q => by
          by_cases hq : q = j; subst hq; exact hej; have := congrFun hu q; simpa [hq] using this)) h
      · simp
      · simp
      · simp
      · simp
      · simp
  have hdiag_op1 : ∀ (q : TC.Addr P.L) (M : CMatrix (TC.Dat k)),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) (ℛ.op1 q M) := fun q M => by
    have hcomm_field : ∀ (F : TC.Lens (LC.Lab2 k ⊕ LC.Lab2 k) (TC.Dat k))
        (hF : ∀ c' c, (F.option.link c' c).isSome →
          c' = c ∨ (ordPart c').map (·.1) = (ordPart c).map (·.1)),
        Commute (Matrix.diagonal d) (F.option.op M) := fun F hF => by
      show _ * _ = _ * _; ext c' c
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : F.option.op M c' c = 0
      · simp [h0]
      · have hl : (F.option.link c' c).isSome := by
          simp only [TC.Lens.op_apply] at h0
          cases hlk : F.option.link c' c <;> simp_all
        rcases hF c' c hl with rfl | hb
        · ring
        · rw [hd c' c hb]; ring
    have hmul_j : ∀ A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        envRegOpRE (R := LC.Ref k) j A * envRegOpRE (R := LC.Ref k) j B = envRegOpRE j (A * B) := fun A B => by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp only [if_true, one_mul]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · rw [if_pos hu]
          have hsub : ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                (if Function.update e₁ j none = Function.update e' j none then A (e₁ j) (e' j) else 0) *
                (if Function.update e' j none = Function.update e₂ j none then B (e' j) (e₂ j) else 0) =
              ∑ e' ∈ Finset.univ.filter (fun e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
                Function.update e₁ j none = Function.update e' j none),
                A (e₁ j) (e' j) * B (e' j) (e₂ j) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e' _ => ?_
            by_cases h1 : Function.update e₁ j none = Function.update e' j none
            · rw [if_pos h1, if_pos (h1.symm.trans hu), if_pos h1]
            · rw [if_neg h1, zero_mul, if_neg h1]
          rw [show (∑ x,
                (if Function.update e₁ j none = Function.update x j none then A (e₁ j) (x j) else 0) *
                ((if r₁ = r₂ then (1 : ℂ) else 0) *
                  if Function.update x j none = Function.update e₂ j none then B (x j) (e₂ j) else 0)) =
              (if r₁ = r₂ then (1 : ℂ) else 0) *
                ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                  (if Function.update e₁ j none = Function.update e' j none then A (e₁ j) (e' j) else 0) *
                  (if Function.update e' j none = Function.update e₂ j none then B (e' j) (e₂ j) else 0) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ => by ring]
          congr 1; rw [hsub]
          refine Finset.sum_bij (fun e' _ => e' j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro e1' h1' e2' h2' heq; funext w
            by_cases hw : w = j
            · subst hw; exact heq
            · have := congrFun ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2) w
              simpa [hw] using this
          · intro l _; refine ⟨Function.update e₁ j l, ?_, by simp⟩
            simp [Finset.mem_filter]
        · rw [if_neg hu]; simp only [mul_zero]
          refine Finset.sum_eq_zero fun e' _ => ?_
          by_cases h1 : Function.update e₁ j none = Function.update e' j none
          · have h2 : Function.update e' j none ≠ Function.update e₂ j none := fun h2 => hu (h1.trans h2)
            rw [if_pos h1, if_neg h2, mul_zero, mul_zero]
          · rw [if_neg h1, zero_mul]
      · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    cases q with
    | ref =>
      rw [hdiag_eq]; show _ * _ = _ * _; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : ℛ.op1 .ref M (r₁, e₁) (r₂, e₂) = 0
      · simp [h0]
      · have he : e₁ = e₂ := by
          simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
            TC.Lens.link, TC.Lens.fst] at h0
          by_contra h
          cases h1 : (uvRefDataLens k).get r₁ <;> cases h2 : (uvRefDataLens k).get r₂ <;>
            simp [h1, h2, h] at h0
        rw [he]; ring
    | out =>
      rw [show ℛ.op1 .out M = 0 by
        ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
          TC.Lens.link, TC.Lens.empty]]
      exact Commute.zero_right _
    | slotIn q' =>
      have hop : ℛ.op1 (.slotIn q') M = envRegOpRE (R := LC.Ref k) q' (TC.HasData.inField.option.op M) := by
        ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens, envRegOpRE, TC.Lens.link,
          Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.option, Matrix.of_apply,
          TC.Lens.op_apply]
        cases h1 : (e₁ q').bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => simp
        | some v₁ =>
          cases h2 : (e₂ q').bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
          | none => simp
          | some v₂ =>
            simp only
            by_cases hr : r₁ = r₂ <;> by_cases hu : Function.update e₁ q' none = Function.update e₂ q' none
            · by_cases ho : Option.map (fun a => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q') = e₂ q'
              · have heq : (r₁, Function.update e₁ q' (Option.map (fun a => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q'))) = (r₂, e₂) :=
                  Prod.ext hr (funext fun t => by by_cases ht : t = q'; subst ht; simpa using ho; have := congrFun hu t; simpa [ht] using this)
                rw [if_pos hr, if_pos hu, if_pos ho, if_pos heq]; simp
              · have hne : ¬ ((r₁, Function.update e₁ q' (Option.map (fun a => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q'))) = (r₂, e₂)) :=
                  fun h => ho (by have := congrFun (Prod.mk.inj h).2 q'; simpa using this)
                rw [if_pos hr, if_pos hu, if_neg ho, if_neg hne]; simp
            · have hne : ¬ ((r₁, Function.update e₁ q' (Option.map (fun a => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q'))) = (r₂, e₂)) :=
                fun h => hu (funext fun t => by by_cases ht : t = q'; subst ht; simp; have := congrFun (Prod.mk.inj h).2 t; simpa [ht] using this)
              rw [if_pos hr, if_neg hu, if_neg hne]; simp
            · simp [hr]
            · simp [hr]
      rw [hop]
      by_cases hqj : j = q'
      · subst hqj; show _ * _ = _ * _; rw [hmul_j, hmul_j]
        exact congrArg (envRegOpRE j) (hcomm_field TC.HasData.inField (fun c' c hl => by
          cases c' with | none => simp [TC.Lens.option, TC.Lens.link] at hl | some l1 =>
          cases c with | none => simp [TC.Lens.option, TC.Lens.link] at hl | some l2 =>
          cases l1 with
          | inl a1 => cases l2 with
            | inl a2 => cases a1 <;> cases a2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField] at hl ⊢ <;>
                simp [ordPart]
            | inr b2 => cases a1 <;> cases b2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField] at hl
          | inr b1 => cases l2 with
            | inl a2 => cases b1 <;> cases a2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField] at hl
            | inr b2 => cases b1 <;> cases b2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField] at hl ⊢ <;>
                simp [ordPart])).eq
      · show _ * _ = _ * _
        rw [hdiag_eq]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, envRegOpRE,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hu : Function.update e₁ q' none = Function.update e₂ q' none
        · have heq : e₁ j = e₂ j := by have := congrFun hu j; simpa [hqj] using this
          rw [heq]; ring
        · simp [hu]
    | slotOut q' =>
      have hop : ℛ.op1 (.slotOut q') M = envRegOpRE (R := LC.Ref k) q' (TC.HasData.outField.option.op M) := by
        ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, envRegOpRE, TC.Lens.link,
          Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.option, Matrix.of_apply,
          TC.Lens.op_apply]
        cases h1 : (e₁ q').bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => simp
        | some v₁ =>
          cases h2 : (e₂ q').bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
          | none => simp
          | some v₂ =>
            simp only
            by_cases hr : r₁ = r₂ <;> by_cases hu : Function.update e₁ q' none = Function.update e₂ q' none
            · by_cases ho : Option.map (fun a => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q') = e₂ q'
              · have heq : (r₁, Function.update e₁ q' (Option.map (fun a => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q'))) = (r₂, e₂) :=
                  Prod.ext hr (funext fun t => by by_cases ht : t = q'; subst ht; simpa using ho; have := congrFun hu t; simpa [ht] using this)
                rw [if_pos hr, if_pos hu, if_pos ho, if_pos heq]; simp
              · have hne : ¬ ((r₁, Function.update e₁ q' (Option.map (fun a => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q'))) = (r₂, e₂)) :=
                  fun h => ho (by have := congrFun (Prod.mk.inj h).2 q'; simpa using this)
                rw [if_pos hr, if_pos hu, if_neg ho, if_neg hne]; simp
            · have hne : ¬ ((r₁, Function.update e₁ q' (Option.map (fun a => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v₂) (e₁ q'))) = (r₂, e₂)) :=
                fun h => hu (funext fun t => by by_cases ht : t = q'; subst ht; simp; have := congrFun (Prod.mk.inj h).2 t; simpa [ht] using this)
              rw [if_pos hr, if_neg hu, if_neg hne]; simp
            · simp [hr]
            · simp [hr]
      rw [hop]
      by_cases hqj : j = q'
      · subst hqj; show _ * _ = _ * _; rw [hmul_j, hmul_j]
        exact congrArg (envRegOpRE j) (hcomm_field TC.HasData.outField (fun c' c hl => by
          cases c' with | none => simp [TC.Lens.option, TC.Lens.link] at hl | some l1 =>
          cases c with | none => simp [TC.Lens.option, TC.Lens.link] at hl | some l2 =>
          cases l1 with
          | inl a1 => cases l2 with
            | inl a2 => cases a1 <;> cases a2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField] at hl ⊢ <;>
                simp [ordPart]
            | inr b2 => cases a1 <;> cases b2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField] at hl
          | inr b1 => cases l2 with
            | inl a2 => cases b1 <;> cases a2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField] at hl
            | inr b2 => cases b1 <;> cases b2 <;>
                simp [TC.Lens.option, TC.Lens.link, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField] at hl ⊢ <;>
                simp [ordPart])).eq
      · show _ * _ = _ * _
        rw [hdiag_eq]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, envRegOpRE,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hu : Function.update e₁ q' none = Function.update e₂ q' none
        · have heq : e₁ j = e₂ j := by have := congrFun hu j; simpa [hqj] using this
          rw [heq]; ring
        · simp [hu]
  have hdiag_Ji : Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (Ji ℛ des P.pattern a s r .ref) := by
    rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
    exact (Commute.sum_right _ _ _ fun Q _ =>
      (hdiag_op1 .ref _).mul_right (hdiag_op1 (.slotIn s) _)).smul_right _
  have hdiag_Est : Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (EstSample ℛ des P.pattern a s t r) := by
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r]
    exact (Commute.sum_right _ _ _ fun Q _ =>
      (hdiag_op1 (.slotOut s) _).mul_right (hdiag_op1 (.slotOut t) _)).smul_right _
  have hdiag_transU : Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ) :=
    hdiag_op1 (.slotIn t) _
  have hdiag_sign : ∀ q : Fin P.L,
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
        (envRegOpRE (R := LC.Ref k) q (ordSignOp k)) := fun q => by
    have hs_d : ordSignOp k = Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
      ext c' c; simp only [ordSignOp, Matrix.diagonal_apply]
      cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
    rw [hs_d, hdiag_eq, show envRegOpRE q (Matrix.diagonal (fun c => match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0)) =
      Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
        match ordPart (p.2 q) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) by
        ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
        simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
        by_cases h1 : r₁ = r₂
        · subst h1
          by_cases h2 : Function.update e₁ q none = Function.update e₂ q none
          · by_cases h3 : e₁ q = e₂ q
            · have he : (r₁, e₁) = (r₁, e₂) := Prod.ext rfl (funext fun w => by
                by_cases hw : w = q
                · subst hw; exact h3
                · have := congrFun h2 w; simpa [hw] using this)
              simp [h2, h3, he]
            · have he : (r₁, e₁) ≠ (r₁, e₂) := fun he => h3 (congrFun (Prod.mk.inj he).2 q)
              simp [h2, h3, he]
          · have he : (r₁, e₁) ≠ (r₁, e₂) := fun he => h2 (by rw [(Prod.mk.inj he).2])
            simp [h2, he]
        · have he : (r₁, e₁) ≠ (r₂, e₂) := fun he => h1 (Prod.mk.inj he).1
          simp [h1, he]]
    show _ * _ = _ * _; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; ring
  exact ((((hdiag_sign s).mul_right (hdiag_sign t)).mul_right hdiag_Ji).mul_right
    hdiag_transU).mul_right hdiag_Est

set_option maxHeartbeats 4000000 in
/-- Identify `∑_{t < i} liftRE P (derivBV ... H t) *ᵥ hist_i` with `coeffFirst (prefixProto P i) H`
on `LC.final (prefixProto P i)`. -/
private theorem sum_derivBV_prefix_normSq_eq_coeffFirst
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (a θ_val : ℝ) {p : ℝ} (θ : LC.Theta2 k)
    (i : Fin P.L) (H : LC.PIdx k) :
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    ∑ ω, ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
        liftRunRE P (derivBV P des a θ_val H t) *ᵥ
          LC.historyWith P (LC.slotOp P (LC.Ref k) VA VB) (LC.basisInput S false) i.1) ω‖ ^ 2 =
    ∑ ω', ‖(liftRE (prefixProto P i)
        (coeffFirst (prefixProto P i) (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd
          des a θ_val H) *ᵥ
        LC.final (prefixProto P i) VA VB (LC.basisInput S false)) ω'‖ ^ 2 := by
  intro VA VB
  let rL := uvRefDataLens k
  let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
  let ℛ := uvRefEnvRegs P.L k
  let ℛ' := TC.Regs.refEnv (L := i.1) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let hist := LC.historyWith P (LC.slotOp P (LC.Ref k) VA VB) (LC.basisInput S false) i.1
  let hist' := LC.historyWith (prefixProto P i) (LC.slotOp (prefixProto P i) (LC.Ref k) VA VB)
    (LC.basisInput S false) i.1
  have hordProj_diag : ordProj k =
      Matrix.diagonal (fun c => match ordPart c with | some _ => 1 | none => 0) := by
    ext c' c; simp only [ordProj, Matrix.diagonal_apply]
    cases ordPart c' <;> by_cases h : c' = c <;> simp [h]
  have hordPair_diag : ∀ b : Bool, ordPairOp (k := k) b 1 =
      Matrix.diagonal (fun c => match ordPart c with | some (b', _, _, _) => if b' = b then 1 else 0 | none => 0) := fun b => by
    ext c' c; simp only [ordPairOp_apply, Matrix.diagonal_apply]
    cases hc1 : ordPart c' with
    | none => cases hc2 : ordPart c <;> simp
    | some p1 => cases hc2 : ordPart c with
      | none => by_cases he : c' = c; subst he; simp [hc1] at hc2; simp [he]
      | some p2 =>
        rcases p1 with ⟨s1, f1, u1, v1⟩; rcases p2 with ⟨s2, f2, u2, v2⟩
        by_cases he : c' = c
        · subst he; have := Option.some.inj (hc1.symm.trans hc2); cases this; simp
        · rw [if_neg he]; dsimp only; split_ifs with hs
          · have huv : (u1, v1) ≠ (u2, v2) := fun h => he (by
              have h1 : c' = some (sideLab s1 (.ord f1 u1 v1)) := by
                cases c' with | none => simp [ordPart] at hc1 | some l => cases l with
                  | inl l => cases l <;> simp [ordPart, sideLab] at hc1 ⊢; rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr l => cases l <;> simp [ordPart, sideLab] at hc1 ⊢; rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
              have h2 : c = some (sideLab s2 (.ord f2 u2 v2)) := by
                cases c with | none => simp [ordPart] at hc2 | some l => cases l with
                  | inl l => cases l <;> simp [ordPart, sideLab] at hc2 ⊢; rcases hc2 with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr l => cases l <;> simp [ordPart, sideLab] at hc2 ⊢; rcases hc2 with ⟨rfl, rfl, rfl, rfl⟩; rfl
              rw [h1, h2]; simp_all)
            simp [huv]
          · rfl
  have hord_hist : ∀ (j : Fin P.L), j.1 < i.1 →
      liftRunRE P (envRegOpRE (R := LC.Ref k) j (ordProj k)) *ᵥ hist =
        liftRunRE P (envRegOpRE (R := LC.Ref k) j (ordPairOp (P.pattern j) 1)) *ᵥ hist := fun j hj => by
    funext ω; rw [hordProj_diag, hordPair_diag]
    simp only [liftRunRE, envRegOpRE, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single ω, Finset.sum_eq_single ω]
    · by_cases h0 : hist ω = 0
      · simp [h0]
      · have hs := historyWith_side_lt P VA VB (LC.basisInput S false) i.1 ω h0 j hj
        cases hl : ω.2.2 j with
        | none => simp [ordPart]
        | some l =>
          rw [hl] at hs
          cases l with
          | inl a => cases a <;> simp [ordPart, hs]
          | inr b => cases b <;> simp [ordPart, hs]
    · intro ω' _ hne; by_cases hx : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
      · by_cases hupd : Function.update ω.2.2 j none = Function.update ω'.2.2 j none
        · have hjne : ω.2.2 j ≠ ω'.2.2 j := fun h => hne (Prod.ext hx.1.symm (Prod.ext hx.2.symm (funext fun t => by
            by_cases ht : t = j
            · subst ht; exact h.symm
            · have := congrFun hupd t; simpa [ht] using this.symm)))
          simp [hjne]
        · simp [hupd]
      · by_cases h1 : ω.1 = ω'.1
        · have h2 : ω.2.1 ≠ ω'.2.1 := fun h => hx ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ω' _ hne; by_cases hx : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
      · by_cases hupd : Function.update ω.2.2 j none = Function.update ω'.2.2 j none
        · have hjne : ω.2.2 j ≠ ω'.2.2 j := fun h => hne (Prod.ext hx.1.symm (Prod.ext hx.2.symm (funext fun t => by
            by_cases ht : t = j
            · subst ht; exact h.symm
            · have := congrFun hupd t; simpa [ht] using this.symm)))
          simp [hjne]
        · simp [hupd]
      · by_cases h1 : ω.1 = ω'.1
        · have h2 : ω.2.1 ≠ ω'.2.1 := fun h => hx ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Replace `ordProj` with `ordPairOp (P.pattern _)` inside each `t < i` term of `derivBV`.
  let M_pair (t : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    if P.pattern t = true then
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s.1 < t.1),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envRegOpRE s (if r s = none then ordPairOp (P.pattern s) 1 else 0) *
            envRegOpRE t (if r t = none then ordPairOp (P.pattern t) 1 else 0) *
            envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
            Ji ℛ des P.pattern a s r .ref *
            transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ *
            EstSample ℛ des P.pattern a s t r))
    else 0
  have hswap_ord : ∀ t : Fin P.L, t.1 < i.1 →
      liftRunRE P (derivBV P des a θ_val H t) *ᵥ hist =
      liftRunRE P (∑ r : SampleSeq P.L des,
        (devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r) *ᵥ hist := by
    intro t ht
    unfold derivBV
    by_cases hpt : P.pattern t = true
    · rw [if_pos hpt]
      rw [liftRunRE_sum_eq, liftRunRE_sum_eq, Matrix.sum_mulVec, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [M_pair]; rw [if_pos hpt]
      have hsum_in : ∀ (S : Finset (Fin P.L)) (F : Fin P.L → CMatrix _),
          liftRunRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ * (∑ s ∈ S, F s) * devOutRef (LC.Ref k) P.L des r) =
          ∑ s ∈ S, liftRunRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ * F s * devOutRef (LC.Ref k) P.L des r) := fun S F => by
        rw [Matrix.mul_sum, Matrix.sum_mul, liftRunRE_sum_eq]
      rw [hsum_in, hsum_in, Matrix.sum_mulVec, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsp := (Finset.mem_filter.mp hs).2
      have hst : s ≠ t := fun h => by subst h; exact lt_irrefl _ hsp.2
      have hsi : s.1 < i.1 := lt_trans hsp.2 ht
      by_cases hrs : r s = none <;> by_cases hrt : r t = none
      · simp only [if_pos hrs, if_pos hrt, Matrix.mul_smul, Matrix.smul_mul, liftRunRE_smul_eq,
          Matrix.smul_mulVec]
        refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (congrArg ((4 : ℂ) • ·) ?_)
        let Z := envRegOpRE (R := LC.Ref k) s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
          Ji ℛ des P.pattern a s r .ref *
          transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ *
          EstSample ℛ des P.pattern a s t r
        have hord_comm : ∀ (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
            (hd : ∀ c' c, (ordPart c').map (·.1) = (ordPart c).map (·.1) → d c' = d c)
            (j : Fin P.L),
            Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) Z := fun d hd j =>
          commute_envRegOpRE_ordDiag_Z P des a θ_val s t hst r H d hd j
        have hhd_proj_eq : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (·.1) = (ordPart c).map (·.1) →
            (match ordPart c' with | some _ => (1 : ℂ) | none => 0) =
            (match ordPart c with | some _ => 1 | none => 0) := by
          intro c' c h
          cases hc1 : ordPart c' with
          | none => cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
          | some _ => cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
        have hhd_pair_eq : ∀ (b0 : Bool) (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)), (ordPart c').map (·.1) = (ordPart c).map (·.1) →
            (match ordPart c' with | some (b', _, _, _) => if b' = b0 then (1 : ℂ) else 0 | none => 0) =
            (match ordPart c with | some (b', _, _, _) => if b' = b0 then 1 else 0 | none => 0) := by
          intro b0 c' c h
          cases hc1 : ordPart c' with
          | none => cases hc2 : ordPart c <;> simp [hc1, hc2] at h ⊢
          | some p1 => cases hc2 : ordPart c with
            | none => simp [hc1, hc2] at h
            | some p2 =>
              simp only [hc1, hc2, Option.map_some, Option.some.injEq] at h
              rcases p1 with ⟨b1, _, _, _⟩; rcases p2 with ⟨b2, _, _, _⟩
              dsimp only at h; rw [h]
        have hhd_proj : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
            (∃ b, (ordPart c').map (·.1) = some b ∧ (ordPart c).map (·.1) = some b) →
            (match ordPart c' with | some _ => (1 : ℂ) | none => 0) =
            (match ordPart c with | some _ => 1 | none => 0) :=
          fun c' c ⟨_, h1, h2⟩ => hhd_proj_eq c' c (h1.trans h2.symm)
        have hhd_pair : ∀ (b0 : Bool) (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
            (∃ b, (ordPart c').map (·.1) = some b ∧ (ordPart c).map (·.1) = some b) →
            (match ordPart c' with | some (b', _, _, _) => if b' = b0 then (1 : ℂ) else 0 | none => 0) =
            (match ordPart c with | some (b', _, _, _) => if b' = b0 then 1 else 0 | none => 0) := by
          rintro b0 c' c ⟨b, h1, h2⟩; exact hhd_pair_eq b0 c' c (h1.trans h2.symm)
        have hswap1 : ∀ (Ps Pt Ps' Pt' : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
            Commute Ps Z → Commute Pt Z → Commute Ps' Z → Commute Pt' Z →
            Commute Ps (devOutRef (LC.Ref k) P.L des r) → Commute Pt (devOutRef (LC.Ref k) P.L des r) →
            Commute Ps' (devOutRef (LC.Ref k) P.L des r) → Commute Pt' (devOutRef (LC.Ref k) P.L des r) →
            Commute Ps Pt → Commute Ps' Pt' → Commute Ps Pt' →
            liftRunRE P Ps *ᵥ hist = liftRunRE P Ps' *ᵥ hist →
            liftRunRE P Pt *ᵥ hist = liftRunRE P Pt' *ᵥ hist →
            liftRunRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ * (Ps * Pt * Z) * devOutRef (LC.Ref k) P.L des r) *ᵥ hist =
            liftRunRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ * (Ps' * Pt' * Z) * devOutRef (LC.Ref k) P.L des r) *ᵥ hist := by
          intro Ps Pt Ps' Pt' hPsZ hPtZ hPs'Z hPt'Z hPsD hPtD hPs'D hPt'D hPsPt hPs'Pt' hPsPt' hPsE hPtE
          let D := devOutRef (LC.Ref k) P.L des r
          have hm1 : Dᴴ * (Ps * Pt * Z) * D = Dᴴ * Ps * Z * (Pt * D) := by
            calc Dᴴ * (Ps * Pt * Z) * D = Dᴴ * Ps * (Pt * Z) * D := by simp only [Matrix.mul_assoc]
              _ = Dᴴ * Ps * (Z * Pt) * D := by rw [hPtZ.eq]
              _ = Dᴴ * Ps * Z * (Pt * D) := by simp only [Matrix.mul_assoc]
          have hm2 : Dᴴ * (Ps * Pt' * Z) * D = Dᴴ * Pt' * Z * (Ps * D) := by
            calc Dᴴ * (Ps * Pt' * Z) * D = Dᴴ * (Pt' * Ps * Z) * D := by rw [hPsPt'.eq]
              _ = Dᴴ * Pt' * (Ps * Z) * D := by simp only [Matrix.mul_assoc]
              _ = Dᴴ * Pt' * (Z * Ps) * D := by rw [hPsZ.eq]
              _ = Dᴴ * Pt' * Z * (Ps * D) := by simp only [Matrix.mul_assoc]
          have hm3 : Dᴴ * (Ps' * Pt' * Z) * D = Dᴴ * Pt' * Z * (Ps' * D) := by
            calc Dᴴ * (Ps' * Pt' * Z) * D = Dᴴ * (Pt' * Ps' * Z) * D := by rw [hPs'Pt'.eq]
              _ = Dᴴ * Pt' * (Ps' * Z) * D := by simp only [Matrix.mul_assoc]
              _ = Dᴴ * Pt' * (Z * Ps') * D := by rw [hPs'Z.eq]
              _ = Dᴴ * Pt' * Z * (Ps' * D) := by simp only [Matrix.mul_assoc]
          have hm4 : Dᴴ * (Ps * Pt' * Z) * D = Dᴴ * Ps * Z * (Pt' * D) := by
            calc Dᴴ * (Ps * Pt' * Z) * D = Dᴴ * Ps * (Pt' * Z) * D := by simp only [Matrix.mul_assoc]
              _ = Dᴴ * Ps * (Z * Pt') * D := by rw [hPt'Z.eq]
              _ = Dᴴ * Ps * Z * (Pt' * D) := by simp only [Matrix.mul_assoc]
          calc liftRunRE P (Dᴴ * (Ps * Pt * Z) * D) *ᵥ hist
              = liftRunRE P (Dᴴ * Ps * Z) *ᵥ (liftRunRE P D *ᵥ (liftRunRE P Pt *ᵥ hist)) := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
                    Matrix.mul_assoc (Dᴴ * Ps * Z) D Pt, ← hPtD.eq, ← hm1]
            _ = liftRunRE P (Dᴴ * Ps * Z) *ᵥ (liftRunRE P D *ᵥ (liftRunRE P Pt' *ᵥ hist)) := by rw [hPtE]
            _ = liftRunRE P (Dᴴ * (Ps * Pt' * Z) * D) *ᵥ hist := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
                    Matrix.mul_assoc (Dᴴ * Ps * Z) D Pt', ← hPt'D.eq, ← hm4]
            _ = liftRunRE P (Dᴴ * Pt' * Z) *ᵥ (liftRunRE P D *ᵥ (liftRunRE P Ps *ᵥ hist)) := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
                    Matrix.mul_assoc (Dᴴ * Pt' * Z) D Ps, ← hPsD.eq, ← hm2]
            _ = liftRunRE P (Dᴴ * Pt' * Z) *ᵥ (liftRunRE P D *ᵥ (liftRunRE P Ps' *ᵥ hist)) := by rw [hPsE]
            _ = liftRunRE P (Dᴴ * (Ps' * Pt' * Z) * D) *ᵥ hist := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, ← liftRunRE_mul_eq,
                    Matrix.mul_assoc (Dᴴ * Pt' * Z) D Ps', ← hPs'D.eq, ← hm3]
        have hdiag_diag_comm : ∀ (j₁ j₂ : Fin P.L) (d₁ d₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
            Commute (envRegOpRE (R := LC.Ref k) j₁ (Matrix.diagonal d₁))
              (envRegOpRE (R := LC.Ref k) j₂ (Matrix.diagonal d₂)) := fun j₁ j₂ d₁ d₂ => by
          have hd : ∀ j (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
              envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d) =
              Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := fun j d => by
            ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
            simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.of_apply, Matrix.diagonal_apply]
            by_cases hr : r₁ = r₂
            · subst hr; simp only [if_true, one_mul]
              by_cases he : e₁ = e₂
              · subst he; simp
              · rw [if_neg (fun h => he (Prod.mk.inj h).2)]
                split_ifs with h1 h2
                · exact absurd (funext fun q => by
                    by_cases hq : q = j; subst hq; exact h2; have := congrFun h1 q; simpa [hq] using this) he
                · rfl
                · rfl
            · rw [if_neg hr, zero_mul, if_neg (fun h => hr (Prod.mk.inj h).1)]
          rw [hd, hd]; show _ * _ = _ * _; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext p; ring
        rw [show envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              Ji ℛ des P.pattern a s r .ref *
              transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ *
              EstSample ℛ des P.pattern a s t r =
            envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z by simp only [Z, Matrix.mul_assoc],
          show envRegOpRE s (ordPairOp (P.pattern s) 1) * envRegOpRE t (ordPairOp (P.pattern t) 1) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              Ji ℛ des P.pattern a s r .ref *
              transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ *
              EstSample ℛ des P.pattern a s t r =
            envRegOpRE s (ordPairOp (P.pattern s) 1) * envRegOpRE t (ordPairOp (P.pattern t) 1) * Z
            by simp only [Z, Matrix.mul_assoc]]
        exact hswap1 _ _ _ _
          (by rw [hordProj_diag]; exact hord_comm _ hhd_proj_eq s)
          (by rw [hordProj_diag]; exact hord_comm _ hhd_proj_eq t)
          (by rw [hordPair_diag]; exact hord_comm _ (hhd_pair_eq _) s)
          (by rw [hordPair_diag]; exact hord_comm _ (hhd_pair_eq _) t)
          (by rw [hordProj_diag]; exact commute_envRegOpRE_ordDiag_devOutRef P des s r _ hhd_proj)
          (by rw [hordProj_diag]; exact commute_envRegOpRE_ordDiag_devOutRef P des t r _ hhd_proj)
          (by rw [hordPair_diag]; exact commute_envRegOpRE_ordDiag_devOutRef P des s r _ (hhd_pair _))
          (by rw [hordPair_diag]; exact commute_envRegOpRE_ordDiag_devOutRef P des t r _ (hhd_pair _))
          (by rw [hordProj_diag]; exact hdiag_diag_comm s t (fun c => match ordPart c with | some _ => 1 | none => 0) (fun c => match ordPart c with | some _ => 1 | none => 0))
          (by rw [hordPair_diag (P.pattern s), hordPair_diag (P.pattern t)]; exact hdiag_diag_comm s t (fun c => match ordPart c with | some (b', _, _, _) => if b' = P.pattern s then 1 else 0 | none => 0) (fun c => match ordPart c with | some (b', _, _, _) => if b' = P.pattern t then 1 else 0 | none => 0))
          (by rw [hordProj_diag, hordPair_diag (P.pattern t)]; exact hdiag_diag_comm s t (fun c => match ordPart c with | some _ => 1 | none => 0) (fun c => match ordPart c with | some (b', _, _, _) => if b' = P.pattern t then 1 else 0 | none => 0))
          (hord_hist s hsi) (hord_hist t ht)
      · have h0env : ∀ (q : Fin P.L), envRegOpRE (R := LC.Ref k) q (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := fun q => by
          ext a b; simp [envRegOpRE]
        simp only [if_pos hrs, if_neg hrt, h0env, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
      · have h0env : ∀ (q : Fin P.L), envRegOpRE (R := LC.Ref k) q (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := fun q => by
          ext a b; simp [envRegOpRE]
        simp only [if_neg hrs, if_pos hrt, h0env, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
      · have h0env : ∀ (q : Fin P.L), envRegOpRE (R := LC.Ref k) q (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := fun q => by
          ext a b; simp [envRegOpRE]
        simp only [if_neg hrs, if_neg hrt, h0env, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
    · rw [if_neg hpt]; simp [M_pair, hpt]
  have hM_eq_lift : liftRunRE P (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
        ∑ r : SampleSeq P.L des,
          (devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r) *ᵥ hist =
      liftRunRE P (liftPrefix P i (coeffFirst (prefixProto P i) rL hrL des a θ_val H)) *ᵥ hist := by
    have hM_pair_supp : ∀ (t : Fin P.L) (r : SampleSeq P.L des), SuppLERE t.1 (M_pair t r) := fun t r => by
      have hsupp_zero : SuppLERE t.1 (0 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :=
        fun _ _ _ _ => by simp
      dsimp only [M_pair]; by_cases hpt : P.pattern t = true
      · rw [if_pos hpt]; refine suppLERE_sum _ fun s hs => ?_
        have hst : s.1 < t.1 := (Finset.mem_filter.mp hs).2.2
        have hs_ne_t : s ≠ t := fun h => by subst h; omega
        have hJi : SuppLERE t.1 (Ji ℛ des P.pattern a s r .ref) := by
          rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
          exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
            suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
              (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inl rfl⟩) _))
        have hEst : SuppLERE t.1 (EstSample ℛ des P.pattern a s t r) := by
          rw [EstSample_eq_pauli_sum ℛ des P.pattern a hs_ne_t r]
          exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
            suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inr ⟨s, by omega, Or.inr rfl⟩) _)
              (suppLERE_op1_le P rL hrL (Or.inr ⟨t, by omega, Or.inr rfl⟩) _))
        have henv : ∀ (j : Fin P.L) (hj : j.1 ≤ t.1) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
            SuppLERE t.1 (envRegOpRE (R := LC.Ref k) j M) := fun j hj M =>
          fun q₁ q₂ e₁ e₂ => by
            simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
            by_cases hgt : ∀ w : Fin P.L, t.1 + 1 ≤ w.1 → e₁ w = e₂ w
            · rw [if_pos hgt]
              have hjt : j.1 < t.1 + 1 := by omega
              simp only [hjt, ↓reduceIte]
              refine congrArg (fun x => (if q₁ = q₂ then (1 : ℂ) else 0) * x) ?_
              refine if_congr ⟨fun h => funext fun w => by
                by_cases hwj : w = j
                · subst hwj; simp
                · by_cases hw : w.1 < t.1 + 1
                  · rw [Function.update_of_ne hwj, Function.update_of_ne hwj, if_pos hw, if_pos hw]
                    simpa [Function.update_of_ne hwj] using congrFun h w
                  · rw [Function.update_of_ne hwj, Function.update_of_ne hwj, if_neg hw, if_neg hw],
                fun h => funext fun w => by
                  by_cases hwj : w = j
                  · subst hwj; simp
                  · by_cases hw : w.1 < t.1 + 1
                    · rw [Function.update_of_ne hwj, Function.update_of_ne hwj]
                      have h' := congrFun h w
                      simp only [Function.update_of_ne hwj] at h'
                      rwa [if_pos hw, if_pos hw] at h'
                    · rw [Function.update_of_ne hwj, Function.update_of_ne hwj]
                      exact hgt w (by omega)⟩ rfl rfl
            · rw [if_neg hgt]; split_ifs with hr hu
              · exact absurd (fun w hw => by
                  have hne : w ≠ j := fun he => by subst he; omega
                  simpa [Function.update_of_ne hne] using congrFun hu w) hgt
              · simp
              · simp
              · simp
        have h0env : ∀ (q : Fin P.L), envRegOpRE (R := LC.Ref k) q (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := fun q => by
          ext a b; simp [envRegOpRE]
        have hs_supp : SuppLERE t.1 (envRegOpRE (R := LC.Ref k) s (if r s = none then ordPairOp (k := k) (P.pattern s) 1 else (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))))) := by
          by_cases hrs : r s = none
          · rw [if_pos hrs]; exact henv s hst.le _
          · rw [if_neg hrs, h0env]; exact hsupp_zero
        have ht_supp : SuppLERE t.1 (envRegOpRE (R := LC.Ref k) t (if r t = none then ordPairOp (k := k) (P.pattern t) 1 else (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))))) := by
          by_cases hrt : r t = none
          · rw [if_pos hrt]; exact henv t le_rfl _
          · rw [if_neg hrt, h0env]; exact hsupp_zero
        exact suppLERE_smul _ (suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
          (suppLERE_mul (suppLERE_mul (suppLERE_mul hs_supp ht_supp)
            (henv s hst.le _)) (henv t le_rfl _)) hJi)
          (suppLE_transURef P rL hrL des θ_val t r _)) hEst))
      · rw [if_neg hpt]; exact hsupp_zero
    have hcoeff_eq : ∀ r₁ r₂ e₁ e₂,
        (∀ j : Fin P.L, i.1 ≤ j.1 → e₁ j = none) →
        (∀ j : Fin P.L, i.1 ≤ j.1 → e₂ j = none) →
        (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
          ∑ r : SampleSeq P.L des,
            (devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r) (r₁, e₁) (r₂, e₂) =
        liftPrefix P i (coeffFirst (prefixProto P i) rL hrL des a θ_val H) (r₁, e₁) (r₂, e₂) := by
      intro r₁ r₂ e₁ e₂ he₁ he₂
      let M_sum (r : SampleSeq P.L des) :=
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1), M_pair t r
      have hLHS_r : (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
            ∑ r : SampleSeq P.L des,
              (devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r) (r₁, e₁) (r₂, e₂) =
          (∑ r : SampleSeq P.L des,
            (devOutRef (LC.Ref k) P.L des r)ᴴ * M_sum r * devOutRef (LC.Ref k) P.L des r) (r₁, e₁) (r₂, e₂) := by
        rw [Finset.sum_comm]
        simp only [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
            (devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r =
          (devOutRef (LC.Ref k) P.L des r)ᴴ * M_sum r * devOutRef (LC.Ref k) P.L des r := by
          simp [M_sum, Matrix.mul_sum, Matrix.sum_mul]
        rw [← this, Matrix.sum_apply]
      rw [hLHS_r, sum_devOutRef_conj_prefix P des i M_sum ?_ ?_ ?_ r₁ r₂ e₁ e₂ he₁ he₂]
      · simp only [liftPrefix, Matrix.of_apply]
        rw [if_pos (fun j hj => by rw [he₁ j hj, he₂ j hj])]
        simp only [coeffFirst, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        let rExt : SampleSeq P.L des := fun j => if hj : j.1 < i.1 then r₀ ⟨j.1, hj⟩ else none
        let cfTerm : CMatrix (LC.Ref k × TC.Env (prefixProto P i).L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
          (4 ^ k : ℂ)⁻¹ • ∑ t ∈ Finset.univ.filter (fun t : Fin i.1 => (prefixProto P i).pattern t = true ∧ r₀ t = none),
            (2 : ℂ) • (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
              envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1) *
              transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
              FtRef (prefixProto P i) rL hrL des a t r₀)
        have hblk : Matrix.of (fun (q₁, a₁) (q₂, a₂) =>
              M_sum rExt (q₁, embedEnvPrefix P i a₁) (q₂, embedEnvPrefix P i a₂)) = cfTerm := by
          have hinj : ∀ A : CMatrix (LC.Ref k × TC.Env (prefixProto P i).L (LC.Lab2 k ⊕ LC.Lab2 k)),
              Matrix.of (fun (q₁, a₁) (q₂, a₂) =>
                liftPrefix P i A (q₁, embedEnvPrefix P i a₁) (q₂, embedEnvPrefix P i a₂)) = A := fun A => by
            ext ⟨q₁, a₁⟩ ⟨q₂, a₂⟩
            simp only [liftPrefix, Matrix.of_apply]
            rw [if_pos (fun j hj => by dsimp only [embedEnvPrefix]; rw [dif_neg (not_lt.mpr hj)]; simp [not_lt.mpr hj])]
            exact congrArg₂ A
              (Prod.ext rfl (funext fun j => by dsimp only [truncEnvPrefix, embedEnvPrefix]; rw [dif_pos j.2]))
              (Prod.ext rfl (funext fun j => by dsimp only [truncEnvPrefix, embedEnvPrefix]; rw [dif_pos j.2]))
          rw [← hinj cfTerm]; ext ⟨q₁, a₁⟩ ⟨q₂, a₂⟩; simp only [Matrix.of_apply]
          have heq_M : M_sum rExt = liftPrefix P i cfTerm := by
            rw [show liftPrefix P i cfTerm =
              (4 ^ k : ℂ)⁻¹ • ∑ t ∈ Finset.univ.filter (fun t : Fin i.1 => (prefixProto P i).pattern t = true ∧ r₀ t = none),
                liftPrefix P i ((2 : ℂ) • (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
                  envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1) *
                  transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
                  FtRef (prefixProto P i) rL hrL des a t r₀)) from by
              dsimp only [cfTerm]
              exact (liftPrefix_smul P i _ _).trans (congrArg _ (liftPrefix_sum P i _ _))]
            dsimp only [M_sum]
            rw [Finset.sum_filter, show (∑ t : Fin P.L, if t.1 < i.1 then M_pair t rExt else 0) =
                ∑ t : Fin i.1, M_pair ⟨t.1, lt_trans t.2 i.2⟩ rExt by
              symm; refine Finset.sum_bij_ne_zero (fun t _ _ => (⟨t.1, lt_trans t.2 i.2⟩ : Fin P.L)) ?_ ?_ ?_ ?_
              · intro _ _ _; exact Finset.mem_univ _
              · intro _ _ _ _ _ _ h; exact Fin.ext (congrArg (fun x : Fin P.L => x.1) h)
              · intro t _ ht
                split_ifs at ht with hlt
                · exact ⟨⟨t.1, hlt⟩, Finset.mem_univ _, ht, rfl⟩
                · exact absurd rfl ht
              · intro t _ _; simp [t.2]]
            rw [Finset.smul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            let tP : Fin P.L := ⟨t.1, lt_trans t.2 i.2⟩
            have hrt_eq : rExt tP = r₀ t := by dsimp only [rExt, tP]; rw [dif_pos t.2]
            have hpt_eq : P.pattern tP = (prefixProto P i).pattern t := rfl
            by_cases hpt : (prefixProto P i).pattern t = true
            · by_cases hrt : r₀ t = none
              · rw [if_pos ⟨hpt, hrt⟩]; dsimp only [M_pair]
                rw [if_pos (hpt_eq.trans hpt)]
                have hbody_lift :
                    liftPrefix P i ((2 : ℂ) • (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
                      envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1) *
                      transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
                      FtRef (prefixProto P i) rL hrL des a t r₀)) =
                    (2 : ℂ) • (envRegOpRE (L := P.L) (R := LC.Ref k) tP (ordSignOp k) *
                      envRegOpRE (L := P.L) (R := LC.Ref k) tP (ordPairOp true 1) *
                      transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ *
                      FtRef P rL hrL des a tP rExt) := by
                  have hs_eq := liftPrefix_smul P i (2 : ℂ)
                    (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
                      envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1) *
                      transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
                      FtRef (prefixProto P i) rL hrL des a t r₀)
                  refine hs_eq.trans ?_; congr 1
                  have hrExt_tr : (fun j : Fin i.1 => rExt ⟨j.1, lt_trans j.2 i.2⟩) = r₀ :=
                    funext fun j => by
                      dsimp only [rExt]
                      split_ifs with h
                      · rfl
                      · exact absurd j.2 h
                  have hlift_tr := liftPrefix_transURef P i des θ_val t rExt (LC.pauli H)ᵀ
                  have hlift_Ft := liftPrefix_FtRef P i des a t rExt
                  simp only [hrExt_tr] at hlift_tr hlift_Ft
                  have hlmul : ∀ A B : CMatrix (LC.Ref k × TC.Env (prefixProto P i).L (LC.Lab2 k ⊕ LC.Lab2 k)),
                      liftPrefix P i (A * B) = liftPrefix P i A * liftPrefix P i B := liftPrefix_mul P i
                  have hlenv : ∀ (j : Fin i.1) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                      liftPrefix P i (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) j M) =
                        envRegOpRE (L := P.L) (R := LC.Ref k) ⟨j.1, lt_trans j.2 i.2⟩ M := liftPrefix_envRegOpRE P i
                  have hbody_mul : liftPrefix P i (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
                        envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1) *
                        transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ *
                        FtRef (prefixProto P i) rL hrL des a t r₀) =
                      liftPrefix P i (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k)) *
                        liftPrefix P i (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1)) *
                        liftPrefix P i (transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ) *
                        liftPrefix P i (FtRef (prefixProto P i) rL hrL des a t r₀) := by
                    have h1 := hlmul
                      (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
                        envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1) *
                        transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ)
                      (FtRef (prefixProto P i) rL hrL des a t r₀)
                    have h2 := hlmul
                      (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k) *
                        envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1))
                      (transURef (prefixProto P i) rL hrL des θ_val t r₀ (LC.pauli H)ᵀ)
                    have h3 := hlmul
                      (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordSignOp k))
                      (envRegOpRE (L := (prefixProto P i).L) (R := LC.Ref k) t (ordPairOp true 1))
                    exact h1.trans (congrArg (· * _) (h2.trans (congrArg (· * _) h3)))
                  refine hbody_mul.trans ?_
                  exact congrArg₂ (· * ·)
                    (congrArg₂ (· * ·)
                      (congrArg₂ (· * ·) (hlenv t (ordSignOp k)) (hlenv t (ordPairOp true 1)))
                      hlift_tr)
                    hlift_Ft
                rw [hbody_lift]
                simp only [FtRef, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul]
                conv_rhs =>
                  rw [show Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < tP ∧ rExt s = none) =
                      (Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s.1 < tP.1)).filter (fun s => rExt s = none) by
                    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
                    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩,
                    Finset.sum_filter (s := Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s.1 < tP.1))]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsp := (Finset.mem_filter.mp hs).2
                by_cases hrs : rExt s = none
                swap
                · have henv0 : envRegOpRE (R := LC.Ref k) s (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
                    ext a b; simp [envRegOpRE]
                  simp [hrs, henv0]
                rw [if_pos hrs, if_pos hrs, if_pos (hrt_eq.trans hrt), hsp.1, hpt_eq.trans hpt, show (4 : ℂ) = 2 * 2 by norm_num, mul_smul]
                refine congrArg (fun X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) => ((2 * 2) ^ k : ℂ)⁻¹ • ((2 : ℂ) • ((2 : ℂ) • X))) ?_
                have hst_ne : s ≠ tP := fun h => by subst h; exact lt_irrefl _ hsp.2
                have commute_envRegOpRE_ne : ∀ {j₁ j₂ : Fin P.L}, j₁ ≠ j₂ →
                    ∀ (M₁ M₂ : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                      Commute (envRegOpRE (R := LC.Ref k) j₁ M₁) (envRegOpRE (R := LC.Ref k) j₂ M₂) :=
                  fun {j₁ j₂} hne M₁ M₂ => by
                    show _ * _ = _ * _; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                    simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
                    by_cases hrr : r₁ = r₂
                    · subst hrr
                      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
                      · simp only [if_true, one_mul]
                        rw [Finset.sum_eq_single (Function.update e₁ j₁ (e₂ j₁)),
                          Finset.sum_eq_single (Function.update e₁ j₂ (e₂ j₂))]
                        · simp only [Function.update_idem, if_true, Function.update_self,
                            Function.update_of_ne hne, Function.update_of_ne hne.symm]
                          have hiff : Function.update (Function.update e₁ j₁ (e₂ j₁)) j₂ none = Function.update e₂ j₂ none ↔
                              Function.update (Function.update e₁ j₂ (e₂ j₂)) j₁ none = Function.update e₂ j₁ none := by
                            constructor <;> intro h <;> funext q <;> by_cases h1 : q = j₁ <;> by_cases h2 : q = j₂
                            · subst h1; subst h2; exact absurd rfl hne
                            · subst h1; simp
                            · subst h2; simp [hne.symm]
                            · simpa [h1, h2] using congrFun h q
                            · subst h1; subst h2; exact absurd rfl hne
                            · subst h1; simp [hne]
                            · subst h2; simp
                            · simpa [h1, h2] using congrFun h q
                          by_cases hc : Function.update (Function.update e₁ j₂ (e₂ j₂)) j₁ none = Function.update e₂ j₁ none
                          · rw [if_pos (hiff.mpr hc), if_pos hc, mul_comm]
                          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring
                        · intro e' _ he'; split_ifs with h1 h2
                          · exfalso; apply he'; funext q
                            by_cases h1' : q = j₁
                            · rw [h1', Function.update_of_ne hne]; simpa [hne] using (congrFun h1 j₁).symm
                            · by_cases h2' : q = j₂
                              · rw [h2', Function.update_self]; simpa [hne.symm] using congrFun h2 j₂
                              · rw [Function.update_of_ne h2']; simpa [h1', h2'] using (congrFun h1 q).symm
                          all_goals simp
                        · intro h; exact absurd (Finset.mem_univ _) h
                        · intro e' _ he'; split_ifs with h1 h2
                          · exfalso; apply he'; funext q
                            by_cases h1' : q = j₁
                            · rw [h1', Function.update_self]; simpa [hne] using congrFun h2 j₁
                            · by_cases h2' : q = j₂
                              · rw [h2', Function.update_of_ne hne.symm]; simpa [hne.symm] using (congrFun h1 j₂).symm
                              · rw [Function.update_of_ne h1']; simpa [h1', h2'] using (congrFun h1 q).symm
                          all_goals simp
                        · intro h; exact absurd (Finset.mem_univ _) h
                      all_goals (first | exact fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [hq, Ne.symm hq] | exact fun h => absurd (Finset.mem_univ _) h)
                    · rw [Finset.sum_eq_zero fun ⟨q, _⟩ _ => by
                            by_cases h1 : r₁ = q
                            · subst h1; simp [hrr]
                            · simp [h1],
                          Finset.sum_eq_zero fun ⟨q, _⟩ _ => by
                            by_cases h1 : r₁ = q
                            · subst h1; simp [hrr]
                            · simp [h1]]
                have h1 : Commute (envRegOpRE (R := LC.Ref k) tP (ordPairOp true 1))
                    (envRegOpRE (R := LC.Ref k) s (ordPairOp false 1)) :=
                  commute_envRegOpRE_ne hst_ne.symm (ordPairOp true 1) (ordPairOp false 1)
                have h2 : Commute (envRegOpRE (R := LC.Ref k) tP (ordPairOp true 1))
                    (envRegOpRE (R := LC.Ref k) s (ordSignOp k)) :=
                  commute_envRegOpRE_ne hst_ne.symm (ordPairOp true 1) (ordSignOp k)
                have h3 : Commute (envRegOpRE (R := LC.Ref k) tP (ordSignOp k))
                    (envRegOpRE (R := LC.Ref k) s (ordPairOp false 1)) :=
                  commute_envRegOpRE_ne hst_ne.symm (ordSignOp k) (ordPairOp false 1)
                have h4 : Commute (envRegOpRE (R := LC.Ref k) tP (ordSignOp k))
                    (envRegOpRE (R := LC.Ref k) s (ordSignOp k)) :=
                  commute_envRegOpRE_ne hst_ne.symm (ordSignOp k) (ordSignOp k)
                have envRegOpRE_mul_loc : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                    envRegOpRE (R := LC.Ref k) j A * envRegOpRE (R := LC.Ref k) j B =
                      envRegOpRE (R := LC.Ref k) j (A * B) := fun j A B => by
                  ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                  simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
                  · simp only [if_true, one_mul]
                    by_cases hr : r₁ = r₂
                    · subst hr; simp only [if_true, one_mul]
                      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun c => Function.update e₁ j c))]
                      · rw [Finset.sum_image fun c₁ _ c₂ _ h => by simpa using congrFun h j]
                        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
                        · rw [if_pos hu]; exact Finset.sum_congr rfl fun c _ => by
                            have h2 : Function.update (Function.update e₁ j c) j none = Function.update e₂ j none := by
                              rw [Function.update_idem, hu]
                            simp [hu, h2]
                        · rw [if_neg hu]; exact Finset.sum_eq_zero fun c _ => by
                            have h2 : Function.update (Function.update e₁ j c) j none ≠ Function.update e₂ j none := by
                              rw [Function.update_idem]; exact hu
                            simp [hu]
                      · intro e' _ hnot
                        have hne : Function.update e₁ j none ≠ Function.update e' j none := fun he =>
                          hnot (Finset.mem_image.2 ⟨e' j, Finset.mem_univ _, funext fun q => by
                            by_cases hq : q = j
                            · subst hq; simp
                            · simpa [hq] using congrFun he q⟩)
                        simp [hne]
                    · simp [hr]
                  · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr'.symm]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have hcomm_env_op1_loc : ∀ (a : TC.Addr P.L), a ≠ .slotIn s → a ≠ .slotOut s →
                    ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (B : CMatrix (TC.Dat k)),
                      Commute (envRegOpRE (R := LC.Ref k) s M) (ℛ.op1 a B) := fun a ha1 ha2 M B => by
                  have hpi_op : ∀ (j : Fin P.L) (ℓ₀ : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k)),
                      (TC.Lens.snd (α := LC.Ref k) (TC.Lens.pi j ℓ₀)).op B =
                        envRegOpRE (R := LC.Ref k) j (ℓ₀.op B) := fun j ℓ₀ => by
                    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                    simp only [TC.Lens.op_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
                      TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
                    by_cases hr : r₁ = r₂
                    · subst hr; simp only [if_true, one_mul]
                      by_cases hu : Function.update e₁ j none = Function.update e₂ j none
                      · rw [if_pos hu]
                        cases h1 : ℓ₀.get (e₁ j) <;> cases h2 : ℓ₀.get (e₂ j) <;> simp
                        rename_i v₁ v₂
                        have heq : (r₁, Function.update e₁ j (ℓ₀.set (e₁ j) v₂)) = (r₁, e₂) ↔
                            ℓ₀.set (e₁ j) v₂ = e₂ j := by
                          constructor
                          · intro h; simpa using congrFun (congrArg Prod.snd h) j
                          · intro h; refine Prod.ext rfl (funext fun q => ?_)
                            by_cases hq : q = j
                            · subst hq; simpa using h
                            · simpa [hq] using congrFun hu q
                        by_cases hs : ℓ₀.set (e₁ j) v₂ = e₂ j
                        · rw [if_pos hs, if_pos (by simpa using heq.mpr hs)]
                        · rw [if_neg hs, if_neg (by simpa using fun h => hs (heq.mp h))]
                      · rw [if_neg hu]
                        cases h1 : ℓ₀.get (e₁ j) <;> cases h2 : ℓ₀.get (e₂ j) <;> simp
                        rename_i v₁ v₂
                        have hne : (r₁, Function.update e₁ j (ℓ₀.set (e₁ j) v₂)) ≠ (r₁, e₂) := fun h => hu (funext fun q => by
                          by_cases hq : q = j
                          · subst hq; simp
                          · have := congrFun (congrArg Prod.snd h) q; simpa [hq] using this)
                        simp [show Function.update e₁ j (ℓ₀.set (e₁ j) v₂) ≠ e₂ from fun h => hne (Prod.ext rfl h)]
                    · simp only [if_neg hr, zero_mul]
                      cases ℓ₀.get (e₁ j) <;> cases ℓ₀.get (e₂ j) <;>
                        simp only [Option.elim_none, Prod.mk.injEq, hr, false_and, if_false]
                  cases a with
                  | ref =>
                    have h_ref : ℛ.op1 .ref B = rL.op B ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
                      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
                      simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.op1_apply, TC.Lens.op_apply,
                        Matrix.kroneckerMap_apply, Matrix.one_apply, TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
                      by_cases he : e₁ = e₂
                      · subst he; simp only [if_true, mul_one]
                        cases rL.get r₁ <;> cases rL.get r₂ <;> simp
                        rename_i v₁ v₂
                        by_cases hs : rL.set r₁ v₂ = r₂ <;> simp [rL, hs]
                      · simp only [if_neg he, mul_zero]
                        cases rL.get r₁ <;> cases rL.get r₂ <;> simp [he]
                    rw [h_ref]
                    have h_env : envRegOpRE (R := LC.Ref k) s M =
                        (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.of fun e₁ e₂ =>
                          if Function.update e₁ s none = Function.update e₂ s none then M (e₁ s) (e₂ s) else 0 := rfl
                    rw [h_env]
                    show ((1 : CMatrix (LC.Ref k)) ⊗ₖ _) * (rL.op B ⊗ₖ 1) = (rL.op B ⊗ₖ 1) * ((1 : CMatrix (LC.Ref k)) ⊗ₖ _)
                    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
                  | slotIn j =>
                    have hjs : s ≠ j := fun h => ha1 (by rw [h])
                    have h_eq : ℛ.op1 (.slotIn j) B = envRegOpRE (R := LC.Ref k) j ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op B) :=
                      hpi_op j (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
                    rw [h_eq]; exact commute_envRegOpRE_ne hjs M _
                  | slotOut j =>
                    have hjs : s ≠ j := fun h => ha2 (by rw [h])
                    have h_eq : ℛ.op1 (.slotOut j) B = envRegOpRE (R := LC.Ref k) j ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op B) :=
                      hpi_op j (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
                    rw [h_eq]; exact commute_envRegOpRE_ne hjs M _
                  | out =>
                    have h0 : ℛ.op1 .out B = 0 := by
                      ext p q; simp [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.op1_apply, TC.refEnvLens, TC.Lens.empty, TC.Lens.link]
                    rw [h0]; exact Commute.zero_right _
                have commute_transU_op1_env : ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                    Commute (transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ) (envRegOpRE (R := LC.Ref k) s M) :=
                  fun M => (hcomm_env_op1_loc (.slotIn tP) (by simp [hst_ne.symm]) (by simp) M _).symm
                have commute_transU_op1_ne : ∀ (a : TC.Addr P.L),
                    a ≠ .slotIn tP →
                    ∀ (B : CMatrix (TC.Dat k)),
                      Commute (transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ) (ℛ.op1 a B) :=
                  fun a ha1 B => (ℛ.op1_commute ha1 B _).symm
                have h5 : Commute (transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ)
                    (envRegOpRE (R := LC.Ref k) s (ordPairOp false 1)) :=
                  commute_transU_op1_env _
                have h6 : Commute (transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ)
                    (envRegOpRE (R := LC.Ref k) s (ordSignOp k)) :=
                  commute_transU_op1_env _
                have h7 : Commute (transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ)
                    (Ji ℛ des P.pattern a s rExt .ref) := by
                  rw [Ji_eq_pauli_sum ℛ des P.pattern a s rExt (by simp)]
                  refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
                  exact (commute_transU_op1_ne .ref (by simp) _).mul_right
                    (commute_transU_op1_ne (.slotIn s) (by simp [hst_ne]) _)
                simp only [← Matrix.mul_assoc]
                rw [show envRegOpRE s (ordPairOp false 1) * envRegOpRE tP (ordPairOp true 1) *
                      envRegOpRE s (ordSignOp k) * envRegOpRE tP (ordSignOp k) *
                      Ji ℛ des P.pattern a s rExt .ref *
                      transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ =
                    envRegOpRE tP (ordSignOp k) * envRegOpRE tP (ordPairOp true 1) *
                      transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ *
                      (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) *
                        Ji ℛ des P.pattern a s rExt .ref) by
                    have h_os := (commute_ordSignOp_ordPairOp (k := k) false 1)
                    have h_ot := (commute_ordSignOp_ordPairOp (k := k) true 1)
                    have hcomm_ss : envRegOpRE (R := LC.Ref k) s (ordPairOp false 1) *
                        envRegOpRE s (ordSignOp k) =
                        envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) := by
                      rw [envRegOpRE_mul_loc, envRegOpRE_mul_loc, h_os.symm.eq]
                    have hcomm_tt : envRegOpRE (R := LC.Ref k) tP (ordPairOp true 1) *
                        envRegOpRE tP (ordSignOp k) =
                        envRegOpRE tP (ordSignOp k) * envRegOpRE tP (ordPairOp true 1) := by
                      rw [envRegOpRE_mul_loc, envRegOpRE_mul_loc, h_ot.symm.eq]
                    calc envRegOpRE s (ordPairOp false 1) * envRegOpRE tP (ordPairOp true 1) *
                          envRegOpRE s (ordSignOp k) * envRegOpRE tP (ordSignOp k) *
                          Ji ℛ des P.pattern a s rExt .ref *
                          transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ
                        = envRegOpRE tP (ordPairOp true 1) * envRegOpRE s (ordPairOp false 1) *
                          envRegOpRE s (ordSignOp k) * envRegOpRE tP (ordSignOp k) *
                          Ji ℛ des P.pattern a s rExt .ref *
                          transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ := by
                            rw [h1.symm.eq]
                      _ = envRegOpRE tP (ordPairOp true 1) * envRegOpRE tP (ordSignOp k) *
                          envRegOpRE s (ordPairOp false 1) * envRegOpRE s (ordSignOp k) *
                          Ji ℛ des P.pattern a s rExt .ref *
                          transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ := by
                            simp only [Matrix.mul_assoc]
                            rw [← Matrix.mul_assoc (envRegOpRE s (ordSignOp k)) (envRegOpRE tP (ordSignOp k)),
                              h4.symm.eq,
                              Matrix.mul_assoc (envRegOpRE tP (ordSignOp k)),
                              ← Matrix.mul_assoc (envRegOpRE s (ordPairOp false 1)) (envRegOpRE tP (ordSignOp k)),
                              h3.symm.eq]
                            simp only [Matrix.mul_assoc]
                      _ = envRegOpRE tP (ordSignOp k) * envRegOpRE tP (ordPairOp true 1) *
                          transURef P rL hrL des θ_val tP rExt (LC.pauli H)ᵀ *
                          (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) *
                            Ji ℛ des P.pattern a s rExt .ref) := by
                            simp only [Matrix.mul_assoc]
                            rw [← Matrix.mul_assoc (envRegOpRE tP (ordPairOp true 1)) (envRegOpRE tP (ordSignOp k)),
                              hcomm_tt,
                              Matrix.mul_assoc (envRegOpRE tP (ordSignOp k)),
                              ← Matrix.mul_assoc (envRegOpRE s (ordPairOp false 1)) (envRegOpRE s (ordSignOp k)),
                              hcomm_ss,
                              Matrix.mul_assoc (envRegOpRE s (ordSignOp k)),
                              h7.symm.eq,
                              ← Matrix.mul_assoc (envRegOpRE s (ordPairOp false 1)) _ _,
                              h5.symm.eq,
                              Matrix.mul_assoc (transURef _ _ _ _ _ _ _ _),
                              ← Matrix.mul_assoc (envRegOpRE s (ordSignOp k)) _ _,
                              h6.symm.eq]
                            simp only [Matrix.mul_assoc]]
                simp only [Matrix.mul_assoc]; rfl
              · rw [if_neg (fun h => hrt h.2)]; dsimp only [M_pair]
                rw [if_pos (hpt_eq.trans hpt)]
                have h0env : envRegOpRE (R := LC.Ref k) tP (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by ext a b; simp [envRegOpRE]
                exact Finset.sum_eq_zero fun s _ => by
                  dsimp only [tP] at hrt_eq h0env
                  simp [hrt_eq, hrt, h0env]
            · rw [if_neg (fun h => hpt h.1)]; dsimp only [M_pair]; rw [if_neg (by rwa [hpt_eq])]
          rw [heq_M]
        have hblk' := congrFun (congrFun hblk (r₁, truncEnvPrefix P i e₁)) (r₂, truncEnvPrefix P i e₂)
        have hem1 : embedEnvPrefix P i (truncEnvPrefix P i e₁) = e₁ := funext fun j => by
          dsimp only [embedEnvPrefix, truncEnvPrefix]; split_ifs with hj; rfl; exact (he₁ j (not_lt.mp hj)).symm
        have hem2 : embedEnvPrefix P i (truncEnvPrefix P i e₂) = e₂ := funext fun j => by
          dsimp only [embedEnvPrefix, truncEnvPrefix]; split_ifs with hj; rfl; exact (he₂ j (not_lt.mp hj)).symm
        dsimp only [Matrix.of_apply] at hblk'
        rw [hem1, hem2] at hblk'
        have hblk_mat : (Matrix.of fun (x x_1 : LC.Ref k × TC.Env (prefixProto P i).L (LC.Lab2 k ⊕ LC.Lab2 k)) =>
            M_sum (fun j => if hj : j.1 < i.1 then r₀ ⟨j.1, hj⟩ else none)
              (x.1, embedEnvPrefix P i x.2) (x_1.1, embedEnvPrefix P i x_1.2)) = cfTerm := by
          convert hblk using 2
        rw [Matrix.mul_assoc]
        change ((devOutRef (LC.Ref k) (prefixProto P i).L des r₀)ᴴ *
          ((Matrix.of fun (x x_1 : LC.Ref k × TC.Env (prefixProto P i).L (LC.Lab2 k ⊕ LC.Lab2 k)) =>
            M_sum (fun j => if hj : j.1 < i.1 then r₀ ⟨j.1, hj⟩ else none)
              (x.1, embedEnvPrefix P i x.2) (x_1.1, embedEnvPrefix P i x_1.2)) *
            devOutRef (LC.Ref k) (prefixProto P i).L des r₀))
          (r₁, truncEnvPrefix P i e₁) (r₂, truncEnvPrefix P i e₂) = _
        rw [hblk_mat, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        congr 1; simp only [Matrix.mul_sum, Finset.sum_mul]; convert rfl
      · intro r; exact suppLERE_sum _ fun t ht => by
          have hti : t.1 < i.1 := (Finset.mem_filter.mp ht).2
          exact suppLERE_mono (by omega : t.1 ≤ i.1 - 1) (hM_pair_supp t r)
      · intro r r' hrr; exact Finset.sum_congr rfl fun t ht => by
          have hti : t.1 < i.1 := (Finset.mem_filter.mp ht).2
          dsimp only [M_pair]; by_cases hpt : P.pattern t = true
          · rw [if_pos hpt, if_pos hpt]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hst : s.1 < t.1 := (Finset.mem_filter.mp hs).2.2
            have hJi := Ji_dependsBefore ℛ des P.pattern a s .ref r r' fun j hj => hrr j (by omega)
            have hEst := EstSample_dependsBefore ℛ des P.pattern a s t r r' fun j hj => hrr j (by omega)
            have hpri := Ui_dependsBefore des P.pattern θ_val t (LC.pauli H)ᵀ r r'
              fun j hj => hrr j (by omega)
            simp only [hrr s (by omega), hrr t hti, hJi, hEst]
            have htr_eq : transURef P rL hrL des θ_val t r (LC.pauli H)ᵀ =
                transURef P rL hrL des θ_val t r' (LC.pauli H)ᵀ := by
              exact congrArg (ℛ.op1 (.slotIn t)) hpri
            rw [htr_eq]
          · rw [if_neg hpt, if_neg hpt]
      · intro hi0 r; exact Finset.sum_eq_zero fun t ht => by
          have := (Finset.mem_filter.mp ht).2; omega
    funext ⟨x, r₁, e₁⟩
    simp only [Matrix.mulVec, dotProduct, liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun ⟨x', r₂, e₂⟩ _ => ?_
    by_cases h0 : hist (x', r₂, e₂) = 0
    · simp [h0]
    · by_cases hx : x = x'
      · subst hx
        have hge2 := historyWith_blank_ge P (LC.slotOp P (LC.Ref k) VA VB) (slotOp_preserves_ne P VA VB)
          (LC.basisInput S false) i.1 (x, r₂, e₂) h0
        by_cases hge1 : ∀ j : Fin P.L, i.1 ≤ j.1 → e₁ j = none
        · rw [hcoeff_eq r₁ r₂ e₁ e₂ hge1 hge2]
        · have h0L : (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
              ∑ r, (devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r)
              (r₁, e₁) (r₂, e₂) = 0 := by
            have hreg_none_r : ∀ (sr : SampleRec des) (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
                regKraus des sr c none ≠ 0 → c = none := fun sr c hc => by
              cases sr with
              | none =>
                simp only [regKraus, Matrix.diagonal_apply] at hc
                by_contra h; exact hc (if_neg h)
              | some kv =>
                rcases kv with ⟨ku, kv'⟩
                simp only [regKraus, Matrix.of_apply, ordPart] at hc
                cases ordPart c <;> simp at hc
            have hreg_none_l : ∀ (sr : SampleRec des) (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
                regKraus des sr none c ≠ 0 → c = none := fun sr c hc => by
              cases sr with
              | none =>
                simp only [regKraus, Matrix.diagonal_apply] at hc
                by_contra h; exact hc (if_neg (Ne.symm h))
              | some kv =>
                rcases kv with ⟨ku, kv'⟩
                simp only [regKraus, Matrix.of_apply, ordPart] at hc
                cases ordPart c <;> simp at hc
            have hzero_r : ∀ (t : Fin P.L), t.1 < i.1 → ∀ (r : SampleSeq P.L des),
                ((devOutRef (LC.Ref k) P.L des r)ᴴ * M_pair t r * devOutRef (LC.Ref k) P.L des r)
                  (r₁, e₁) (r₂, e₂) = 0 := fun t hti r => by
              have hM0 : ∀ q₁ q₂ f₁ f₂, (∃ j : Fin P.L, i.1 ≤ j.1 ∧ f₁ j ≠ f₂ j) →
                  M_pair t r (q₁, f₁) (q₂, f₂) = 0 := fun q₁ q₂ f₁ f₂ ⟨j, hj, hne⟩ => by
                have hsm : SuppLERE (i.1 - 1) (M_pair t r) := suppLERE_mono (by omega) (hM_pair_supp t r)
                rw [hsm q₁ q₂ f₁ f₂, if_neg]; intro h; exact hne (h j (by omega))
              push Not at hge1; obtain ⟨j, hj, hne_j⟩ := hge1
              have he2j : e₂ j = none := hge2 j hj
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun p₂ _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_eq_zero fun p₁ _ => ?_
              by_cases h1 : p₁.2 j = p₂.2 j
              · by_cases h2 : p₂.2 j = none
                · have hp1j : p₁.2 j = none := h1.trans h2
                  have hdev0 : (devOutRef (LC.Ref k) P.L des r)ᴴ (r₁, e₁) p₁ = 0 := by
                    by_contra hnz
                    have hnz' : devOutRef (LC.Ref k) P.L des r p₁ (r₁, e₁) ≠ 0 := by
                      simpa [Matrix.conjTranspose_apply] using hnz
                    simp only [devOutRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at hnz'
                    have hprod := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hnz') j (Finset.mem_univ j)
                    rw [hp1j] at hprod
                    exact hne_j (hreg_none_l (r j) (e₁ j) hprod)
                  rw [hdev0, zero_mul, zero_mul]
                · have hdev0 : devOutRef (LC.Ref k) P.L des r p₂ (r₂, e₂) = 0 := by
                    by_contra hnz
                    simp only [devOutRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at hnz
                    have hprod := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hnz) j (Finset.mem_univ j)
                    rw [he2j] at hprod
                    exact h2 (hreg_none_r (r j) (p₂.2 j) hprod)
                  rw [hdev0, mul_zero]
              · rw [hM0 p₁.1 p₂.1 p₁.2 p₂.2 ⟨j, hj, h1⟩, mul_zero, zero_mul]
            rw [Matrix.sum_apply]
            refine Finset.sum_eq_zero fun t ht => ?_
            rw [Matrix.sum_apply]
            exact Finset.sum_eq_zero fun r _ => hzero_r t (Finset.mem_filter.mp ht).2 r
          have h0R : liftPrefix P i (coeffFirst (prefixProto P i) rL hrL des a θ_val H) (r₁, e₁) (r₂, e₂) = 0 := by
            simp only [liftPrefix, Matrix.of_apply]
            exact if_neg fun h => hge1 fun j hj => by rw [h j hj]; exact hge2 j hj
          rw [h0L, h0R]
      · simp [hx]
  have hL_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
        liftRunRE P (derivBV P des a θ_val H t) *ᵥ hist =
      liftRunRE P (liftPrefix P i (coeffFirst (prefixProto P i) rL hrL des a θ_val H)) *ᵥ hist := by
    rw [Finset.sum_congr rfl fun t ht => hswap_ord t (Finset.mem_filter.mp ht).2]
    rw [← Matrix.sum_mulVec, ← hM_eq_lift]; congr 1
    ext p₁ p₂; simp [liftRunRE, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [show (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
      liftRunRE P (derivBV P des a θ_val H t) *ᵥ hist) =
      liftRunRE P (liftPrefix P i (coeffFirst (prefixProto P i) rL hrL des a θ_val H)) *ᵥ hist from hL_eq]
  -- Match `‖liftRunRE P (liftPrefix P i C) *ᵥ hist‖²` with `‖liftRE (prefixProto P i) C *ᵥ final'‖²`.
  let C := coeffFirst (prefixProto P i) rL hrL des a θ_val H
  have hpost' : ∀ v : LC.Omega (prefixProto P i) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω', ‖(LC.postOp (prefixProto P i) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ v) ω'‖ ^ 2 =
        ∑ ω', ‖v ω'‖ ^ 2 := fun v => by
    simp_rw [sum_normSq_eq_re_dot]; congr 1
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      postOp_adj_mul, Matrix.one_mulVec]
  have hfin_eq : liftRE (prefixProto P i) C *ᵥ LC.final (prefixProto P i) VA VB (LC.basisInput S false) =
      LC.postOp (prefixProto P i) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        (liftRunRE (prefixProto P i) C *ᵥ hist') := by
    change liftRE (prefixProto P i) C *ᵥ (LC.postOp (prefixProto P i) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ hist') =
      LC.postOp (prefixProto P i) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ (liftRunRE (prefixProto P i) C *ᵥ hist')
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, liftRE_postOp_eq]
  rw [hfin_eq, hpost']
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        ∀ j : Fin P.L, i.1 ≤ j.1 → ω.2.2 j = none)) (Finset.subset_univ _) fun ω _ hnot => by
    have h0 : (liftRunRE P (liftPrefix P i C) *ᵥ hist) ω = 0 := by
      simp only [Matrix.mulVec, dotProduct, liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
        liftPrefix, Matrix.of_apply]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases hw : hist ω' = 0
      · simp [hw]
      · have hge2 := historyWith_blank_ge P (LC.slotOp P (LC.Ref k) VA VB) (slotOp_preserves_ne P VA VB)
          (LC.basisInput S false) i.1 ω' hw
        have hne : ¬ (∀ j : Fin P.L, i.1 ≤ j.1 → ω.2.2 j = ω'.2.2 j) :=
          fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun j hj => by rw [h j hj, hge2 j hj]⟩)
        rw [if_neg hne, mul_zero, zero_mul]
    change ‖(liftRunRE P (liftPrefix P i C) *ᵥ hist) ω‖ ^ 2 = 0
    simp [h0]]
  symm
  refine Finset.sum_bij (fun ω' _ => (ω'.1, ω'.2.1, embedEnvPrefix P i ω'.2.2)) ?_ ?_ ?_ ?_
  · intro ω' _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
      simp [embedEnvPrefix, not_lt.mpr hj]⟩
  · intro ⟨x1, r1, e1⟩ _ ⟨x2, r2, e2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (Prod.ext heq.2.1 (funext fun j => by
      have := congrFun heq.2.2 ⟨j.1, lt_trans j.2 i.2⟩
      dsimp only [embedEnvPrefix] at this
      rwa [dif_pos (show j.1 < i.1 from j.2), dif_pos (show j.1 < i.1 from j.2)] at this))
  · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    refine ⟨(ω.1, ω.2.1, truncEnvPrefix P i ω.2.2), Finset.mem_univ _,
      Prod.ext rfl (Prod.ext rfl (funext fun j => by
        dsimp [embedEnvPrefix, truncEnvPrefix]; split_ifs with hj; rfl; exact (hω j (not_lt.mp hj)).symm))⟩
  · intro ⟨x, r, e⟩ _
    congr 2
    simp only [Matrix.mulVec, dotProduct, liftRunRE, Matrix.kroneckerMap_apply,
      Matrix.one_apply, liftPrefix, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, one_mul]
    symm
    calc ∑ ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          (if ∀ j : Fin P.L, i.1 ≤ j.1 → embedEnvPrefix P i e j = ω'.2.2 j then
            if x = ω'.1 then
              C (r, truncEnvPrefix P i (embedEnvPrefix P i e)) (ω'.2.1, truncEnvPrefix P i ω'.2.2) * hist ω'
            else 0
          else 0)
        = ∑ ω' ∈ Finset.univ.filter (fun ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
            ∀ j : Fin P.L, i.1 ≤ j.1 → ω'.2.2 j = none),
            (if x = ω'.1 then C (r, e) (ω'.2.1, truncEnvPrefix P i ω'.2.2) *
              hist' (ω'.1, ω'.2.1, truncEnvPrefix P i ω'.2.2) else 0) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω' _ => ?_
          have hhp : hist ω' = if ∀ j : Fin P.L, i.1 ≤ j.1 → ω'.2.2 j = none then
              hist' (ω'.1, ω'.2.1, truncEnvPrefix P i ω'.2.2) else 0 :=
            historyWith_prefixProto_eq P i VA VB (LC.basisInput S false) i.1 le_rfl ω'
          rw [hhp]
          by_cases hge : ∀ j : Fin P.L, i.1 ≤ j.1 → ω'.2.2 j = none
          · have htr : truncEnvPrefix P i (embedEnvPrefix P i e) = e :=
              funext fun j => by simp [truncEnvPrefix, embedEnvPrefix, j.2]
            have hmatch : ∀ j : Fin P.L, i.1 ≤ j.1 → embedEnvPrefix P i e j = ω'.2.2 j :=
              fun j hj => by simp [embedEnvPrefix, not_lt.mpr hj, hge j hj]
            rw [if_pos hmatch, if_pos hge, if_pos hge, htr]
          · have hnmatch : ¬ (∀ j : Fin P.L, i.1 ≤ j.1 → embedEnvPrefix P i e j = ω'.2.2 j) :=
              fun h => hge fun j hj => by rw [← h j hj]; simp [embedEnvPrefix, not_lt.mpr hj]
            rw [if_neg hnmatch, if_neg hge]
      _ = _ := by
          symm; refine Finset.sum_bij (fun q _ => (q.1, q.2.1, embedEnvPrefix P i q.2.2)) ?_ ?_ ?_ ?_
          · intro q _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj; simp [embedEnvPrefix, not_lt.mpr hj]
          · intro q₁ _ q₂ _ heq; simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.1 (Prod.ext heq.2.1 (funext fun j => by
              have := congrFun heq.2.2 ⟨j.1, lt_trans j.2 i.2⟩
              dsimp only [embedEnvPrefix] at this
              rwa [dif_pos (show j.1 < i.1 from j.2), dif_pos (show j.1 < i.1 from j.2)] at this))
          · intro ω' hω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω'
            refine ⟨(ω'.1, ω'.2.1, truncEnvPrefix P i ω'.2.2), Finset.mem_univ _,
              Prod.ext rfl (Prod.ext rfl (funext fun j => by
                dsimp [embedEnvPrefix, truncEnvPrefix]; split_ifs with hj; rfl; exact (hω' j (not_lt.mp hj)).symm))⟩
          · intro q _; have htr : truncEnvPrefix P i (embedEnvPrefix P i q.2.2) = q.2.2 :=
              funext fun j => by simp [truncEnvPrefix, embedEnvPrefix, j.2]
            rw [htr]

set_option maxHeartbeats 1200000 in
/-- Apply the sampled first-coefficient bound after orthogonality on a fresh half. -/
private theorem derivV_gt_sq_le_aux (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := by
  have hpt : ∀ θ : LC.Theta2 k,
      ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 ≤
        (256 * (10 : ℝ) ^ 16 / cs.lam) * (HP.β * HP.b ^ 2) := fun θ => by
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    let slots := LC.slotOp P (LC.Ref k) VA VB
    let v (i : Fin P.L) : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
        ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBV P des HP.a HP.a H t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i)) ψ
    have hv_eq : derivDV_gt P S des HP.a HP.a p θ = ∑ i : Fin P.L, v i := rfl
    have hv_prop : ∀ i : Fin P.L,
        v i = LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (propagateFrom P slots (i.1 + 1) (P.L - (i.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
              (∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ
                  (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
                    liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ
                      LC.historyWith P slots ψ i.1)))) := fun i => by
      dsimp only [v]
      simp_rw [Matrix.mulVec_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [Finset.sum_congr rfl fun t ht => ?_]
      · exact (by
          have hti : t.1 < i.1 := (Finset.mem_filter.mp ht).2
          rw [runWith_insAt_eq_propagate, Matrix.mulVec_mulVec]
          rw [show LC.lift P (derivBV P des HP.a HP.a H t) *
                LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *
                liftRunRE P (derivBV P des HP.a HP.a H t) from
            liftRE_postOp_eq P _]
          rw [← Matrix.mulVec_mulVec]
          have hsupp : SuppLERE t.1 (derivBV P des HP.a HP.a H t) :=
            derivBV_eq_prefix P des HP.a HP.a H t
          have hcomm1 := (commute_liftRunRE_propagateFrom P VA VB (by omega : t.1 < i.1 + 1)
            hsupp (P.L - (i.1 + 1))).eq
          have hcomm2 := (liftRunRE_midOp_comm P (derivBV P des HP.a HP.a H t) i).eq
          have hcomm3 := (suppLERE_commute_slotOp_gt P 0 (derivDVB_v S H θ) hti hsupp).eq
          change LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (liftRunRE P _ *ᵥ (propagateFrom P slots (i.1 + 1) (P.L - (i.1 + 1)) *ᵥ _)) = _
          rw [Matrix.mulVec_mulVec _ (liftRunRE P _) (propagateFrom P slots _ _),
            hcomm1, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ (liftRunRE P _) (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i),
            hcomm2, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ (liftRunRE P _) (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i),
            hcomm3, ← Matrix.mulVec_mulVec] :
          LC.lift P (derivBV P des HP.a HP.a H t) *ᵥ
              LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i)) ψ =
            LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              (propagateFrom P slots (i.1 + 1) (P.L - (i.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                  (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ
                    (liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ
                      LC.historyWith P slots ψ i.1)))))
    have hv_zero_A : ∀ i : Fin P.L, P.pattern i = false → v i = 0 := fun i hi => by
      rw [hv_prop i]
      have h0 : ∀ H, LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i = 0 := fun H => by
        classical
        ext (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) ω
        simp only [LC.slotOp_apply, Matrix.zero_apply]
        by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2
        · rw [if_pos hc]
          cases ω'.2.2 i with
          | none => rfl
          | some l => cases l <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, TC.krausOf, hi]
        · rw [if_neg hc]
      simp [h0]
    have hblank_step : ∀ (i : Fin P.L)
        (u : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
        (h : ∀ ω, u ω ≠ 0 → ∀ j : Fin P.L, i.1 ≤ j.1 → ω.2.2 j = none)
        (E : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)))
        (hE : ∀ ω' ω, E ω' ω ≠ 0 → ∀ j : Fin P.L, j ≠ i → ω'.2.2 j = ω.2.2 j),
        ∀ ω, (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ (E *ᵥ u)) ω ≠ 0 →
          ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none := fun i u hu E hE ω hω j hj => by
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
      have hmid : ω.2.2 = ω₁.2.2 := by
        have hm' := left_ne_zero_of_mul h1
        simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
        have : ω.2 = ω₁.2 := by by_contra hc; rw [if_neg hc, mul_zero] at hm'; exact hm' rfl
        exact congrArg Prod.snd this
      obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
      have hji : j ≠ i := fun he => by have := congrArg Fin.val he; omega
      rw [hmid, hE ω₁ ω₂ (left_ne_zero_of_mul h2) j hji]
      exact hu ω₂ (right_ne_zero_of_mul h2) j (by omega)
    have hblank_lift : ∀ (i : Fin P.L) (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
        (hM : SuppLERE (i.1 - 1) M) (hi0 : 0 < i.1),
        ∀ ω, (liftRunRE P M *ᵥ LC.historyWith P slots ψ i.1) ω ≠ 0 →
          ∀ j : Fin P.L, i.1 ≤ j.1 → ω.2.2 j = none := fun i M hM hi0 ω hω j hj => by
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
      have hlm := left_ne_zero_of_mul h1
      simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply] at hlm
      have hme := right_ne_zero_of_mul hlm
      have hge := historyWith_blank_ge P slots (slotOp_preserves_ne P VA VB) ψ i.1 ω₁ (right_ne_zero_of_mul h1) j hj
      have hs := hM ω.2.1 ω₁.2.1 ω.2.2 ω₁.2.2
      rw [hs] at hme
      by_cases hcond : ∀ t : Fin P.L, (i.1 - 1) + 1 ≤ t.1 → ω.2.2 t = ω₁.2.2 t
      · rw [hcond j (by omega), hge]
      · rw [if_neg hcond] at hme; exact absurd rfl hme
    have horth : ∀ i₁ i₂ : Fin P.L, i₁.1 < i₂.1 → star (v i₁) ⬝ᵥ v i₂ = 0 := fun i₁ i₂ hlt => by
      have hi2_pos : 0 < i₂.1 := by omega
      have hpost_cancel : ∀ a b, star (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ a) ⬝ᵥ
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ b) = star a ⬝ᵥ b := fun a b => by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          postOp_adj_mul, Matrix.one_mulVec]
      have hmid_cancel : ∀ j a b, star (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ a) ⬝ᵥ
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ b) = star a ⬝ᵥ b := fun j a b => by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          midOp_adj_mul, Matrix.one_mulVec]
      let ξ₁ := ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₁ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₁.1),
            liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i₁.1)
      let ξ₂ := ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₂ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₂.1),
            liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i₂.1)
      have hξ₁_supp : ∀ ω, ξ₁ ω ≠ 0 → ∀ j : Fin P.L, i₁.1 + 1 ≤ j.1 → ω.2.2 j = none := by
        intro ω hω j hj
        have hω' : ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₁ *ᵥ
              ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₁.1),
                liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i₁.1) ω ≠ 0 := by
          rw [← Finset.sum_apply]; exact hω
        obtain ⟨H, _, hHne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω'
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hHne)
        have hji : j ≠ i₁ := fun he => by have := congrArg Fin.val he; omega
        rw [slotOp_preserves_ne P 0 (derivDVB_v S H θ) i₁ ω ω₁ (left_ne_zero_of_mul h1) j hji]
        have h1r : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₁.1),
            (liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i₁.1) ω₁ ≠ 0 := by
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply] using right_ne_zero_of_mul h1
        obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1r
        have hti : t.1 < i₁.1 := (Finset.mem_filter.mp ht).2
        have hst : SuppLERE (i₁.1 - 1) (derivBV P des HP.a HP.a H t) :=
          suppLERE_mono (by omega) (derivBV_eq_prefix P des HP.a HP.a H t)
        exact hblank_lift i₁ _ hst (by omega) ω₁ htne j (by omega)
      have hξ₂_supp : ∀ ω, ξ₂ ω ≠ 0 → ∀ j : Fin P.L, i₂.1 + 1 ≤ j.1 → ω.2.2 j = none := by
        intro ω hω j hj
        have hω' : ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₂ *ᵥ
              ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₂.1),
                liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i₂.1) ω ≠ 0 := by
          rw [← Finset.sum_apply]; exact hω
        obtain ⟨H, _, hHne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω'
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hHne)
        have hji : j ≠ i₂ := fun he => by have := congrArg Fin.val he; omega
        rw [slotOp_preserves_ne P 0 (derivDVB_v S H θ) i₂ ω ω₁ (left_ne_zero_of_mul h1) j hji]
        have h1r : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₂.1),
            (liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i₂.1) ω₁ ≠ 0 := by
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply] using right_ne_zero_of_mul h1
        obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1r
        have hti : t.1 < i₂.1 := (Finset.mem_filter.mp ht).2
        have hst : SuppLERE (i₂.1 - 1) (derivBV P des HP.a HP.a H t) :=
          suppLERE_mono (by omega) (derivBV_eq_prefix P des HP.a HP.a H t)
        exact hblank_lift i₂ _ hst hi2_pos ω₁ htne j (by omega)
      have hmid_blank : ∀ (i : Fin P.L) (u : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
          (hu : ∀ ω, u ω ≠ 0 → ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none),
          ∀ ω, (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω ≠ 0 →
            ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none := fun i u hu ω hω j hj => by
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
        have hmid : ω.2.2 = ω₁.2.2 := by
          have hm' := left_ne_zero_of_mul h1
          simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
          have : ω.2 = ω₁.2 := by by_contra hc; rw [if_neg hc, mul_zero] at hm'; exact hm' rfl
          exact congrArg Prod.snd this
        rw [hmid]; exact hu ω₁ (right_ne_zero_of_mul h1) j hj
      have hξ₁_split : propagateFrom P slots (i₁.1 + 1) (P.L - (i₁.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₁ *ᵥ ξ₁) =
          propagateFrom P slots (i₂.1 + 1) (P.L - (i₂.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₂ *ᵥ
              (slots i₂ *ᵥ (propagateFrom P slots (i₁.1 + 1) (i₂.1 - (i₁.1 + 1)) *ᵥ
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₁ *ᵥ ξ₁)))) := by
        have hsplit : ∀ a b c : ℕ,
            propagateFrom P slots a (b + c) = propagateFrom P slots (a + b) c * propagateFrom P slots a b := by
          intro a b c; induction c with
          | zero => simp [propagateFrom]
          | succ c ih =>
            have h1 : b + (c + 1) = (b + c) + 1 := by omega
            rw [h1, propagateFrom, propagateFrom, ih]
            by_cases h : (a + b) + c < P.L
            · have h' : a + (b + c) < P.L := by omega
              rw [dif_pos h, dif_pos h', ← Matrix.mul_assoc]
              have hfin : (⟨(a + b) + c, h⟩ : Fin P.L) = ⟨a + (b + c), h'⟩ := Fin.ext (by dsimp; omega)
              rw [hfin]
            · have h' : ¬ a + (b + c) < P.L := by omega
              rw [dif_neg h, dif_neg h']
        rw [show P.L - (i₁.1 + 1) = (i₂.1 - (i₁.1 + 1)) + (1 + (P.L - (i₂.1 + 1))) by have := i₂.2; omega,
          hsplit, hsplit, show (i₁.1 + 1) + (i₂.1 - (i₁.1 + 1)) = i₂.1 by omega,
          show (propagateFrom P slots i₂.1 1) = LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₂ * slots i₂ by
            simp [propagateFrom, i₂.2]]
        simp only [← Matrix.mulVec_mulVec]
      rw [hv_prop i₁, hv_prop i₂, hpost_cancel]
      change star (propagateFrom P slots (i₁.1 + 1) (P.L - (i₁.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₁ *ᵥ ξ₁)) ⬝ᵥ
          (propagateFrom P slots (i₂.1 + 1) (P.L - (i₂.1 + 1)) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₂ *ᵥ ξ₂)) = 0
      rw [hξ₁_split, dot_propagateFrom_eq P slots
          (LC.slotOp_adj_mul P VA VB (LC.boxA2_iso S hp (by norm_num) 0 0 θ) (LC.boxB2_iso S θ))
          (slotOp_preserves_ne P VA VB) (i₂.1 + 1) (P.L - (i₂.1 + 1)) _ _
          (hblank_step i₂ _ (fun ω hω j hj =>
            blank_propagateFrom P slots (slotOp_preserves_ne P VA VB) (i₁.1 + 1) (i₂.1 - (i₁.1 + 1)) _
              (hmid_blank i₁ ξ₁ hξ₁_supp) ω hω j (by omega)) (slots i₂) (slotOp_preserves_ne P VA VB i₂))
          (hmid_blank i₂ ξ₂ hξ₂_supp), hmid_cancel]
      -- Now `(slots i₂)ᴴ * slotOp 0 (derivDVB_v H) i₂ = 0`!
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp_rw [ξ₂, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun H hH => ?_
      have hH0 : H ≠ 0 := (Finset.mem_erase.mp hH).1
      rw [Matrix.mulVec_mulVec]
      have hzero_mat : (slots i₂)ᴴ * LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₂ = 0 := by
        by_cases hbi : P.pattern i₂ = true
        · ext ⟨⟨x₁, m₁⟩, r₁, e₁⟩ ⟨⟨x₂, m₂⟩, r₂, e₂⟩
          rw [Matrix.mul_apply, Matrix.zero_apply]
          by_cases hbase : m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update e₁ i₂ none = Function.update e₂ i₂ none ∧ e₁ i₂ = none ∧ e₂ i₂ = none
          · rcases hbase with ⟨hm, hr, he, hb1, hb2⟩
            subst hm; subst hr
            have heq_e : e₁ = e₂ := funext fun j => by
              by_cases hj : j = i₂; subst hj; rw [hb1, hb2]; have := congrFun he j; simpa [hj] using this
            subst heq_e
            have hsum : ∑ ω', star (slots i₂ ω' ((x₁, m₁), r₁, e₁)) *
                  LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₂ ω' ((x₂, m₁), r₁, e₁) =
                ((LC.boxB2 S θ)ᴴ * derivDVB_v S H θ) x₁ x₂ := by
              rw [Matrix.mul_apply]
              symm
              calc ∑ q : Fin D × LC.Lab2 k, (LC.boxB2 S θ)ᴴ x₁ q * derivDVB_v S H θ q x₂
                  = ∑ ω' ∈ Finset.univ.filter (fun ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                      ω'.1.2 = m₁ ∧ ω'.2.1 = r₁ ∧ Function.update ω'.2.2 i₂ none = e₁ ∧
                      ∃ b : LC.Lab2 k, ω'.2.2 i₂ = some (.inr b)),
                      star (slots i₂ ω' ((x₁, m₁), r₁, e₁)) *
                        LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₂ ω' ((x₂, m₁), r₁, e₁) := by
                    refine Finset.sum_bij (fun q _ => ((q.1, m₁), r₁, Function.update e₁ i₂ (some (.inr q.2))))
                      ?_ ?_ ?_ ?_
                    · intro ⟨d, b⟩ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Function.update_self]
                      exact ⟨funext fun j => by by_cases hj : j = i₂; subst hj; simp [hb1]; simp [hj], b, rfl⟩
                    · intro ⟨d1, b1⟩ _ ⟨d2, b2⟩ _ heq
                      simp only [Prod.mk.injEq] at heq
                      have h2 := congrFun heq.2.2 i₂; simp at h2
                      exact Prod.ext heq.1.1 h2
                    · intro ω' hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                      obtain ⟨hm', hr', hu', b, hbi'⟩ := hmem
                      refine ⟨(ω'.1.1, b), Finset.mem_univ _, ?_⟩
                      rcases ω' with ⟨⟨a1, a2⟩, rr, ee⟩; dsimp only at hm' hr' hu' hbi'
                      subst hm'; subst hr'
                      exact Prod.ext rfl (Prod.ext rfl (funext fun j => by
                        by_cases hj : j = i₂
                        · subst hj; simp [hbi']
                        · have := congrFun hu' j; simpa [hj] using this.symm))
                    · intro ⟨d, b⟩ _
                      have hupd : Function.update (Function.update e₁ i₂ (some (.inr b))) i₂ none = e₁ :=
                        funext fun j => by
                          by_cases hj : j = i₂
                          · subst hj; simp [hb1]
                          · simp [hj]
                      simp only [slots, LC.slotOp_apply, hupd, and_self, if_true,
                        Function.update_self, Option.elim_some, Sum.elim_inr,
                        TC.Protocol.slotKraus, TC.Protocol.boxKraus, TC.krausOf, hbi]
                      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, VB]
                _ = _ := by
                    refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hnot => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists] at hnot
                    simp only [LC.slotOp_apply]
                    by_cases hc : ω'.1.2 = m₁ ∧ ω'.2.1 = r₁ ∧ Function.update ω'.2.2 i₂ none = e₁
                    · simp only [slots, LC.slotOp_apply, if_pos hc]
                      cases hl : ω'.2.2 i₂ with
                      | none => simp
                      | some l => cases l with
                        | inl a => simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hbi]
                        | inr b => exact absurd hl (hnot hc.1 hc.2.1 hc.2.2 b)
                    · simp only [slots, LC.slotOp_apply, if_neg hc, star_zero, zero_mul]
            simp_rw [Matrix.conjTranspose_apply]
            rw [hsum, conjTranspose_boxB2_mul_derivDVB_v S hH0 θ, Matrix.zero_apply]
          · refine Finset.sum_eq_zero fun ω' _ => ?_
            simp only [Matrix.conjTranspose_apply, slots, LC.slotOp_apply]
            by_cases c1 : ω'.1.2 = m₁ ∧ ω'.2.1 = r₁ ∧ Function.update ω'.2.2 i₂ none = e₁
            · by_cases c2 : ω'.1.2 = m₂ ∧ ω'.2.1 = r₂ ∧ Function.update ω'.2.2 i₂ none = e₂
              · exfalso; apply hbase
                exact ⟨c1.1.symm.trans c2.1, c1.2.1.symm.trans c2.2.1,
                  congrArg (fun e => Function.update e i₂ none) (c1.2.2.symm.trans c2.2.2),
                  by rw [← c1.2.2, Function.update_self], by rw [← c2.2.2, Function.update_self]⟩
              · rw [if_neg c2, mul_zero]
            · rw [if_neg c1, star_zero, zero_mul]
        · ext ω₁ ω₂; simp only [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun ω' _ => ?_
          have : LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i₂ ω' ω₂ = 0 := by
            simp only [LC.slotOp_apply]
            split_ifs
            · cases ω'.2.2 i₂ with
              | none => rfl
              | some l => cases l <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, TC.krausOf, hbi]
            · rfl
          rw [this, mul_zero]
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [show (star fun ω =>
            ((propagateFrom P slots (i₁.1 + 1) (i₂.1 - (i₁.1 + 1)) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₁) *ᵥ ξ₁) ω) =
          ∑ i ∈ Finset.univ.erase (0 : LC.PIdx k),
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i₁.1),
              star ((propagateFrom P slots (i₁.1 + 1) (i₂.1 - (i₁.1 + 1)) *
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i₁) *ᵥ
                LC.slotOp P (LC.Ref k) 0 (derivDVB_v S i θ) i₁ *ᵥ
                  (liftRunRE P (derivBV P des HP.a HP.a i t) *ᵥ
                    LC.historyWith P slots ψ i₁.1)) from by
        funext ω; dsimp only [ξ₁]; simp only [Pi.star_apply, Finset.sum_apply, Matrix.mulVec_sum, star_sum]]
      rw [sum_dotProduct]
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [Matrix.mulVec_mulVec (liftRunRE P (derivBV P des HP.a HP.a H _) *ᵥ LC.historyWith P slots ψ i₂.1),
          hzero_mat, Matrix.zero_mulVec, dotProduct_zero]
    have hpyth : ∑ ω, ‖(∑ i : Fin P.L, v i) ω‖ ^ 2 = ∑ i : Fin P.L, ∑ ω, ‖v i ω‖ ^ 2 := by
      simp_rw [sum_normSq_eq_re_dot]
      rw [show star (∑ i : Fin P.L, v i) = ∑ i : Fin P.L, star (v i) from by funext ω; simp [Finset.sum_apply],
        sum_dotProduct]
      simp_rw [dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single i₁]
      · intro i₂ _ hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · have : star (v i₂) ⬝ᵥ v i₁ = 0 := horth i₂ i₁ h
          have hc : star (v i₁) ⬝ᵥ v i₂ = star (star (v i₂) ⬝ᵥ v i₁) := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hc, this, star_zero, Complex.zero_re]
        · rw [horth i₁ i₂ h, Complex.zero_re]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hper_i : ∀ i : Fin P.L, P.pattern i = true →
        ∑ ω, ‖v i ω‖ ^ 2 ≤ (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / (4 : ℝ) ^ k := fun i hi => by
      let ξ (H : LC.PIdx k) := ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
        liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i.1
      have hnorm_v : ∑ ω, ‖v i ω‖ ^ 2 = ∑ ω, ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ ξ H) ω‖ ^ 2 := by
        let w := ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ ξ H
        have hw_blank : ∀ ω, w ω ≠ 0 → ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none := by
          intro ω hω j hj
          have hω' : ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ ξ H) ω ≠ 0 := by
            rw [← Finset.sum_apply]; exact hω
          obtain ⟨H, _, hH⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω'
          obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hH)
          have hji : j ≠ i := fun he => by have := congrArg Fin.val he; omega
          rw [slotOp_preserves_ne P 0 (derivDVB_v S H θ) i ω ω₁ (left_ne_zero_of_mul h1) j hji]
          have h1r : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => t.1 < i.1),
              (liftRunRE P (derivBV P des HP.a HP.a H t) *ᵥ LC.historyWith P slots ψ i.1) ω₁ ≠ 0 := by
            rw [← Finset.sum_apply]; exact right_ne_zero_of_mul h1
          obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1r
          have hti : t.1 < i.1 := (Finset.mem_filter.mp ht).2
          exact hblank_lift i _ (suppLERE_mono (by omega) (derivBV_eq_prefix P des HP.a HP.a H t))
            (by omega) ω₁ htne j (by omega)
        have hmw_blank : ∀ ω, (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ w) ω ≠ 0 →
            ∀ j : Fin P.L, i.1 + 1 ≤ j.1 → ω.2.2 j = none := fun ω hω j hj => by
          obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
          have hmid : ω.2.2 = ω₁.2.2 := by
            have hm' := left_ne_zero_of_mul h1
            simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm'
            have : ω.2 = ω₁.2 := by by_contra hc; rw [if_neg hc, mul_zero] at hm'; exact hm' rfl
            exact congrArg Prod.snd this
          rw [hmid]; exact hw_blank ω₁ (right_ne_zero_of_mul h1) j hj
        rw [hv_prop i, sum_normSq_eq_re_dot, sum_normSq_eq_re_dot]
        congr 1
        change star (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            (propagateFrom P slots (i.1 + 1) (P.L - (i.1 + 1)) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ w))) ⬝ᵥ _ = star w ⬝ᵥ w
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))ᴴ
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
          postOp_adj_mul, Matrix.one_mulVec]
        rw [dot_propagateFrom_eq P slots
            (LC.slotOp_adj_mul P VA VB (LC.boxA2_iso S hp (by norm_num) 0 0 θ) (LC.boxB2_iso S θ))
            (slotOp_preserves_ne P VA VB) (i.1 + 1) (P.L - (i.1 + 1)) _ _ hmw_blank hmw_blank,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i)ᴴ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i),
          midOp_adj_mul, Matrix.one_mulVec]
      have hH_orth : ∑ ω, ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ ξ H) ω‖ ^ 2 ≤
          ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ ω, ‖ξ H ω‖ ^ 2 := by
        simp_rw [sum_normSq_eq_re_dot]
        rw [show star (∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ ξ H) =
            ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              star (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i *ᵥ ξ H) from by funext ω; simp [Finset.sum_apply],
          sum_dotProduct]
        simp_rw [dotProduct_sum, Complex.re_sum]
        refine Finset.sum_le_sum fun H hH => ?_
        rw [Finset.sum_eq_single H]
        · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            slotOp_derivDVB_v_adj_mul P S H H θ hi, if_pos rfl]
          have hbp : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ ξ H = ξ H := by
            funext ω; simp only [LC.blankProj, Matrix.mulVec_diagonal]
            by_cases h0 : ξ H ω = 0
            · simp [h0]
            · have : ω.2.2 i = none := by
                obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [ξ, Finset.sum_apply] using h0)
                have hti : t.1 < i.1 := (Finset.mem_filter.mp ht).2
                exact hblank_lift i _ (suppLERE_mono (by omega) (derivBV_eq_prefix P des HP.a HP.a H t))
                  (by omega) ω htne i le_rfl
              rw [if_pos this, one_mul]
          rw [← Matrix.mulVec_mulVec, hbp]
          have hproj_le : ∀ ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              (((S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
                (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
                ξ H) ω = if ∃ h d, ω.1.1 = S.lvl .one h d then ξ H ω else 0 := fun ω => by
            simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
              TC.Sectors.pathProj_apply]
            rw [Finset.sum_eq_single ω]
            · rcases S.lvl_or_unusedLvl ω.1.1 with ⟨pa, ha, da, hpa⟩ | ⟨ja, hja⟩
              · rw [hpa]; by_cases hpa1 : pa = .one
                · subst hpa1; simp
                · simp [hpa1]
              · rw [hja]; simp
            · intro ω' _ hne
              by_cases hr : ω.1.2 = ω'.1.2 ∧ ω.2 = ω'.2
              · have h1 : ω.1.1 ≠ ω'.1.1 := fun h => hne (Prod.ext (Prod.ext h hr.1) hr.2).symm
                rcases S.lvl_or_unusedLvl ω.1.1 with ⟨pa, ha, da, hpa⟩ | ⟨ja, hja⟩ <;>
                rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨pb, hb, db, hpb⟩ | ⟨jb, hjb⟩
                · rw [hpa, hpb]; by_cases hpa1 : pa = .one
                  · subst hpa1; by_cases hpb1 : pb = .one
                    · subst hpb1
                      have hne_s : S.lvl .one ha da ≠ S.lvl .one hb db := by rw [← hpa, ← hpb]; exact h1
                      simp [S.path_lvl, hne_s]
                    · simp [S.path_lvl, Ne.symm hpb1]
                  · simp [S.path_lvl, hpa1]
                · rw [hpa, hjb]; simp
                · rw [hja, hpb]; simp
                · rw [hja, hjb]; simp [S.path_unusedLvl]
              · have h2 : (ω.1.2, ω.2) ≠ (ω'.1.2, ω'.2) := fun h => hr (Prod.mk.inj h)
                have h2' : ω.2 ≠ ω'.2 ∨ ω.1.2 ≠ ω'.1.2 := by
                  by_contra hc; push Not at hc; exact h2 (Prod.ext hc.2 hc.1)
                rcases h2' with h2' | h2' <;> simp [h2']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [hproj_le ω]; split_ifs
          · exact le_rfl
          · rw [mul_zero, Complex.zero_re]
            have h1 : (star (ξ H ω) * ξ H ω).re = ‖ξ H ω‖ ^ 2 := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h1]; exact sq_nonneg _
        · intro H' _ hne
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            slotOp_derivDVB_v_adj_mul P S H H' θ hi, if_neg hne.symm,
            Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
        · intro hm; exact absurd hH hm
      calc ∑ ω, ‖v i ω‖ ^ 2
          ≤ ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ ω, ‖ξ H ω‖ ^ 2 := hnorm_v ▸ hH_orth
        _ ≤ ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
              (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 :=
            Finset.sum_le_sum fun H _ => by
              rw [sum_derivBV_prefix_normSq_eq_coeffFirst P S des HP.a HP.a θ i H]
              exact coeffFirst_sq_le (prefixProto P i) (uvRefDataLens k)
                TC.Lens.Lawful.whole.fst.snd des HP hk (prefixProto_countLE P i hc) hlam S hp
                0 0 θ (LC.basisInput S false) (normSq_basisInput_eq_one S false) H
        _ ≤ (4 : ℝ) ^ k * ((256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by have := cs.lam_pos; positivity)
            have hcard : (Finset.univ.erase (0 : LC.PIdx k)).card ≤ Fintype.card (LC.PIdx k) :=
              Finset.card_le_univ _
            have hpc : Fintype.card (LC.PIdx k) = 4 ^ k := by
              simp only [LC.PIdx, LC.Bits, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
                Finset.prod_const, Finset.card_univ, ← mul_pow]
              norm_num
            exact_mod_cast (hcard.trans_eq hpc)
        _ = (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / (4 : ℝ) ^ k := by
            have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h4]
    rw [hv_eq, hpyth]
    calc ∑ i : Fin P.L, ∑ ω, ‖v i ω‖ ^ 2
        = ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => P.pattern i = true), ∑ ω, ‖v i ω‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hA : P.pattern i = false := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            cases h : P.pattern i
            · rfl
            · exact absurd h hi
          rw [hv_zero_A i hA]; simp
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin P.L => P.pattern i = true),
            (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / (4 : ℝ) ^ k :=
          Finset.sum_le_sum fun i hi => hper_i i (Finset.mem_filter.mp hi).2
      _ = (P.countB : ℝ) * ((256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / (4 : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ (HP.ℓ : ℝ) * ((256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc.countB_le)
            (by have := cs.lam_pos; positivity)
      _ = (256 * (10 : ℝ) ^ 16 / cs.lam) * (HP.β * HP.b ^ 2) := by
          rw [HP.hℓ]; have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h4, cs.lam_pos.ne']
  have hRHS : (256 * (10 : ℝ) ^ 16 / cs.lam) * (HP.β * HP.b ^ 2) ≤
      (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := by
    have hpos : 0 ≤ HP.β * HP.b ^ 2 / cs.lam :=
      div_nonneg (mul_nonneg HP.β_pos.le (sq_nonneg HP.b)) cs.lam_pos.le
    calc (256 * (10 : ℝ) ^ 16 / cs.lam) * (HP.β * HP.b ^ 2)
        = (256 * 10 ^ 16) * (HP.β * HP.b ^ 2 / cs.lam) := by ring
      _ ≤ 10 ^ 20 * (HP.β * HP.b ^ 2 / cs.lam) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := by ring
  have hint := (integrable_derivVG_terms P S des HP.a p).2.1
  calc ∫ θ, ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ ∫ _θ, (256 * (10 : ℝ) ^ 16 / cs.lam) * (HP.β * HP.b ^ 2) ∂(LC.haar2 k) :=
        integral_mono hint (integrable_const _) hpt
    _ = (256 * (10 : ℝ) ^ 16 / cs.lam) * (HP.β * HP.b ^ 2) := by simp
    _ ≤ (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) := hRHS

end LAppDerivUVAux

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- The first coefficient bound on every prefix controls derivatives after the slot. -/
theorem derivV_gt_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2) :=
  LAppDerivUVAux.derivV_gt_sq_le_aux P S des HP hk hc hlam hp

end

end Indefinite.LApp.Sampled
