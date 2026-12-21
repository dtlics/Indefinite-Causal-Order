import Indefinite.V2HaarSupplyDefs

/-!
# The U derivative acts through the sampled second-order coefficient
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

set_option maxHeartbeats 1200000 in
/-- On `derivDvU` (where every slot `j` carries only labels of side `P.pattern j`), `derivBUsum H`
agrees with `derivUMap ((4^k)⁻¹ • (LC.pauli H)ᵀ)` and with `LAppOutputNorms.coeffSecond`. -/
theorem derivBUsum_mulVec_eq_derivUMap_of_side {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k)
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hv_side : ∀ (j : Fin P.L) (ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
      v ω ≠ 0 →
      match ω.2.2 j with
      | none => True
      | some (Sum.inl _) => P.pattern j = false
      | some (Sum.inr _) => P.pattern j = true) :
    LC.lift P (derivBUsum P des a θ_val H) *ᵥ v =
      LC.lift P (derivUMap P des a θ_val (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ)) *ᵥ v := by
  let ℛ := uvRefEnvRegs P.L k
  have hdvU_side := hv_side
  have hordPair_diag : ∀ b : Bool,
      ordPairOp (k := k) b 1 = Matrix.diagonal (fun c =>
        match ordPart c with | some (b', _, _, _) => if b' = b then (1 : ℂ) else 0 | none => 0) := by
    intro b; ext c₁ c₂
    simp only [ordPairOp, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h12 : c₁ = c₂
    · subst h12; rw [if_pos rfl]
      cases ordPart c₁ with
      | none => rfl
      | some p => rcases p with ⟨b', f', u', v'⟩; simp
    · rw [if_neg h12]
      cases hd1 : ordPart c₁ with
      | none => rfl
      | some p1 =>
        cases hd2 : ordPart c₂ with
        | none => rfl
        | some p2 =>
          rcases p1 with ⟨b1, f1, u1, v1⟩; rcases p2 with ⟨b2, f2, u2, v2⟩
          dsimp only
          split_ifs with hcond
          · rcases hcond with ⟨hb1, hb2, hf⟩
            have huv : (u1, v1) ≠ (u2, v2) := fun heq => h12 <| by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have hinj : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∀ b f u v,
                  ordPart c = some (b, f, u, v) →
                  c = some (if b then Sum.inr (LC.Lab2.ord f u v) else Sum.inl (LC.Lab2.ord f u v)) := by
                intro c b f u v hc; cases c with
                | none => simp [ordPart] at hc
                | some x => cases x with
                  | inl a => cases a <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr a => cases a <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
              rw [hinj c₁ _ _ _ _ hd1, hinj c₂ _ _ _ _ hd2, hb1, hb2, hf]
            exact Matrix.one_apply_ne huv
          · rfl
  have henv_diag : ∀ (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d) =
        Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := by
    intro j d; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp only [if_true, one_mul]
      by_cases he : e₁ = e₂
      · subst he; simp
      · rw [if_neg (fun h => he (congrArg Prod.snd h))]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · have hjne : e₁ j ≠ e₂ j := fun hj => he <| funext fun t => by
            by_cases ht : t = j
            · subst ht; exact hj
            · have := congrFun hu t; simpa [ht] using this
          rw [if_pos hu, if_neg hjne]
        · rw [if_neg hu]
    · simp [hrr]
  have hpi_eq_env : ∀ (F : TC.Lens (LC.Lab2 k ⊕ LC.Lab2 k) (TC.Dat k))
      (j : Fin P.L) (A : CMatrix (TC.Dat k)),
      ((TC.Lens.pi j F.option).snd (α := LC.Ref k)).op A =
        envRegOpRE (R := LC.Ref k) j (F.option.op A) := fun F j A => by
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [TC.Lens.op_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp only [↓reduceIte, one_mul]
      by_cases hu : Function.update e₁ j none = Function.update e₂ j none
      · rw [if_pos hu]
        have hset : ∀ v, (Function.update e₁ j (F.option.set (e₁ j) v) = e₂) ↔
            F.option.set (e₁ j) v = e₂ j := fun v =>
          ⟨fun h => by simpa using congrFun h j, fun h => funext fun t => by
            by_cases ht : t = j
            · subst ht; simpa using h
            · simpa [ht] using congrFun hu t⟩
        simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.Lens.option] at *
        cases h1 : (e₁ j).bind F.get <;> cases h2 : (e₂ j).bind F.get <;>
          simp only [Option.elim_none]
        rename_i v₁ v₂
        simp only [Prod.mk.injEq, true_and, hset v₂]
        rfl
      · rw [if_neg hu]
        simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.Lens.option]
        cases h1 : (e₁ j).bind F.get <;> cases h2 : (e₂ j).bind F.get <;>
          simp only [Option.elim_none]
        rename_i v₁ v₂
        simp only [Prod.mk.injEq, true_and]
        rw [if_neg]
        · rfl
        · intro hset; apply hu; funext t; by_cases ht : t = j
          · subst ht; simp
          · simpa [ht] using congrFun hset t
    · simp only [hrr, ↓reduceIte, zero_mul]
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.Lens.option]
      cases h1 : (e₁ j).bind F.get <;> cases h2 : (e₂ j).bind F.get <;>
        simp only [Option.elim_none, Prod.mk.injEq, hrr, false_and, ↓reduceIte]
  have hslotIn_eq_env : ∀ (j : Fin P.L) (A : CMatrix (TC.Dat k)),
      ℛ.op1 (.slotIn j) A = envRegOpRE (R := LC.Ref k) j
        ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) := fun j A =>
    hpi_eq_env (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)) j A
  have hslotOut_eq_env : ∀ (j : Fin P.L) (A : CMatrix (TC.Dat k)),
      ℛ.op1 (.slotOut j) A = envRegOpRE (R := LC.Ref k) j
        ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) := fun j A =>
    hpi_eq_env (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)) j A
  have henv_mul : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      envRegOpRE (R := LC.Ref k) j A * envRegOpRE (R := LC.Ref k) j B = envRegOpRE (R := LC.Ref k) j (A * B) := by
    intro j A B; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp only [if_true, one_mul]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · rw [if_pos hu]
          have hf : ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (if Function.update e₁ j none = Function.update e j none then A (e₁ j) (e j) else 0) *
                (if Function.update e j none = Function.update e₂ j none then B (e j) (e₂ j) else 0) =
              ∑ e ∈ Finset.univ.filter (fun e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
                Function.update e₁ j none = Function.update e j none), A (e₁ j) (e j) * B (e j) (e₂ j) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h1 : Function.update e₁ j none = Function.update e j none
            · rw [if_pos h1, if_pos (h1.symm.trans hu), if_pos h1]
            · rw [if_neg h1, zero_mul, if_neg h1]
          rw [hf]; symm
          refine Finset.sum_bij (fun l _ => Function.update e₁ j l) ?_ ?_ ?_ ?_
          · intro l _; simp
          · intro l₁ _ l₂ _ h; simpa using congrFun h j
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            refine ⟨e j, Finset.mem_univ _, funext fun t => by
              by_cases ht : t = j
              · subst ht; simp
              · simpa [ht] using congrFun he t⟩
          · intro l _; simp
        · rw [if_neg hu]; refine Finset.sum_eq_zero fun e _ => ?_
          by_cases h1 : Function.update e₁ j none = Function.update e j none
          · rw [if_pos h1, if_neg (fun h2 => hu (h1.trans h2)), mul_zero]
          · rw [if_neg h1, zero_mul]
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Fintype.sum_prod_type, if_neg hrr, zero_mul]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : r₁ = x
      · subst h1; simp [hrr]
      · simp [h1]
  have henv_comm : ∀ {j₁ j₂ : Fin P.L}, j₁ ≠ j₂ →
      ∀ (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (envRegOpRE (R := LC.Ref k) j₁ A) (envRegOpRE (R := LC.Ref k) j₂ B) := fun {j₁ j₂} hne A B => by
    have hside : ∀ (a b : Fin P.L), a ≠ b → ∀ (X Y : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
        (r₁ r₂ : LC.Ref k) (e₁ e₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        (envRegOpRE (R := LC.Ref k) a X * envRegOpRE (R := LC.Ref k) b Y) (r₁, e₁) (r₂, e₂) =
          if r₁ = r₂ ∧ ∀ t, t ≠ a → t ≠ b → e₁ t = e₂ t then X (e₁ a) (e₂ a) * Y (e₁ b) (e₂ b) else 0 := by
      intro a b hab X Y r₁ r₂ e₁ e₂
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hrr : r₁ = r₂
      · subst hrr
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · simp only [true_and, ↓reduceIte, one_mul]
          by_cases ht : ∀ t, t ≠ a → t ≠ b → e₁ t = e₂ t
          · rw [if_pos ht, Finset.sum_eq_single (Function.update e₁ a (e₂ a))]
            · have h1 : Function.update e₁ a none = Function.update (Function.update e₁ a (e₂ a)) a none := by
                funext t; by_cases h : t = a <;> simp [h]
              have h2 : Function.update (Function.update e₁ a (e₂ a)) b none = Function.update e₂ b none := by
                funext t; by_cases ha : t = a
                · subst ha; simp [hab]
                · by_cases hb : t = b
                  · subst hb; simp
                  · simp [ha, hb, ht t ha hb]
              simp only [h1, h2, ↓reduceIte, Function.update_of_ne hab.symm, Function.update_self]
            · intro e _ hne_e
              by_cases h1 : Function.update e₁ a none = Function.update e a none
              · by_cases h2 : Function.update e b none = Function.update e₂ b none
                · exfalso; apply hne_e; funext t
                  by_cases ha : t = a
                  · subst ha; have := congrFun h2 t; simpa [hab] using this
                  · have := congrFun h1 t; simpa [ha] using this.symm
                · rw [if_neg h2, mul_zero]
              · rw [if_neg h1, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg ht]; push Not at ht; obtain ⟨t, ha, hb, hnt⟩ := ht
            refine Finset.sum_eq_zero fun e _ => ?_
            by_cases h1 : Function.update e₁ a none = Function.update e a none
            · have h1t : e₁ t = e t := by simpa [ha] using congrFun h1 t
              have h2_neg : Function.update e b none ≠ Function.update e₂ b none := fun h2 =>
                hnt (h1t.trans (by simpa [hb] using congrFun h2 t))
              rw [if_neg h2_neg, mul_zero]
            · rw [if_neg h1, zero_mul]
        · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg (fun h => hrr h.1), Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => ?_
        by_cases h1 : r₁ = x
        · subst h1; simp [hrr]
        · simp [h1]
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    rw [hside j₁ j₂ hne, hside j₂ j₁ hne.symm]
    by_cases h : r₁ = r₂ ∧ ∀ t, t ≠ j₁ → t ≠ j₂ → e₁ t = e₂ t
    · rw [if_pos h, if_pos ⟨h.1, fun t h2 h1 => h.2 t h1 h2⟩, mul_comm]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, fun t h1 h2 => h'.2 t h2 h1⟩)]
  have hcomm_diag_op1 : ∀ (g : Bool → Fin 2 → ℂ) (j : Fin P.L) (a : TC.Addr P.L) (M : CMatrix (TC.Dat k)),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c =>
        match ordPart c with | some (b, f, _, _) => g b f | none => 0)) (ℛ.op1 a M) := by
    intro g j a M
    let d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun c =>
      match ordPart c with | some (b, f, _, _) => g b f | none => 0
    cases a with
    | ref =>
      rw [henv_diag]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Regs.op1_apply]
      change d (e₁ j) * (((TC.refEnvLens (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) .ref).link (r₁, e₁) (r₂, e₂)).elim 0 _) =
        (((TC.refEnvLens (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) .ref).link (r₁, e₁) (r₂, e₂)).elim 0 _) * d (e₂ j)
      simp only [TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
      cases (uvRefDataLens k).get r₁ <;> cases (uvRefDataLens k).get r₂ <;> simp only [Option.elim_none, mul_zero, zero_mul]
      split_ifs with h
      · rw [(Prod.mk.inj h).2, mul_comm]
      · simp
    | out =>
      have hout : ∀ x y, (ℛ.lens .out).link x y = none := fun _ _ => rfl
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, TC.Regs.op1_apply, hout, Option.elim_none, mul_zero, zero_mul,
        Finset.sum_const_zero]
    | slotIn j' =>
      rw [hslotIn_eq_env j' M]
      by_cases hjj : j = j'
      · subst hjj; show _ * _ = _ * _; rw [henv_mul, henv_mul]; congr 1
        have hkeep : ∀ (l₁ l₂ : LC.Lab2 k), (LC.Lab2.uField.link l₁ l₂).isSome →
            (match l₁ with | .ord f _ _ => some f | _ => none) =
            (match l₂ with | .ord f _ _ => some f | _ => none) := by
          intro l₁ l₂ hl
          cases l₁ <;> cases l₂ <;> simp [TC.Lens.link, LC.Lab2.uField] at hl ⊢
          all_goals exact hl.1
        have hsum_link : ∀ (l₁ l₂ : LC.Lab2 k ⊕ LC.Lab2 k),
            ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some l₁) (some l₂)).isSome →
            d (some l₁) = d (some l₂) := fun l₁ l₂ hl => by
          cases l₁ with
          | inl a₁ => cases l₂ with
            | inl a₂ =>
              have hf := hkeep a₁ a₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum] using hl)
              clear hl
              cases a₁ <;> cases a₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g false) hf
            | inr b₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inl] at hl
              cases h1 : LC.Lab2.uField.get a₁ <;> cases h2 : LC.Lab2.uField.get b₂ <;> rw [h1, h2] at hl <;> cases hl
          | inr b₁ => cases l₂ with
            | inl a₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inr] at hl
              cases h1 : LC.Lab2.uField.get b₁ <;> cases h2 : LC.Lab2.uField.get a₂ <;> rw [h1, h2] at hl <;> cases hl
            | inr b₂ =>
              have hf := hkeep b₁ b₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum] using hl)
              clear hl
              cases b₁ <;> cases b₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g true) hf
        ext c₁ c₂
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        cases c₁ with
        | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
        | some s₁ => cases c₂ with
          | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
          | some s₂ =>
            rw [TC.Lens.op_apply]
            cases hl : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some s₁) (some s₂) with
            | none => simp
            | some p =>
              have hds : d (some s₁) = d (some s₂) := hsum_link s₁ s₂ (by simp [hl])
              change d (some s₁) * M p.1 p.2 = M p.1 p.2 * d (some s₂)
              rw [hds, mul_comm]
      · exact henv_comm hjj _ _
    | slotOut j' =>
      rw [hslotOut_eq_env j' M]
      by_cases hjj : j = j'
      · subst hjj; show _ * _ = _ * _; rw [henv_mul, henv_mul]; congr 1
        have hkeep : ∀ (l₁ l₂ : LC.Lab2 k), (LC.Lab2.vField.link l₁ l₂).isSome →
            (match l₁ with | .ord f _ _ => some f | _ => none) =
            (match l₂ with | .ord f _ _ => some f | _ => none) := by
          intro l₁ l₂ hl
          cases l₁ <;> cases l₂ <;> simp [TC.Lens.link, LC.Lab2.vField] at hl ⊢
          all_goals exact hl.1
        have hsum_link : ∀ (l₁ l₂ : LC.Lab2 k ⊕ LC.Lab2 k),
            ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some l₁) (some l₂)).isSome →
            d (some l₁) = d (some l₂) := fun l₁ l₂ hl => by
          cases l₁ with
          | inl a₁ => cases l₂ with
            | inl a₂ =>
              have hf := hkeep a₁ a₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum] using hl)
              clear hl
              cases a₁ <;> cases a₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g false) hf
            | inr b₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inl] at hl
              cases h1 : LC.Lab2.vField.get a₁ <;> cases h2 : LC.Lab2.vField.get b₂ <;> rw [h1, h2] at hl <;> cases hl
          | inr b₁ => cases l₂ with
            | inl a₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inr] at hl
              cases h1 : LC.Lab2.vField.get b₁ <;> cases h2 : LC.Lab2.vField.get a₂ <;> rw [h1, h2] at hl <;> cases hl
            | inr b₂ =>
              have hf := hkeep b₁ b₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum] using hl)
              clear hl
              cases b₁ <;> cases b₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g true) hf
        ext c₁ c₂
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        cases c₁ with
        | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
        | some s₁ => cases c₂ with
          | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
          | some s₂ =>
            rw [TC.Lens.op_apply]
            cases hl : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some s₁) (some s₂) with
            | none => simp
            | some p =>
              have hds : d (some s₁) = d (some s₂) := hsum_link s₁ s₂ (by simp [hl])
              change d (some s₁) * M p.1 p.2 = M p.1 p.2 * d (some s₂)
              rw [hds, mul_comm]
      · exact henv_comm hjj _ _
  have hcomm_diag_devOut : ∀ (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ) (j : Fin P.L)
      (r : SampleSeq P.L des), r j = none →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) (devOutRef (LC.Ref k) P.L des r) := by
    intro d j r hrj
    rw [henv_diag]
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, devOutRef, Matrix.kroneckerMap_apply,
      Matrix.of_apply]
    by_cases hj : e₁ j = e₂ j
    · rw [hj, mul_comm]
    · have h0 : ∏ t : Fin P.L, regKraus des (r t) (e₁ t) (e₂ t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hrj, regKraus, Matrix.diagonal_apply_ne _ hj])
      simp [h0]
  have hordProj_eq_diag : ordProj k = Matrix.diagonal (fun c =>
      match ordPart c with | some (_, _, _, _) => (1 : ℂ) | none => 0) := by
    unfold ordProj; congr 1; funext c; cases ordPart c <;> simp
  have hordSign_eq_diag : ordSignOp k = Matrix.diagonal (fun c =>
      match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
    ext c₁ c₂
    simp only [ordSignOp, Matrix.diagonal_apply]
    by_cases h : c₁ = c₂
    · subst h; simp only [↓reduceIte]; cases ordPart c₁ with | none => rfl | some x => rfl
    · simp [h]
  have hcomm_diag_diag : ∀ (j₁ j₂ : Fin P.L) (d₁ d₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      Commute (envRegOpRE (R := LC.Ref k) j₁ (Matrix.diagonal d₁))
        (envRegOpRE (R := LC.Ref k) j₂ (Matrix.diagonal d₂)) := fun j₁ j₂ d₁ d₂ => by
    rw [henv_diag, henv_diag]; show _ * _ = _ * _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; ring
  have hcomm_diag_transJ : ∀ (g : Bool → Fin 2 → ℂ) (j t : Fin P.L) (r : SampleSeq P.L des),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c : Option (LC.Lab2 k ⊕ LC.Lab2 k) =>
        match ordPart c with | some (b, f, _, _) => g b f | none => 0))
        (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r) := by
    intro g j t r
    let E := envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c : Option (LC.Lab2 k ⊕ LC.Lab2 k) =>
      match ordPart c with | some (b, f, _, _) => g b f | none => 0)
    change Commute E (Ji ℛ des P.pattern θ_val t r .ref)
    rw [Ji_eq_pauli_sum ℛ des P.pattern θ_val t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun H _ => ?_) _
    exact (hcomm_diag_op1 g j .ref _).mul_right (hcomm_diag_op1 g j (.slotIn t) _)
  have hcomm_diag_Est : ∀ (g : Bool → Fin 2 → ℂ) (j s t : Fin P.L) (r : SampleSeq P.L des),
      s ≠ t →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c =>
        match ordPart c with | some (b, f, _, _) => g b f | none => 0))
        (EstSample ℛ des P.pattern a s t r) := by
    intro g j s t r hst
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun M _ => ?_) _
    exact (hcomm_diag_op1 g j (.slotOut s) _).mul_right (hcomm_diag_op1 g j (.slotOut t) _)
  have hlift_mul : ∀ (X Y : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (X * Y) = liftRE P X * liftRE P Y := fun X Y => by
    simp [liftRE, ← Matrix.mul_kronecker_mul]
  have hord_eq : ∀ (j : Fin P.L) (r : SampleSeq P.L des), r j = none →
      liftRE P (envRegOpRE j (ordProj k) * devOutRef (LC.Ref k) P.L des r) *ᵥ v =
      liftRE P (envRegOpRE j (ordPairOp (P.pattern j) 1) * devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
    intro j r hrj
    rw [hordProj_eq_diag, hordPair_diag (P.pattern j),
      (hcomm_diag_devOut _ j r hrj).eq, (hcomm_diag_devOut _ j r hrj).eq,
      hlift_mul, hlift_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1; ext ω
    simp only [henv_diag, liftRE_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hne : v ω' = 0
    · simp [hne]
    · by_cases heq : ω.2 = ω'.2
      · have hs := hdvU_side j ω' hne
        have hd_eq : (match ordPart (ω'.2.2 j) with | some (_, _, _, _) => (1 : ℂ) | none => 0) =
            (match ordPart (ω'.2.2 j) with | some (b', _, _, _) => if b' = P.pattern j then 1 else 0 | none => 0) := by
          cases hc : ω'.2.2 j with
          | none => rfl
          | some l =>
            rw [hc] at hs
            cases l with
            | inl a => cases a <;> simp [ordPart, hs]
            | inr b => cases b <;> simp [ordPart, hs]
        simp only [heq, ite_mul, zero_mul, hd_eq]
      · simp [heq]
  have hcomm_op1_envRegOpRE_ne : ∀ (a : TC.Addr P.L) (s : Fin P.L)
      (A : CMatrix (TC.Dat k)) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      a ≠ .slotIn s → a ≠ .slotOut s →
      Commute (ℛ.op1 a A) (envRegOpRE (R := LC.Ref k) s M) := fun a s A M h1 h2 => by
    cases a with
    | ref =>
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, TC.Regs.op1_apply, envRegOpRE, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply]
      have hlink : ∀ x y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (ℛ.lens .ref).link x y = if x.2 = y.2 then (uvRefDataLens k).link x.1 y.1 else none := fun x y => by
        change (TC.refEnvLens (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) .ref).link x y = _
        simp only [TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
        cases (uvRefDataLens k).get x.1 <;> cases (uvRefDataLens k).get y.1 <;>
          by_cases he : x.2 = y.2 <;> simp [he, Prod.ext_iff]
      rw [Finset.sum_eq_single (r₂, e₁)]
      · rw [Finset.sum_eq_single (r₁, e₂)]
        · simp [hlink, mul_comm]
        · intro x _ hx; simp only [hlink]
          by_cases hre : r₁ = x.1
          · have hne : x.2 ≠ e₂ := fun he => hx (Prod.ext hre.symm he)
            simp [hne]
          · simp [hre]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; simp only [hlink]
        by_cases hre : x.1 = r₂
        · have hne : e₁ ≠ x.2 := fun he => hx (Prod.ext hre he.symm)
          simp [hne]
        · simp [hre]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | out =>
      have hout : ∀ x y, (ℛ.lens .out).link x y = none := fun _ _ => rfl
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, TC.Regs.op1_apply, hout, Option.elim_none, mul_zero, zero_mul,
        Finset.sum_const_zero]
    | slotIn j =>
      rw [hslotIn_eq_env j A]; exact henv_comm (fun he => h1 (by rw [he])) _ _
    | slotOut j =>
      rw [hslotOut_eq_env j A]; exact henv_comm (fun he => h2 (by rw [he])) _ _
  have hcomm_transJ_A : ∀ (t s : Fin P.L) (r : SampleSeq P.L des),
      P.pattern t = true → P.pattern s = false →
      ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r)
          (envRegOpRE s M) := fun t s r ht hs M => by
    have hst : s ≠ t := fun heq => by rw [heq, ht] at hs; cases hs
    change Commute (Ji ℛ des P.pattern θ_val t r .ref) _
    rw [Ji_eq_pauli_sum ℛ des P.pattern θ_val t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun H _ => ?_) _
    exact (hcomm_op1_envRegOpRE_ne .ref s _ M (by simp) (by simp)).mul_left
      (hcomm_op1_envRegOpRE_ne (.slotIn t) s _ M (fun he => by cases he; exact hst rfl) (by simp))
  have hcomm_transJ_op1A : ∀ (t s : Fin P.L) (r : SampleSeq P.L des),
      P.pattern t = true → P.pattern s = false →
      ∀ (M : CMatrix (TC.Dat k)),
        Commute (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r)
          (ℛ.op1 (.slotIn s) M) := fun t s r ht hs M => by
    have hst : s ≠ t := fun heq => by rw [heq, ht] at hs; cases hs
    have hne_in : TC.Addr.slotIn s ≠ .slotIn t := fun he => by cases he; exact hst rfl
    have hne_ref : TC.Addr.slotIn s ≠ .ref := by simp
    change Commute (Ji ℛ des P.pattern θ_val t r .ref) _
    rw [Ji_eq_pauli_sum ℛ des P.pattern θ_val t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun H _ => ?_) _
    exact (ℛ.op1_commute hne_ref.symm _ M).mul_left (ℛ.op1_commute hne_in.symm _ M)
  have hUi_smul : ∀ (s : Fin P.L) (r : SampleSeq P.L des) (z : ℂ) (M : CMatrix (TC.Dat k)),
      Ui des P.pattern a s r (z • M) = z • Ui des P.pattern a s r M := fun s r z M => by
    simp only [Ui, calibU, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_comm]
  have hlift_sum : ∀ {ι : Type} (S' : Finset ι)
      (F : ι → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (∑ i ∈ S', F i) = ∑ i ∈ S', liftRE P (F i) := fun S' F => by
    ext p q
    simp [liftRE, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hlift_smul : ∀ (z : ℂ) (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (z • X) = z • liftRE P X := fun z X => by
    ext p q
    simp [liftRE, Matrix.kroneckerMap_apply, mul_left_comm]
  have hstep : ∀ (t s : Fin P.L) (r : SampleSeq P.L des),
      P.pattern t = true → P.pattern s = false → (s : ℕ) < t → r t = none → r s = none →
      liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
          ((4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
          devOutRef (LC.Ref k) P.L des r) *ᵥ v =
      liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
          ((2 : ℂ) • (envRegOpRE t (ordSignOp k) * envRegOpRE t (ordPairOp true 1) *
            transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
            ((2 : ℂ) • (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ)) *
              EstSample ℛ des P.pattern a s t r)))) *
          devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
    intro t s r ht hs hst hrt hrs
    have hst_ne : s ≠ t := fun h => by subst h; omega
    have hP_to_pair : ∀ (Z : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (envRegOpRE s (ordProj k)) Z → Commute (envRegOpRE t (ordProj k)) Z →
        Commute (envRegOpRE s (ordPairOp false 1)) Z → Commute (envRegOpRE t (ordPairOp true 1)) Z →
        liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v =
        liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
      intro Z hs1 ht1 hs2 ht2
      have h1 : envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z * devOutRef (LC.Ref k) P.L des r =
          envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordProj k) * devOutRef (LC.Ref k) P.L des r) := by
        calc envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z * devOutRef (LC.Ref k) P.L des r
            = envRegOpRE s (ordProj k) * (envRegOpRE t (ordProj k) * Z) * devOutRef (LC.Ref k) P.L des r := by
                simp only [Matrix.mul_assoc]
          _ = envRegOpRE s (ordProj k) * (Z * envRegOpRE t (ordProj k)) * devOutRef (LC.Ref k) P.L des r := by
                rw [ht1.eq]
          _ = envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordProj k) * devOutRef (LC.Ref k) P.L des r) := by
                simp only [Matrix.mul_assoc]
      have hmid : liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v =
          liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
        let D := devOutRef (LC.Ref k) P.L des r
        have hstep1 : Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) * D =
            (Dᴴ * (envRegOpRE s (ordProj k) * Z)) * (envRegOpRE t (ordProj k) * D) := by
          rw [Matrix.mul_assoc Dᴴ _ D, h1, ← Matrix.mul_assoc Dᴴ _ _]
        have hstep2 : (Dᴴ * (envRegOpRE s (ordProj k) * Z)) * (envRegOpRE t (ordPairOp true 1) * D) =
            Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
          have hmid2 : envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordPairOp true 1) * D) =
              envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z * D := by
            calc envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordPairOp true 1) * D)
                = envRegOpRE s (ordProj k) * (Z * envRegOpRE t (ordPairOp true 1)) * D := by
                    simp only [Matrix.mul_assoc]
              _ = envRegOpRE s (ordProj k) * (envRegOpRE t (ordPairOp true 1) * Z) * D := by
                    rw [ht2.eq]
              _ = envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z * D := by
                    simp only [Matrix.mul_assoc]
          calc (Dᴴ * (envRegOpRE s (ordProj k) * Z)) * (envRegOpRE t (ordPairOp true 1) * D)
              = Dᴴ * (envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordPairOp true 1) * D)) := by
                  rw [Matrix.mul_assoc Dᴴ]
            _ = Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z * D) := by
                  rw [hmid2]
            _ = Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
                  rw [← Matrix.mul_assoc Dᴴ]
        calc liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) * D) *ᵥ v
            = liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * Z)) *ᵥ
                (liftRE P (envRegOpRE t (ordProj k) * D) *ᵥ v) := by
                  rw [hstep1, hlift_mul, ← Matrix.mulVec_mulVec]
          _ = liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * Z)) *ᵥ
                (liftRE P (envRegOpRE t (ordPairOp true 1) * D) *ᵥ v) := by
                  rw [hord_eq t r hrt, ht]
          _ = liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D) *ᵥ v := by
                  rw [Matrix.mulVec_mulVec, ← hlift_mul, hstep2]
      rw [hmid]
      have hcomm_st : envRegOpRE (R := LC.Ref k) s (ordProj k) * envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) =
          envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) * envRegOpRE (R := LC.Ref k) s (ordProj k) := by
        rw [hordProj_eq_diag, hordPair_diag]; exact (hcomm_diag_diag s t _ _).eq
      have hcomm_st2 : envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1) * envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) =
          envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) * envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1) := by
        rw [hordPair_diag, hordPair_diag]; exact (hcomm_diag_diag s t _ _).eq
      let D := devOutRef (LC.Ref k) P.L des r
      have hs1_eq : Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D =
          (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordProj k) * D) := by
        have hmid_s : envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordProj k) * Z * D =
            envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordProj k) * D) := by
          calc envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordProj k) * Z * D
              = envRegOpRE t (ordPairOp true 1) * (envRegOpRE s (ordProj k) * Z) * D := by
                  simp only [Matrix.mul_assoc]
            _ = envRegOpRE t (ordPairOp true 1) * (Z * envRegOpRE s (ordProj k)) * D := by
                  rw [hs1.eq]
            _ = envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordProj k) * D) := by
                  simp only [Matrix.mul_assoc]
        calc Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D
            = Dᴴ * (envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordProj k) * Z * D) := by
                rw [hcomm_st, Matrix.mul_assoc Dᴴ _ D]
          _ = Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordProj k) * D)) := by
                rw [hmid_s]
          _ = (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordProj k) * D) := by
                rw [← Matrix.mul_assoc Dᴴ]
      have hs2_eq : (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordPairOp false 1) * D) =
          Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
        have hmid_s2 : envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordPairOp false 1) * D) =
            envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z * D := by
          calc envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordPairOp false 1) * D)
              = envRegOpRE t (ordPairOp true 1) * (Z * envRegOpRE s (ordPairOp false 1)) * D := by
                  simp only [Matrix.mul_assoc]
            _ = envRegOpRE t (ordPairOp true 1) * (envRegOpRE s (ordPairOp false 1) * Z) * D := by
                  rw [hs2.eq]
            _ = (envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordPairOp false 1)) * Z * D := by
                  simp only [Matrix.mul_assoc]
            _ = envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z * D := by
                  rw [← hcomm_st2]
        calc (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordPairOp false 1) * D)
            = Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordPairOp false 1) * D)) := by
                rw [Matrix.mul_assoc Dᴴ]
          _ = Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z * D) := by
                rw [hmid_s2]
          _ = Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
                rw [← Matrix.mul_assoc Dᴴ]
      calc liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D) *ᵥ v
          = liftRE P (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) *ᵥ
              (liftRE P (envRegOpRE s (ordProj k) * D) *ᵥ v) := by
                rw [hs1_eq, hlift_mul, ← Matrix.mulVec_mulVec]
        _ = liftRE P (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) *ᵥ
              (liftRE P (envRegOpRE s (ordPairOp false 1) * D) *ᵥ v) := by
                rw [hord_eq s r hrs, hs]
        _ = liftRE P (Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) * D) *ᵥ v := by
                rw [Matrix.mulVec_mulVec, ← hlift_mul, hs2_eq]
    let Z := envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
      ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
      transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
      EstSample ℛ des P.pattern a s t r
    have hZ_comm : ∀ (g : Bool → Fin 2 → ℂ) (j : Fin P.L),
        Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c =>
          match ordPart c with | some (b, f, _, _) => g b f | none => 0)) Z := fun g j => by
      dsimp only [Z]
      refine Commute.mul_right ?_ (hcomm_diag_Est g j s t r hst_ne)
      refine Commute.mul_right ?_ (hcomm_diag_transJ g j t r)
      refine Commute.mul_right ?_ (hcomm_diag_op1 g j (.slotIn s) _)
      refine Commute.mul_right ?_ (by rw [hordSign_eq_diag]; exact hcomm_diag_diag j t _ _)
      rw [hordSign_eq_diag]; exact hcomm_diag_diag j s _ _
    have hZ_p := hP_to_pair Z
      (by rw [hordProj_eq_diag]; exact hZ_comm (fun _ _ => 1) s)
      (by rw [hordProj_eq_diag]; exact hZ_comm (fun _ _ => 1) t)
      (by rw [hordPair_diag]; exact hZ_comm (fun b' _ => if b' = false then 1 else 0) s)
      (by rw [hordPair_diag]; exact hZ_comm (fun b' _ => if b' = true then 1 else 0) t)
    rw [Matrix.mul_smul, Matrix.smul_mul, hlift_smul, Matrix.smul_mulVec,
      Matrix.mul_smul, Matrix.smul_mul, hlift_smul, Matrix.smul_mulVec,
      show envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * envRegOpRE s (ordSignOp k) *
          envRegOpRE t (ordSignOp k) * ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
          transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
          EstSample ℛ des P.pattern a s t r =
        envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z by simp only [Z, Matrix.mul_assoc],
      hZ_p]
    rw [← Matrix.smul_mulVec, ← hlift_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.smul_mulVec, ← hlift_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    simp only [hUi_smul, ℛ.op1_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h4 : (4 ^ k : ℂ)⁻¹ * (4 : ℂ) = 2 * (2 * (4 ^ k : ℂ)⁻¹) := by ring
    rw [h4]
    refine congrArg (fun M => (2 * (2 * (4 ^ k : ℂ)⁻¹)) •
      ((devOutRef (LC.Ref k) P.L des r)ᴴ * M * devOutRef (LC.Ref k) P.L des r)) ?_
    let Ds := envRegOpRE (R := LC.Ref k) s (ordSignOp k)
    let Dt := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
    let Ps := envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1)
    let Pt := envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)
    let Us := ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)
    let Jt := transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r
    let Es := EstSample ℛ des P.pattern a s t r
    have hDt_Ds : Dt * Ds = Ds * Dt := by dsimp only [Dt, Ds]; rw [hordSign_eq_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hDt_Ps : Dt * Ps = Ps * Dt := by dsimp only [Dt, Ps]; rw [hordSign_eq_diag, hordPair_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hDt_Us : Dt * Us = Us * Dt := by
      dsimp only [Dt, Us]; rw [hordSign_eq_diag]
      exact (hcomm_op1_envRegOpRE_ne (.slotIn s) t _ (ordSignOp k)
        (fun h => hst_ne (by injection h)) (by simp)).eq.symm
    have hPt_Ds : Pt * Ds = Ds * Pt := by dsimp only [Pt, Ds]; rw [hordPair_diag, hordSign_eq_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hPt_Ps : Pt * Ps = Ps * Pt := by dsimp only [Pt, Ps]; rw [hordPair_diag, hordPair_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hPt_Us : Pt * Us = Us * Pt := by
      dsimp only [Pt, Us]; rw [hordPair_diag]
      exact (hcomm_diag_op1 (fun b' _ => if b' = true then 1 else 0) t (.slotIn s) _).eq
    have hJt_Ds : Jt * Ds = Ds * Jt := (hcomm_transJ_A t s r ht hs (ordSignOp k)).eq
    have hJt_Ps : Jt * Ps = Ps * Jt := (hcomm_transJ_A t s r ht hs (ordPairOp false 1)).eq
    have hJt_Us : Jt * Us = Us * Jt := (hcomm_transJ_op1A t s r ht hs _).eq
    have hDs_Ps : Ds * Ps = Ps * Ds := by dsimp only [Ds, Ps]; rw [hordSign_eq_diag, hordPair_diag]; exact (hcomm_diag_diag s s _ _).eq
    have hJt_Dt : Jt * Dt = Dt * Jt := by dsimp only [Jt, Dt]; rw [hordSign_eq_diag]; exact (hcomm_diag_transJ _ t t r).eq.symm
    have hPt_Dt : Pt * Dt = Dt * Pt := by dsimp only [Pt, Dt]; rw [hordPair_diag, hordSign_eq_diag]; exact (hcomm_diag_diag t t _ _).eq
    have hrearr7 : ∀ {R : Type} [Monoid R] (Ps Pt Ds Dt Us Jt Es : R),
        Dt * Ds = Ds * Dt → Dt * Ps = Ps * Dt → Pt * Ps = Ps * Pt →
        Pt * Dt = Dt * Pt → Ds * Ps = Ps * Ds →
        Jt * Ds = Ds * Jt → Jt * Ps = Ps * Jt → Jt * Us = Us * Jt →
        Ps * Pt * (Ds * Dt * Us * Jt * Es) = Dt * Pt * Jt * (Ds * Ps * Us * Es) := by
      intro R _ Ps Pt Ds Dt Us Jt Es h1 h2 h3 h4 h5 h6 h7 h8
      have hJt : Ds * Ps * Us * Jt = Jt * (Ds * Ps * Us) := by
        calc Ds * Ps * Us * Jt = Ds * Ps * (Us * Jt) := by simp only [mul_assoc]
          _ = Ds * Ps * (Jt * Us) := by rw [← h8]
          _ = Ds * (Ps * Jt) * Us := by simp only [mul_assoc]
          _ = Ds * (Jt * Ps) * Us := by rw [← h7]
          _ = (Ds * Jt) * Ps * Us := by simp only [mul_assoc]
          _ = (Jt * Ds) * Ps * Us := by rw [← h6]
          _ = Jt * (Ds * Ps * Us) := by simp only [mul_assoc]
      calc Ps * Pt * (Ds * Dt * Us * Jt * Es)
          = Pt * (Ps * Dt) * Ds * Us * Jt * Es := by
              rw [h3.symm, h1.symm]; simp only [mul_assoc]
        _ = (Pt * Dt) * (Ps * Ds) * Us * Jt * Es := by
              rw [h2.symm]; simp only [mul_assoc]
        _ = Dt * Pt * (Ds * Ps * Us * Jt) * Es := by
              rw [h4, h5.symm]; simp only [mul_assoc]
        _ = Dt * Pt * Jt * (Ds * Ps * Us * Es) := by
              rw [hJt]; simp only [mul_assoc]
    exact hrearr7 Ps Pt Ds Dt Us Jt Es hDt_Ds hDt_Ps hPt_Ps hPt_Dt hDs_Ps hJt_Ds hJt_Ps hJt_Us
  unfold derivBUsum derivBU derivUMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LtRef]
  change LC.lift P (∑ t : Fin P.L, if P.pattern t = true then
      ∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r else 0) *ᵥ v =
    LC.lift P (∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • (envRegOpRE t (ordSignOp k) * envRegOpRE t (ordPairOp true 1) *
            transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
            (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
              (2 : ℂ) • (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp (P.pattern s) 1) *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r ((4 ^ k : ℂ)⁻¹ • (LC.pauli H)ᵀ)) *
                EstSample ℛ des P.pattern a s t r)))) *
        devOutRef (LC.Ref k) P.L des r) *ᵥ v
  show liftRE P _ *ᵥ _ = liftRE P _ *ᵥ _
  have hlhs_swap :
      (∑ t : Fin P.L, if P.pattern t = true then
        ∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ *
          (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
            (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
              (envRegOpRE s (if r s = none then ordProj k else 0) *
                envRegOpRE t (if r t = none then ordProj k else 0) *
                envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
                EstSample ℛ des P.pattern a s t r))) *
          devOutRef (LC.Ref k) P.L des r else 0) =
      ∑ r : SampleSeq P.L des, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        (devOutRef (LC.Ref k) P.L des r)ᴴ *
          (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
            (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
              (envRegOpRE s (if r s = none then ordProj k else 0) *
                envRegOpRE t (if r t = none then ordProj k else 0) *
                envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
                EstSample ℛ des P.pattern a s t r))) *
          devOutRef (LC.Ref k) P.L des r := by
    trans ∑ t : Fin P.L, ∑ r : SampleSeq P.L des, if P.pattern t = true then
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r else 0
    · refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
  rw [hlhs_swap]
  rw [hlift_sum, hlift_sum, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hlift_sum, Matrix.sum_mulVec, Finset.sum_filter,
    Finset.sum_filter, Matrix.mul_sum, Matrix.sum_mul, hlift_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : P.pattern t = true
  · rw [if_pos ht]
    by_cases hrt : r t = none
    · rw [if_pos hrt]
      rw [show Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none) =
          (Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t)).filter (fun s => r s = none)
          by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, and_assoc]]
      conv_rhs => rw [Finset.sum_filter]
      rw [if_pos ⟨ht, hrt⟩]
      conv_rhs => rw [Matrix.mul_sum, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
      rw [Matrix.mul_sum, Matrix.sum_mul, hlift_sum, hlift_sum, Matrix.sum_mulVec, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := (Finset.mem_filter.mp hs).2
      by_cases hrs : r s = none
      · rw [if_pos hrs, if_pos hrs, hs'.1]
        exact hstep t s r ht hs'.1 hs'.2 hrt hrs
      · rw [if_neg hrs, if_neg hrs,
          show envRegOpRE (R := LC.Ref k) s (0 : CMatrix _) = 0 by
            ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩; simp [envRegOpRE]]
        simp only [Matrix.zero_mul, smul_zero, Matrix.mul_zero, liftRE]
    · rw [if_neg hrt]
      have h0 : ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r)) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          rw [show envRegOpRE (R := LC.Ref k) t (0 : CMatrix _) = 0 by
            ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩; simp [envRegOpRE]]
          simp
      rw [h0]
      simp [hrt]
  · rw [if_neg ht, if_neg (fun h => ht h.1)]; simp [liftRE]

set_option maxHeartbeats 1200000 in
/-- On `derivDvU` (where every slot `j` carries only labels of side `P.pattern j`), `derivBUsum H`
agrees with `derivUMap ((4^k)⁻¹ • (LC.pauli H)ᵀ)` and with `LAppOutputNorms.coeffSecond`. -/
theorem derivBUsum_mulVec_derivDvU_eq (des : Design (TC.Dat k)) (a θ_val p : ℝ)
    (H : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.lift P (derivBUsum P des a θ_val H) *ᵥ derivDvU P S p H θ =
      LC.lift P (derivUMap P des a θ_val (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ)) *ᵥ
        derivDvU P S p H θ := by
  refine derivBUsum_mulVec_eq_derivUMap_of_side P des a θ_val H (derivDvU P S p H θ) ?_
  intro j ω hne
  unfold derivDvU at hne
  rw [Finset.sum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hrun_side : ∀ (t : ℕ) (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
      LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u S p H θ) 0 i))
        (LC.basisInput S true) t ω' ≠ 0 →
      match ω'.2.2 j with
      | none => True
      | some (Sum.inl _) => P.pattern j = false
      | some (Sum.inr _) => P.pattern j = true := by
    intro t
    induction t with
    | zero =>
      intro ω' hω'
      simp [LC.runHist, LC.historyWith_zero, LC.initVec] at hω'
      rw [hω'.1]; simp [TC.Env.blank]
    | succ t ih =>
      intro ω' hω'
      by_cases ht : t < P.L
      · simp only [LC.runHist] at hω'
        rw [LC.historyWith_succ P _ _ ht] at hω'
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          simpa [Matrix.mulVec, dotProduct] using hω')
        have hm : LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ ω' ω₁ ≠ 0 :=
          left_ne_zero_of_mul h1
        have hκm : ω'.2.2 = ω₁.2.2 := by
          simp only [LC.midOp, Matrix.kroneckerMap_apply] at hm
          have h2 : (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ω'.2 ω₁.2 ≠ 0 :=
            right_ne_zero_of_mul hm
          have heq : ω'.2 = ω₁.2 := by
            by_contra hne; exact h2 (Matrix.one_apply_ne hne)
          exact congrArg Prod.snd heq
        obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
        have hs : LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u S p H θ) 0 i)) ⟨t, ht⟩ ω₁ ω₂ ≠ 0 :=
          left_ne_zero_of_mul h2
        have hih := ih ω₂ (right_ne_zero_of_mul h2)
        rw [hκm]
        have hslot_side : ∀ (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
            (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ),
            LC.slotOp P (LC.Ref k) VA VB ⟨t, ht⟩ ω₁ ω₂ ≠ 0 →
            match ω₁.2.2 j with
            | none => True
            | some (Sum.inl _) => P.pattern j = false
            | some (Sum.inr _) => P.pattern j = true := by
          intro VA VB hs'
          rw [LC.slotOp_apply] at hs'
          split_ifs at hs' with hsc
          · by_cases hj : j = ⟨t, ht⟩
            · subst hj
              cases hl : ω₁.2.2 ⟨t, ht⟩ with
              | none => simp [hl] at hs'
              | some l =>
                cases l with
                | inl a => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [hl, TC.Protocol.slotKraus, hp'] at hs' ⊢
                | inr b => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [hl, TC.Protocol.slotKraus, hp'] at hs' ⊢
            · have heq : ω₁.2.2 j = ω₂.2.2 j := by
                have := congrFun hsc.2.2 j
                simpa [hj] using this
              rw [heq]; exact hih
          · simp at hs'
        by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
        · subst hti
          simp only [LC.insOps, LC.insAt, if_true] at hs
          exact hslot_side _ _ hs
        · simp only [LC.insOps, LC.insAt, if_neg hti] at hs
          exact hslot_side _ _ hs
      · simp only [LC.runHist] at hω'
        rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)] at hω'
        exact ih ω' hω'
  rw [LC.runWith_def] at hi
  obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
    simpa [Matrix.mulVec, dotProduct] using hi)
  have hp : LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ω ω' ≠ 0 := left_ne_zero_of_mul h1
  have hκ : ω.2.2 = ω'.2.2 := by
    simp only [LC.postOp, Matrix.kroneckerMap_apply] at hp
    have h2 : (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ω.2 ω'.2 ≠ 0 :=
      right_ne_zero_of_mul hp
    have heq : ω.2 = ω'.2 := by
      by_contra hne; exact h2 (Matrix.one_apply_ne hne)
    exact congrArg Prod.snd heq
  rw [hκ]
  exact hrun_side P.L ω' (right_ne_zero_of_mul h1)


end

end Indefinite.LApp.Sampled
