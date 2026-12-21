import Indefinite.LAppExtractA
import Indefinite.LAppTestsLow
import Indefinite.TCGramBox

/-!
# Low-range extraction: protocol Gram polynomials, `[L4]` change operators and `[L5]` pair bridge
(`LAppExtract`)

Tier C module `LAppExtract` (row `LAppExtract` of Tier C outline Part 5.7, Lemma 9
chain).  The first, self-contained part `LAppExtractA` (hidden-matrix polynomial variables,
hidden-triple Haar charts, `[L3]` integration by parts `ibp_X`/`ibp_Y`/`ibp_Z`/`ibp_mat`,
`TagLab`, `SlotInsert`, and single-slot `slotGramPoly` with evaluation and partial derivatives)
is imported and re-exported; consumers (`LAppSequences`, ...) import this file only.

**Paper.**  Appendix C (`sections/locations.tex`), subsection "From a matrix entry to a pair of
calls" (`app:extract`):
* "The reduced cross block is multilinear in its channel slots and depends polynomially on these
  overlaps.  Differentiating `X_{al}` therefore inserts, on one tagged `A` position,
  `h_0 ∑_{u,v} conj(Z_{uv}) |P:l,v⟩⟨C:u,a|`, `h_0 = η/(1-η)`."
* Differentiating `Y_{gi}` acts analogously at `B`; differentiating `Z_{uv}` inserts the reverse
  change (`P → C`) at `A` (with `conj(X_{aj})`) or `B` (with `conj(Y_{gi})`).
* "Each channel slot occurs linearly and can be used only once."
* Eq. `(eq:shortest)`: one forward change at `A` (slot `s`) and one reverse change at `B` (slot
  `t`), paired with the defects `D_X, D_Y, D_Z`, yield
  `n^3 ⟨Γ_{ts} (D_X)_R (D_Z)_{O_s} ψ_first, Γ_{st} (D_Y)_R ψ_second⟩`.
* Appendix F (`sections/unequal.tex`, `app:separate`): expanding `1 = activeProj + idleProj` at
  each `B` slot decomposes `psiCross` over activation strings before running the IBP expansion
  (`crossPoly_full_eq_sum_act`).

**Plan.**  Tier C outline Part 5.7 (row `LAppExtract`: imports `LAppTestsLow`,
`LAppHaarIBP`, `TCGramBox`; consumer `LAppSequences`), Part 3.2 (split rule), R5 (two-list from
the start), R15 (`TCGramBox`); lower-bound appendix outline §1.B `[L3]`–`[L5]`, §2.B `[L4]`–`[L5]`,
and §5.3 entries `LAppExtract` (`changeOp`, `pderiv_X`, `pderiv_Y`, `pderiv_Z_reverse`, `ibp_X`)
and `LAppSequences`.

## Contents

* **Protocol environment operators:** `actCfg`, `slotEnvOp`, `envProdOp`, **plan `changeOp`**,
  `revChangeOp`, `actProj`, with `slotEnvOp_mul_envProdOp`, `envProdOp_mul`,
  `envProdOp_one_mulVec_ψ`, `actProj_isHermitian`, `actProj_mul_self`.
* **Gram expansion of the cross block (`TCGramBox`):** `slotBranch`, `branchPrefixOp`,
  `branchKraus`, `branchPsi`, `branchCross`, `crossWith`, `crossOfGrams`,
  `crossWith_one_eq_psiCross`, `crossWith_eq_inner`, `crossWith_eq_crossOfGrams` (through
  `TC.EnvBox.gramWith`), `crossWith_update_sum`, `crossWith_update_smul`.
* **Protocol Gram polynomial:** `crossPolyOfGrams`, `crossPoly`, `eval_crossPolyOfGrams`,
  `eval_crossPoly`, `eval_crossPoly_full`, `crossPoly_onlyVisibleVars`, `crossPoly_avoidsRow`,
  `crossPoly_rowOnlyLeading`, `continuous_eval_crossPoly`, `crossPoly_full_eq_sum_act`,
  `psiCross_eq_sum_act`.
* **One change (`[L4]`):** `pderiv_crossPolyOfGrams`, exact polynomial identities
  `pderiv_X_crossPoly`, `pderiv_Y_crossPoly`, `pderiv_Z_crossPoly`, evaluated plan forms
  **`pderiv_X`**, **`pderiv_Y`**, **`pderiv_Z_reverse`**, and the full-slot `changeOp` form
  `pderiv_X_full`.
* **Shortest-sequence pair bridge (`[L5]`):** unified `shortest_pair_mask_eq_inner_Γ` and its
  corollaries `shortest_pair_eq_inner_Γ` and `shortest_pair_act_eq_inner_Γ`.

## Proof routes

* `envProdOp_mul`, `slotEnvOp_mul_envProdOp`: entrywise matrix multiplication using
  `Fintype.prod_sum` on `Fin P.L → Option _`; each slot coordinate sums independently.
* `envProdOp_one_mulVec_ψ`, `crossWith_one_eq_psiCross`, `crossWith_eq_inner`: `ψ_apply`,
  `LC.final_apply_of_eq_none` (blank slots vanish) and `LC.final_apply_some` +
  `TC.Protocol.boxKraus` (wrong-box summands vanish).
* `crossWith_eq_crossOfGrams`: expand `ψ` on `fun s => some (slotLab P s (l s))` by `ψ_apply`,
  `LC.final_apply_some`, `TC.EnvBox.kraus_apply` and induction on `t ≤ P.L` for `P.prefixOp`,
  then factor the sum over `l', l` via `Fintype.prod_sum` into `TC.EnvBox.gramWith`.
* `crossPoly_full_eq_sum_act`: induction on a finset `S ⊆ slotsB P` using
  `slotGramPoly_full_eq_active_add_idle` and multilinearity of `crossPolyOfGrams`.
* `pderiv_crossPolyOfGrams`: Leibniz rule for `MvPolynomial.pderiv` on `Finset.prod`.
* `pderiv_X_crossPoly`, `pderiv_Y_crossPoly`, `pderiv_Z_crossPoly`: `pderiv_crossPolyOfGrams`
  followed by `pderiv_*_slotGramPoly` (`LAppExtractA`) and multilinearity of `crossPolyOfGrams`.
* `pderiv_X`, `pderiv_Y`, `pderiv_Z_reverse`: evaluate `pderiv_*_crossPoly` using `eval_crossPoly`,
  `crossWith_update_sum` and `crossWith_update_smul`.
* `shortest_pair_mask_eq_inner_Γ`: unfold `crossWith` and `inner_Γ_swap`; `s ≠ t` by
  `ne_of_mem_slotSet_ne`; `hDX.apply` and `hDZ.apply` move `DX, DZ` inside `star`, matching
  `op1 .ref DX` and `op1 (Oreg s) DZ`; the diagonal `{0, 1}` mask on `r' ∉ {s, t}` squares to
  itself and acts as `1` on tagged labels at `s, t`.

Private helpers go in the namespace `Indefinite.LApp.LAppExtractAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Protocol environment operators and `changeOp` -/

section EnvOps

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

/-- Activation-string slot mask selecting active `B`-slots `s ∈ A` and idle `B`-slots `s ∉ A`,
leaving all `A`-slots untouched (`full`). -/
def actCfg (A : Finset (Fin P.L)) : Fin P.L → SlotInsert k :=
  fun s => if P.pattern s then (if s ∈ A then .active else .idle) else .full

/-- Apply `Q : CMatrix (LC.Lab1 k κ)` on the environment register of slot `s` (on the summand of
`P.pattern s`, zero on `none` or the other box), acting as the identity on all other registers. -/
def slotEnvOp (s : Fin P.L) (Q : CMatrix (LC.Lab1 k κ)) : CMatrix (PsiCfg P k κ) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ s' : Fin P.L, s' ≠ s → ω'.2.2 s' = ω.2.2 s' then
      match P.pattern s, ω'.2.2 s, ω.2.2 s with
      | false, some (.inl l'), some (.inl l) => Q l' l
      | true, some (.inr l'), some (.inr l) => Q l' l
      | _, _, _ => 0
    else 0

/-- Apply `Q s` on the environment register of every slot `s : Fin P.L` simultaneously, acting as
the identity on output, junk and reference of `PsiCfg`. -/
def envProdOp (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) : CMatrix (PsiCfg P k κ) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
      ∏ s : Fin P.L,
        match P.pattern s, ω'.2.2 s, ω.2.2 s with
        | false, some (.inl l'), some (.inl l) => Q s l' l
        | true, some (.inr l'), some (.inr l) => Q s l' l
        | _, _, _ => 0
    else 0

/-- **Plan `changeOp`** (`locations.tex` `app:extract`, `[L4]`): forward change operator at slot
`s` (`box = false` for `A`, `true` for `B`) on `PsiCfg`. -/
def changeOp (η : ℝ) (Z : Matrix (TC.Dat k) (TC.Dat k) ℂ) (s : Fin P.L) (box : Bool)
    (a l : TC.Dat k) : CMatrix (PsiCfg P k κ) :=
  slotEnvOp P s (changeLabOp κ η Z box a l)

/-- Reverse change operator (`∂_{Z_{uv}}`) at slot `s` on `PsiCfg`. -/
def revChangeOp (η : ℝ) (M : Matrix (TC.Dat k) (TC.Dat k) ℂ) (s : Fin P.L) (box : Bool)
    (u v : TC.Dat k) : CMatrix (PsiCfg P k κ) :=
  slotEnvOp P s (revChangeLabOp κ η M box u v)

variable (k κ) in
/-- Orthogonal projector on `PsiCfg` selecting activation string `A ⊆ slotsB P`. -/
def actProj (A : Finset (Fin P.L)) : CMatrix (PsiCfg P k κ) :=
  envProdOp P fun s => (actCfg (k := k) P A s).toLabOp κ

variable [Fintype κ]

namespace LAppExtractAux

private def slotEntry {k : ℕ} {κ : Type} (b : Bool) (Q : CMatrix (LC.Lab1 k κ))
    (o' o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : ℂ :=
  match b, o', o with
  | false, some (.inl l'), some (.inl l) => Q l' l
  | true, some (.inr l'), some (.inr l) => Q l' l
  | _, _, _ => 0

private theorem sum_slotEntry_mul {k : ℕ} {κ : Type} [Fintype κ] (b : Bool)
    (Q₁ Q₂ : CMatrix (LC.Lab1 k κ)) (o' o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    ∑ o₁ : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
      slotEntry b Q₁ o' o₁ * slotEntry b Q₂ o₁ o = slotEntry b (Q₁ * Q₂) o' o := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  cases b <;> cases o' <;> cases o <;> simp [slotEntry]
  · rename_i x y; cases x <;> cases y <;> simp [Matrix.mul_apply]
  · rename_i x y; cases x <;> cases y <;> simp [Matrix.mul_apply]

private theorem slotEntry_slotLab {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    (Q : CMatrix (LC.Lab1 k κ)) (l' l : LC.Lab1 k κ) :
    slotEntry (P.pattern s) Q (some (slotLab P s l')) (some (slotLab P s l)) = Q l' l := by
  cases hs : P.pattern s <;> simp [slotEntry, slotLab, hs]

private theorem slotEntry_one_of_slotLab {k D : ℕ} {κ : Type} [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    (o' : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (l : LC.Lab1 k κ) :
    slotEntry (P.pattern s) 1 o' (some (slotLab P s l)) =
      if o' = some (slotLab P s l) then 1 else 0 := by
  cases hs : P.pattern s <;> cases o' with
  | none => simp [slotEntry, slotLab, hs]
  | some x => cases x <;> simp [slotEntry, slotLab, hs, Matrix.one_apply]

private theorem isSlotLab_of_slotEntry_ne_zero {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    {Q : CMatrix (LC.Lab1 k κ)} {o' o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)}
    (h : slotEntry (P.pattern s) Q o' o ≠ 0) :
    (∃ l', o' = some (slotLab P s l')) ∧ (∃ l, o = some (slotLab P s l)) := by
  cases hs : P.pattern s with
  | false =>
    cases o' with
    | none => simp [slotEntry, hs] at h
    | some x =>
      cases o with
      | none => simp [slotEntry, hs] at h
      | some y =>
        cases x with
        | inl l' =>
          cases y with
          | inl l => exact ⟨⟨l', by simp [slotLab, hs]⟩, ⟨l, by simp [slotLab, hs]⟩⟩
          | inr l => simp [slotEntry, hs] at h
        | inr l' => simp [slotEntry, hs] at h
  | true =>
    cases o' with
    | none => simp [slotEntry, hs] at h
    | some x =>
      cases o with
      | none => simp [slotEntry, hs] at h
      | some y =>
        cases x with
        | inl l' => simp [slotEntry, hs] at h
        | inr l' =>
          cases y with
          | inl l => simp [slotEntry, hs] at h
          | inr l => exact ⟨⟨l', by simp [slotLab, hs]⟩, ⟨l, by simp [slotLab, hs]⟩⟩

private theorem prefixOp_eq_zero_of_wrong_box {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (A B : LC.Lab1 k κ → CMatrix (Fin D)) (e : Fin P.L → LC.Lab1 k κ ⊕ LC.Lab1 k κ)
    {s : Fin P.L} {t : ℕ} (hs : s.val < t) (hw : ∀ l, e s ≠ slotLab P s l) :
    P.prefixOp A B e t = 0 := by
  induction t with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [P.prefixOp_succ A B e ht]
      by_cases hst : s.val = t
      · have hs_eq : s = ⟨t, ht⟩ := Fin.ext hst
        subst hs_eq
        have hk : P.slotKraus A B ⟨t, ht⟩ (e ⟨t, ht⟩) = 0 := by
          unfold TC.Protocol.slotKraus
          cases hp : P.pattern ⟨t, ht⟩ with
          | false =>
            cases he : e ⟨t, ht⟩ with
            | inl l => exact absurd (by simp [slotLab, hp, he]) (hw l)
            | inr l => simp [TC.Protocol.boxKraus]
          | true =>
            cases he : e ⟨t, ht⟩ with
            | inl l => simp [TC.Protocol.boxKraus]
            | inr l => exact absurd (by simp [slotLab, hp, he]) (hw l)
        simp [TC.Protocol.stepOp, hk]
      · rw [ih (by omega), Matrix.mul_zero]
    · rw [P.prefixOp_succ_of_le A B e (not_lt.mp ht)]
      exact ih (lt_of_lt_of_le s.isLt (not_lt.mp ht))

private theorem ψ_eq_zero_of_not_slotLab {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (pA ηA pB ηB r : ℝ) (π : Bool) (θ : LC.Theta1 k κ) {ω : PsiCfg P k κ}
    (h : ¬ ∀ s : Fin P.L, ∃ l : LC.Lab1 k κ, ω.2.2 s = some (slotLab P s l)) :
    ψ P S pA ηA pB ηB r π θ ω = 0 := by
  obtain ⟨⟨⟨d, hh⟩, z⟩, ref, env⟩ := ω
  push Not at h
  obtain ⟨s, hs⟩ := h
  rw [ψ_apply]
  refine Finset.sum_eq_zero fun d' _ => ?_
  by_cases hnone : ∃ s' : Fin P.L, env s' = none
  · obtain ⟨s', hs'⟩ := hnone
    have hfin := LC.final_apply_of_eq_none P (LC.boxA1 S pA ηA θ).iso
      (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
      (ω := (((LC.orderCtrl π, S.lvl .zero hh d'), z), ref, env)) hs'
    rw [hfin, mul_zero]
  · push Not at hnone
    let e : Fin P.L → LC.Lab1 k κ ⊕ LC.Lab1 k κ :=
      fun s' => (env s').get (Option.isSome_iff_ne_none.mpr (hnone s'))
    have henv : env = fun s' => some (e s') := funext fun s' => (Option.some_get _).symm
    have hw : ∀ l, e s ≠ slotLab P s l := fun l hl => hs l (by dsimp only; rw [henv]; exact congrArg some hl)
    rw [henv, LC.final_apply_some]
    have hz : ∀ inp, P.kraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
        (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) (e, z) (LC.orderCtrl π, S.lvl .zero hh d') inp = 0 := by
      intro inp
      rw [TC.Protocol.kraus_apply, TC.Protocol.pathOp,
        prefixOp_eq_zero_of_wrong_box P _ _ e s.isLt hw, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_apply]
    simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero]

private theorem sum_filled_slotLab {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {M : Type*} [AddCommMonoid M]
    (g : LowEnv P k κ → M)
    (hg : ∀ env, (¬ ∀ s : Fin P.L, ∃ l : LC.Lab1 k κ, env s = some (slotLab P s l)) → g env = 0) :
    ∑ env : LowEnv P k κ, g env = ∑ l : Fin P.L → LC.Lab1 k κ, g (fun s => some (slotLab P s (l s))) := by
  have hinj : Function.Injective (fun l : Fin P.L → LC.Lab1 k κ => fun s => some (slotLab P s (l s))) := by
    intro l₁ l₂ h
    funext s
    exact slotLab_injective P s (Option.some.inj (congrFun h s))
  symm
  rw [← Finset.sum_image (f := g) fun a _ b _ h => hinj h]
  refine Finset.sum_subset (Finset.subset_univ _) fun env _ hnot => ?_
  apply hg
  intro hall
  apply hnot
  refine Finset.mem_image.mpr ⟨fun s => (hall s).choose, Finset.mem_univ _, ?_⟩
  funext s
  exact (hall s).choose_spec.symm

end LAppExtractAux

theorem envProdOp_conjTranspose (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    (envProdOp P Q)ᴴ = envProdOp P fun s => (Q s)ᴴ := by
  ext ω' ω
  simp only [Matrix.conjTranspose_apply, envProdOp, Matrix.of_apply]
  by_cases h : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, star_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    cases P.pattern s <;> cases ω'.2.2 s <;> cases ω.2.2 s <;> simp
    · rename_i x y; cases x <;> cases y <;> simp
    · rename_i x y; cases x <;> cases y <;> simp
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩, star_zero]

theorem envProdOp_mul (Q₁ Q₂ : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    envProdOp P Q₁ * envProdOp P Q₂ = envProdOp P fun s => Q₁ s * Q₂ s := by
  ext ω' ω
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [envProdOp, Matrix.of_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos h]
    rw [Finset.sum_eq_single ω'.1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single ω'.2.1]
      · simp only [true_and, h.1, h.2, if_true]
        change ∑ e₁ : LowEnv P k κ,
            (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q₁ s) (ω'.2.2 s) (e₁ s)) *
            (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q₂ s) (e₁ s) (ω.2.2 s)) =
          ∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q₁ s * Q₂ s) (ω'.2.2 s) (ω.2.2 s)
        simp_rw [← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (f := fun s o₁ =>
          LAppExtractAux.slotEntry (P.pattern s) (Q₁ s) (ω'.2.2 s) o₁ *
            LAppExtractAux.slotEntry (P.pattern s) (Q₂ s) o₁ (ω.2.2 s))]
        exact Finset.prod_congr rfl fun s _ =>
          LAppExtractAux.sum_slotEntry_mul (P.pattern s) (Q₁ s) (Q₂ s) (ω'.2.2 s) (ω.2.2 s)
      · intro r₁ _ hr₁
        rw [Finset.sum_eq_zero]; intro e₁ _; simp [hr₁.symm]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    · intro x₁ _ hx₁
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx₁.symm]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_
    by_cases h1 : ω'.1 = x₁ ∧ ω'.2.1 = r₁
    · have h2 : ¬ (x₁ = ω.1 ∧ r₁ = ω.2.1) := fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      simp [h2]
    · dsimp only; rw [if_neg h1, zero_mul]

theorem slotEnvOp_mul_envProdOp (s : Fin P.L) (M : CMatrix (LC.Lab1 k κ))
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    slotEnvOp P s M * envProdOp P Q = envProdOp P (Function.update Q s (M * Q s)) := by
  ext ω' ω
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [slotEnvOp, envProdOp, Matrix.of_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos h]
    rw [Finset.sum_eq_single ω'.1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single ω'.2.1]
      · simp only [true_and, h.1, h.2, if_true]
        change ∑ e₁ : LowEnv P k κ,
            (if ∀ s' : Fin P.L, s' ≠ s → ω'.2.2 s' = e₁ s' then
              LAppExtractAux.slotEntry (P.pattern s) M (ω'.2.2 s) (e₁ s) else 0) *
            (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r') (e₁ r') (ω.2.2 r')) =
          ∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Function.update Q s (M * Q s) r')
            (ω'.2.2 r') (ω.2.2 r')
        have hsum_upd : ∑ e₁ : LowEnv P k κ,
            (if ∀ s' : Fin P.L, s' ≠ s → ω'.2.2 s' = e₁ s' then
              LAppExtractAux.slotEntry (P.pattern s) M (ω'.2.2 s) (e₁ s) else 0) *
            (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r') (e₁ r') (ω.2.2 r')) =
            ∑ o₁ : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
              LAppExtractAux.slotEntry (P.pattern s) M (ω'.2.2 s) o₁ *
              (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r')
                (Function.update ω'.2.2 s o₁ r') (ω.2.2 r')) := by
          have hinj : Function.Injective (fun o₁ => Function.update ω'.2.2 s o₁) :=
            fun a b hab => by simpa using congrFun hab s
          let F : LowEnv P k κ → ℂ := fun e₁ =>
            (if ∀ s' : Fin P.L, s' ≠ s → ω'.2.2 s' = e₁ s' then
              LAppExtractAux.slotEntry (P.pattern s) M (ω'.2.2 s) (e₁ s) else 0) *
            (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r') (e₁ r') (ω.2.2 r'))
          have hsub : ∑ e₁ ∈ Finset.univ.image (fun o₁ => Function.update ω'.2.2 s o₁), F e₁ =
              ∑ e₁ : LowEnv P k κ, F e₁ :=
            Finset.sum_subset (Finset.subset_univ _) fun e₁ _ hnot => by
              dsimp only [F]
              by_cases hall : ∀ s' : Fin P.L, s' ≠ s → ω'.2.2 s' = e₁ s'
              · exfalso; apply hnot
                refine Finset.mem_image.mpr ⟨e₁ s, Finset.mem_univ _, ?_⟩
                funext s'
                by_cases hs' : s' = s
                · subst hs'; simp
                · rw [Function.update_of_ne hs', hall s' hs']
              · rw [if_neg hall, zero_mul]
          change ∑ e₁ : LowEnv P k κ, F e₁ = _
          rw [← hsub, Finset.sum_image fun a _ b _ hab => hinj hab]
          refine Finset.sum_congr rfl fun o₁ _ => ?_
          dsimp only [F]
          have hall : ∀ s' : Fin P.L, s' ≠ s → ω'.2.2 s' = Function.update ω'.2.2 s o₁ s' :=
            fun s' hs' => (Function.update_of_ne hs' _ _).symm
          rw [if_pos hall, Function.update_self]
        rw [hsum_upd]
        have hfac : ∀ o₁, LAppExtractAux.slotEntry (P.pattern s) M (ω'.2.2 s) o₁ *
              (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r')
                (Function.update ω'.2.2 s o₁ r') (ω.2.2 r')) =
            (LAppExtractAux.slotEntry (P.pattern s) M (ω'.2.2 s) o₁ *
              LAppExtractAux.slotEntry (P.pattern s) (Q s) o₁ (ω.2.2 s)) *
            (∏ r' ∈ Finset.univ.erase s,
              LAppExtractAux.slotEntry (P.pattern r') (Q r') (ω'.2.2 r') (ω.2.2 r')) := by
          intro o₁
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self,
            ← mul_assoc]
          congr 1
          exact Finset.prod_congr rfl fun r' hr' => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
        simp_rw [hfac, ← Finset.sum_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self,
          LAppExtractAux.sum_slotEntry_mul]
        congr 1
        exact Finset.prod_congr rfl fun r' hr' => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
      · intro r₁ _ hr₁
        exact Finset.sum_eq_zero fun _ _ => by simp [hr₁.symm]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    · intro x₁ _ hx₁
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx₁.symm]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_
    by_cases h1 : ω'.1 = x₁ ∧ ω'.2.1 = r₁
    · have h2 : ¬ (x₁ = ω.1 ∧ r₁ = ω.2.1) := fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      simp [h2]
    · dsimp only; rw [if_neg (fun h' => h1 ⟨h'.1, h'.2.1⟩), zero_mul]

theorem envProdOp_one_mulVec_ψ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : LC.Theta1 k κ) :
    envProdOp P (fun _ => (1 : CMatrix (LC.Lab1 k κ))) *ᵥ ψ P S pA ηA pB ηB r π θ =
      ψ P S pA ηA pB ηB r π θ := by
  funext ω'
  rw [Matrix.mulVec, dotProduct]
  by_cases hω' : ∀ s : Fin P.L, ∃ l : LC.Lab1 k κ, ω'.2.2 s = some (slotLab P s l)
  · rw [Finset.sum_eq_single ω']
    · have h1 : envProdOp P (fun _ => (1 : CMatrix (LC.Lab1 k κ))) ω' ω' = 1 := by
        simp only [envProdOp, Matrix.of_apply, and_self, ↓reduceIte]
        refine Finset.prod_eq_one fun s _ => ?_
        obtain ⟨l, hl⟩ := hω' s
        rw [hl]; cases hs : P.pattern s <;> simp [slotLab, hs]
      rw [h1, one_mul]
    · intro ω _ hne
      by_cases hω : ∀ s : Fin P.L, ∃ l : LC.Lab1 k κ, ω.2.2 s = some (slotLab P s l)
      · have h0 : envProdOp P (fun _ => (1 : CMatrix (LC.Lab1 k κ))) ω' ω = 0 := by
          simp only [envProdOp, Matrix.of_apply]
          split_ifs with h12
          · have hne_e : ω'.2.2 ≠ ω.2.2 := fun he => hne (Prod.ext h12.1.symm (Prod.ext h12.2.symm he.symm))
            have ⟨s, hs⟩ : ∃ s, ω'.2.2 s ≠ ω.2.2 s := by
              by_contra hall; push Not at hall; exact hne_e (funext hall)
            refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
            obtain ⟨l', hl'⟩ := hω' s; obtain ⟨l, hl⟩ := hω s
            rw [hl', hl]
            have hll : l' ≠ l := fun h => hs (by rw [hl', hl, h])
            cases hp : P.pattern s <;> simp [slotLab, hp, hll]
          · rfl
        rw [h0, zero_mul]
      · rw [LAppExtractAux.ψ_eq_zero_of_not_slotLab P S pA ηA pB ηB r π θ hω, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ ω') h0
  · rw [LAppExtractAux.ψ_eq_zero_of_not_slotLab P S pA ηA pB ηB r π θ hω']
    refine Finset.sum_eq_zero fun ω _ => ?_
    push Not at hω'; obtain ⟨s, hs⟩ := hω'
    have h0 : envProdOp P (fun _ => (1 : CMatrix (LC.Lab1 k κ))) ω' ω = 0 := by
      simp only [envProdOp, Matrix.of_apply]
      split_ifs
      · refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        change LAppExtractAux.slotEntry (P.pattern s) 1 (ω'.2.2 s) (ω.2.2 s) = 0
        by_contra hne
        obtain ⟨⟨l', hl'⟩, _⟩ := LAppExtractAux.isSlotLab_of_slotEntry_ne_zero P s hne
        exact hs l' hl'
      · rfl
    rw [h0, zero_mul]

theorem actProj_isHermitian (A : Finset (Fin P.L)) : (actProj P k κ A).IsHermitian := by
  change (envProdOp P fun s => (actCfg (k := k) P A s).toLabOp κ)ᴴ = _
  rw [envProdOp_conjTranspose]
  congr 1; funext s
  dsimp only [actCfg]
  split_ifs <;> simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj, Matrix.conjTranspose_single]

theorem actProj_mul_self (A : Finset (Fin P.L)) :
    actProj P k κ A * actProj P k κ A = actProj P k κ A := by
  change envProdOp P _ * envProdOp P _ = envProdOp P _
  rw [envProdOp_mul]
  congr 1; funext s
  dsimp only [actCfg]
  split_ifs <;> simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_same]

end EnvOps

/-! ### Branch-path amplitudes and Gram representation of `crossWith` (`TCGramBox`) -/

section BranchGram

variable {k D : ℕ}

/-- Branch operators of box `A` (`false`) and box `B` (`true`), independent of `κ, η_A, η_B, t`
(definitionally equal to `(slotBox ...).B`). -/
def slotBranch (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) : Bool → LC.Br1 k → CMatrix (Fin D)
  | false => (LC.box1 (κ := Empty) S pA 0 1 1 1 UV.1).B
  | true => (LC.box1 (κ := Empty) S pB 0 r 1 1 UV.2).B

@[simp] theorem slotBox_B {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D)
    (pA ηA pB ηB r : ℝ) (t : TC.HiddenTriple (TC.Dat k) κ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (isB : Bool) :
    (slotBox S pA ηA pB ηB r (t, UV) isB).B = slotBranch S pA pB r UV isB := by
  cases isB <;> rfl

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- Prefix product of branch operators along a branch string `b : Fin P.L → LC.Br1 k`. -/
def branchPrefixOp (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (b : Fin P.L → LC.Br1 k) :
    ℕ → CMatrix (Fin D × P.Mem)
  | 0 => 1
  | t + 1 =>
    if h : t < P.L then
      P.mid ⟨t, h⟩ *
        (slotBranch S pA pB r UV (P.pattern ⟨t, h⟩) (b ⟨t, h⟩) ⊗ₖ (1 : CMatrix P.Mem)) *
        branchPrefixOp S pA pB r UV b t
    else branchPrefixOp S pA pB r UV b t

/-- Full branch-path operator `krausOf post z * branchPathOp b * pre`. -/
def branchKraus (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (b : Fin P.L → LC.Br1 k) (z : P.Junk) :
    Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ :=
  TC.krausOf P.post z * branchPrefixOp P S pA pB r UV b P.L * P.pre

/-- Corrected path-0 output amplitude of a fixed branch string `b` (independent of `κ, η, t`). -/
def branchPsi (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (π : Bool) (b : Fin P.L → LC.Br1 k)
    (d : TC.Dat k) (h : Fin 2) (z : P.Junk) (ref : LC.Ref k) : ℂ :=
  ∑ d' : TC.Dat k,
    star (((if π then UV.1 else UV.2).get h : CMatrix (TC.Dat k)) d' d) *
      ∑ inp : Fin 2 × Fin D,
        branchKraus P S pA pB r UV b z (LC.orderCtrl π, S.lvl .zero h d') inp *
          LC.basisInput S π (inp, ref)

/-- Cross-block contribution of a pair of branch strings `(b', b)` (`b'` bra, `b` ket). -/
def branchCross (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (b' b : Fin P.L → LC.Br1 k)
    (p q : TC.Dat k × TC.Dat k) : ℂ :=
  ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
    branchPsi P S pA pB r UV true b p.1 h z (c, p.2, h') *
      star (branchPsi P S pA pB r UV false b' q.1 h z (c, q.2, h'))

/-- The circuit cross block with arbitrary slot environment insertions
`Q : Fin P.L → CMatrix (LC.Lab1 k κ)` (at `Q = fun _ => 1` this is `psiCross`). -/
def crossWith {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (θ : LC.Theta1 k κ) (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) : CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun p q =>
    ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
      ∑ l' : Fin P.L → LC.Lab1 k κ, ∑ l : Fin P.L → LC.Lab1 k κ,
        (∏ s : Fin P.L, Q s (l' s) (l s)) *
          ψ P S pA ηA pB ηB r true θ (((p.1, h), z), (c, p.2, h'),
            fun s => some (slotLab P s (l s))) *
          star (ψ P S pA ηA pB ηB r false θ (((q.1, h), z), (c, q.2, h'),
            fun s => some (slotLab P s (l' s))))

/-- The circuit cross block as a multilinear function of slot Gram matrices `G s`. -/
def crossOfGrams (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) ℂ) : CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun p q =>
    ∑ b' : Fin P.L → LC.Br1 k, ∑ b : Fin P.L → LC.Br1 k,
      (∏ s : Fin P.L, G s (b' s) (b s)) * branchCross P S pA pB r UV b' b p q

namespace LAppExtractAux

private theorem branchPrefixOp_congr {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) {b₁ b₂ : Fin P.L → LC.Br1 k} {t : ℕ}
    (h : ∀ s : Fin P.L, s.val < t → b₁ s = b₂ s) :
    branchPrefixOp P S pA pB r UV b₁ t = branchPrefixOp P S pA pB r UV b₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    by_cases ht : t < P.L
    · simp only [branchPrefixOp, dif_pos ht, h ⟨t, ht⟩ (Nat.lt_succ_self t), ih']
    · simp only [branchPrefixOp, dif_neg ht, ih']

private theorem sum_kronecker_one {ι α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → CMatrix α) :
    (∑ i ∈ s, f i) ⊗ₖ (1 : CMatrix β) = ∑ i ∈ s, (f i ⊗ₖ (1 : CMatrix β)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem prefixOp_eq_sum_branchPrefixOp {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (pA ηA pB ηB r : ℝ) (t : TC.HiddenTriple (TC.Dat k) κ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (l : Fin P.L → LC.Lab1 k κ) (m : ℕ) :
    P.prefixOp (TC.krausOf (LC.boxA1 S pA ηA (t, UV)).iso)
        (TC.krausOf (LC.boxB1 S pB ηB r (t, UV)).iso) (fun s => slotLab P s (l s)) m =
      ∑ b : Fin P.L → LC.Br1 k,
        (∏ s : Fin P.L,
          if s.val < m then (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)
          else if b s = .idle then 1 else 0) •
        branchPrefixOp P S pA pB r UV b m := by
  induction m with
  | zero =>
    rw [TC.Protocol.prefixOp_zero, Fintype.sum_eq_single (fun _ : Fin P.L => LC.Br1.idle)]
    · simp [branchPrefixOp]
    · intro b hb
      have ⟨s, hs⟩ : ∃ s, b s ≠ .idle := by
        by_contra hall; push Not at hall; exact hb (funext hall)
      have h0 : (∏ s' : Fin P.L,
          if s'.val < 0 then (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s')).e (b s') (l s')
          else if b s' = .idle then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
      rw [h0, zero_smul]
  | succ m ih =>
    by_cases hm : m < P.L
    · rw [TC.Protocol.prefixOp_succ _ _ _ _ hm, ih]
      have hslot : P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA (t, UV)).iso)
          (TC.krausOf (LC.boxB1 S pB ηB r (t, UV)).iso) ⟨m, hm⟩ (slotLab P ⟨m, hm⟩ (l ⟨m, hm⟩)) =
          ∑ bm : LC.Br1 k,
            (slotBox S pA ηA pB ηB r (t, UV) (P.pattern ⟨m, hm⟩)).e bm (l ⟨m, hm⟩) •
              slotBranch S pA pB r UV (P.pattern ⟨m, hm⟩) bm := by
        cases hp : P.pattern ⟨m, hm⟩ <;>
          (simp [TC.Protocol.slotKraus, slotLab, hp, slotBox, TC.EnvBox.kraus_apply]; rfl)
      rw [TC.Protocol.stepOp, hslot, sum_kronecker_one]
      conv_lhs => arg 1; rw [Matrix.mul_sum]
      rw [Finset.sum_mul]
      let g (b : Fin P.L → LC.Br1 k) : CMatrix (Fin D × P.Mem) :=
        (∏ s : Fin P.L,
          if s.val < m + 1 then (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)
          else if b s = .idle then 1 else 0) •
        branchPrefixOp P S pA pB r UV b (m + 1)
      have hLHS : ∑ bm : LC.Br1 k,
          P.mid ⟨m, hm⟩ *
            ((slotBox S pA ηA pB ηB r (t, UV) (P.pattern ⟨m, hm⟩)).e bm (l ⟨m, hm⟩) •
              slotBranch S pA pB r UV (P.pattern ⟨m, hm⟩) bm ⊗ₖ (1 : CMatrix P.Mem)) *
            ∑ b : Fin P.L → LC.Br1 k,
              (∏ s : Fin P.L,
                if s.val < m then (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)
                else if b s = .idle then 1 else 0) •
              branchPrefixOp P S pA pB r UV b m =
          ∑ bm : LC.Br1 k, ∑ b : Fin P.L → LC.Br1 k,
            if b ⟨m, hm⟩ = .idle then g (Function.update b ⟨m, hm⟩ bm) else 0 := by
        refine Finset.sum_congr rfl fun bm _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
        by_cases hb : b ⟨m, hm⟩ = .idle
        · rw [if_pos hb]
          dsimp only [g]
          have hbr : branchPrefixOp P S pA pB r UV (Function.update b ⟨m, hm⟩ bm) (m + 1) =
              P.mid ⟨m, hm⟩ *
                (slotBranch S pA pB r UV (P.pattern ⟨m, hm⟩) bm ⊗ₖ (1 : CMatrix P.Mem)) *
                branchPrefixOp P S pA pB r UV b m := by
            simp only [branchPrefixOp, dif_pos hm, Function.update_self]
            congr 1
            exact branchPrefixOp_congr P S pA pB r UV fun s hs =>
              Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega) _ _
          rw [hbr]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨m, hm⟩),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨m, hm⟩)]
          simp only [lt_self_iff_false, ↓reduceIte, hb, one_mul, Nat.lt_succ_self,
            Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun s hs => ?_
          have hne : s ≠ ⟨m, hm⟩ := Finset.ne_of_mem_erase hs
          have hne_val : s.val ≠ m := fun heq => hne (Fin.ext heq)
          rw [Function.update_of_ne hne]
          have hiff : s.val < m + 1 ↔ s.val < m := by omega
          simp only [hiff]
        · rw [if_neg hb]
          have h0 : (∏ s : Fin P.L,
              if s.val < m then (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)
              else if b s = .idle then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨m, hm⟩) (by simp [hb])
          rw [h0, mul_zero, zero_smul]
      simp_rw [← Matrix.smul_kronecker] at hLHS
      rw [hLHS, ← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun p : LC.Br1 k × (Fin P.L → LC.Br1 k) => Function.update p.2 ⟨m, hm⟩ p.1)
        (fun b' : Fin P.L → LC.Br1 k => (b' ⟨m, hm⟩, Function.update b' ⟨m, hm⟩ .idle))
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro ⟨bm, b⟩ hp
        have hb : b ⟨m, hm⟩ = .idle := (Finset.mem_filter.mp hp).2
        apply Prod.ext
        · simp
        · funext s; by_cases hs : s = ⟨m, hm⟩
          · subst hs; simp [hb]
          · simp [Function.update_of_ne hs]
      · intro b' _
        funext s; by_cases hs : s = ⟨m, hm⟩
        · subst hs; simp
        · simp [Function.update_of_ne hs]
      · intro _ _; rfl
    · rw [TC.Protocol.prefixOp_succ_of_le _ _ _ _ (not_lt.mp hm), ih]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbr : branchPrefixOp P S pA pB r UV b (m + 1) = branchPrefixOp P S pA pB r UV b m := by
        simp [branchPrefixOp, hm]
      rw [hbr]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hiff : s.val < m + 1 ↔ s.val < m := by have := s.isLt; omega
      simp only [hiff]

private theorem ψ_eq_sum_branchPsi {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (pA ηA pB ηB r : ℝ) (π : Bool) (t : TC.HiddenTriple (TC.Dat k) κ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (l : Fin P.L → LC.Lab1 k κ)
    (d : TC.Dat k) (h : Fin 2) (z : P.Junk) (ref : LC.Ref k) :
    ψ P S pA ηA pB ηB r π (t, UV) (((d, h), z), ref, fun s => some (slotLab P s (l s))) =
      ∑ b : Fin P.L → LC.Br1 k,
        (∏ s : Fin P.L, (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)) *
          branchPsi P S pA pB r UV π b d h z ref := by
  rw [ψ_apply]
  have hfin : ∀ d' : TC.Dat k,
      LC.final P (LC.boxA1 S pA ηA (t, UV)).iso (LC.boxB1 S pB ηB r (t, UV)).iso (LC.basisInput S π)
        (((LC.orderCtrl π, S.lvl .zero h d'), z), ref, fun s => some (slotLab P s (l s))) =
      ∑ inp : Fin 2 × Fin D,
        P.kraus (TC.krausOf (LC.boxA1 S pA ηA (t, UV)).iso)
          (TC.krausOf (LC.boxB1 S pB ηB r (t, UV)).iso)
          (fun s => slotLab P s (l s), z) (LC.orderCtrl π, S.lvl .zero h d') inp *
          LC.basisInput S π (inp, ref) :=
    fun d' => LC.final_apply_some P (LC.boxA1 S pA ηA (t, UV)).iso (LC.boxB1 S pB ηB r (t, UV)).iso
      (LC.basisInput S π) (fun s => slotLab P s (l s)) (LC.orderCtrl π, S.lvl .zero h d') z ref
  simp_rw [hfin]
  have hpath : P.pathOp (TC.krausOf (LC.boxA1 S pA ηA (t, UV)).iso)
        (TC.krausOf (LC.boxB1 S pB ηB r (t, UV)).iso) (fun s => slotLab P s (l s)) =
      ∑ b : Fin P.L → LC.Br1 k,
        (∏ s : Fin P.L, (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)) •
          branchPrefixOp P S pA pB r UV b P.L := by
    simpa [TC.Protocol.pathOp, Fin.isLt] using
      prefixOp_eq_sum_branchPrefixOp P S pA ηA pB ηB r t UV l P.L
  have hkraus : P.kraus (TC.krausOf (LC.boxA1 S pA ηA (t, UV)).iso)
        (TC.krausOf (LC.boxB1 S pB ηB r (t, UV)).iso) (fun s => slotLab P s (l s), z) =
      ∑ b : Fin P.L → LC.Br1 k,
        (∏ s : Fin P.L, (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e (b s) (l s)) •
          branchKraus P S pA pB r UV b z := by
    rw [TC.Protocol.kraus_apply, hpath]
    conv_lhs => arg 1; rw [Matrix.mul_sum]
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by
      simp [branchKraus, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hkraus, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ d', ∑ inp, ∑ b, _
      = ∑ d', ∑ b, ∑ inp, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ d', ∑ inp, _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [branchPsi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun inp _ => ?_
        cases π <;> simp [retPairLow] <;> ring

end LAppExtractAux

section CrossWithLemmas

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem crossWith_one_eq_psiCross (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) :
    crossWith P S pA ηA pB ηB r θ (fun _ => 1) = psiCross P S pA ηA pB ηB r θ := by
  ext p q
  simp only [crossWith, psiCross, Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  have hL : ∑ l' : Fin P.L → LC.Lab1 k κ, ∑ l : Fin P.L → LC.Lab1 k κ,
        (∏ s : Fin P.L, (1 : CMatrix (LC.Lab1 k κ)) (l' s) (l s)) *
          ψ P S pA ηA pB ηB r true θ (((p.1, h), z), (c, p.2, h'),
            fun s => some (slotLab P s (l s))) *
          star (ψ P S pA ηA pB ηB r false θ (((q.1, h), z), (c, q.2, h'),
            fun s => some (slotLab P s (l' s)))) =
      ∑ l : Fin P.L → LC.Lab1 k κ,
        ψ P S pA ηA pB ηB r true θ (((p.1, h), z), (c, p.2, h'),
          fun s => some (slotLab P s (l s))) *
        star (ψ P S pA ηA pB ηB r false θ (((q.1, h), z), (c, q.2, h'),
          fun s => some (slotLab P s (l s)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hne
      have ⟨s, hs⟩ : ∃ s, l' s ≠ l s := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have h0 : ∏ s' : Fin P.L, (1 : CMatrix (LC.Lab1 k κ)) (l' s') (l s') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
      rw [h0, zero_mul, zero_mul]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hL, LAppExtractAux.sum_filled_slotLab P]
  intro env hnot
  rw [LAppExtractAux.ψ_eq_zero_of_not_slotLab P S pA ηA pB ηB r true θ hnot, zero_mul]

theorem crossWith_eq_inner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ)
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) (a i g j : TC.Dat k) :
    crossWith P S pA ηA pB ηB r θ Q (a, i) (g, j) =
      star (ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
        (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          envProdOp P Q) *ᵥ ψ P S pA ηA pB ηB r true θ) := by
  have hop : ∀ (ω' ω : PsiCfg P k κ),
      ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        envProdOp P Q) ω' ω =
      if ω'.1.1.1 = g ∧ ω.1.1.1 = a ∧ ω'.2.1.2.1 = j ∧ ω.2.1.2.1 = i ∧
          ω'.1.1.2 = ω.1.1.2 ∧ ω'.1.2 = ω.1.2 ∧
          ω'.2.1.1 = ω.2.1.1 ∧ ω'.2.1.2.2 = ω.2.1.2.2 then
        ∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (ω'.2.2 s) (ω.2.2 s)
      else 0 := by
    intro ⟨⟨⟨d', h'⟩, z'⟩, ⟨c', r', hh'⟩, e'⟩ ⟨⟨⟨d, h⟩, z⟩, ⟨c, r0, hh⟩, e⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single (((a, h'), z'), (c', r', hh'), e')]
    · rw [TC.Regs.op1, TC.Lens.op_apply]
      have hout : ((psiRegs P k κ).lens .out).link
          (((d', h'), z'), (c', r', hh'), e') (((a, h'), z'), (c', r', hh'), e') =
          some (d', a) := by
        rw [TC.Lens.link_of_get (v := d') (v' := a) rfl rfl]
        simp [psiRegs, TC.Regs.cfg_set_out, psiOutLens, TC.Lens.fst, TC.Lens.whole]
      rw [hout, Option.elim_some, Matrix.mul_apply]
      rw [Finset.sum_eq_single (((a, h'), z'), (c', i, hh'), e')]
      · rw [TC.Regs.op1, TC.Lens.op_apply]
        have href : ((psiRegs P k κ).lens .ref).link
            (((a, h'), z'), (c', r', hh'), e') (((a, h'), z'), (c', i, hh'), e') =
            some (r', i) := by
          rw [TC.Lens.link_of_get (v := r') (v' := i) rfl rfl]
          simp [psiRegs, TC.Regs.cfg_set_ref]
        rw [href, Option.elim_some]
        change Matrix.single g a 1 d' a * (Matrix.single j i 1 r' i *
            (if ((a, h'), z') = ((d, h), z) ∧ (c', i, hh') = (c, r0, hh) then
              ∏ s, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s) else 0)) = _
        by_cases hcond : d' = g ∧ d = a ∧ r' = j ∧ r0 = i ∧
            h' = h ∧ z' = z ∧ c' = c ∧ hh' = hh
        · rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
        · rw [if_neg hcond]
          by_cases hd' : g = d'
          · by_cases hd : a = d
            · by_cases hr' : j = r'
              · by_cases hr0 : i = r0
                · by_cases hhh : h' = h
                  · by_cases hz : z' = z
                    · by_cases hc : c' = c
                      · by_cases hhh' : hh' = hh
                        · exact absurd ⟨hd'.symm, hd.symm, hr'.symm, hr0.symm, hhh, hz, hc, hhh'⟩ hcond
                        · simp [hhh']
                      · simp [hc]
                    · simp [hz]
                  · simp [hhh]
                · simp [hr0]
              · simp [Matrix.single_apply, hr']
            · simp [hd]
          · simp [Matrix.single_apply, hd']
      · intro ω₁ _ hne
        rw [TC.Regs.op1, TC.Lens.op_apply]
        cases hlk : ((psiRegs P k κ).lens .ref).link (((a, h'), z'), (c', r', hh'), e') ω₁ with
        | none => simp
        | some pr =>
          simp only [Option.elim_some, Matrix.single_apply]
          split_ifs with hpr
          · have h1 := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .ref)).mp hlk
            have : ω₁ = (((a, h'), z'), (c', i, hh'), e') := by
              rw [← h1.2, ← hpr.2]; rfl
            exact absurd this hne
          · simp
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro ω₁ _ hne
      rw [TC.Regs.op1, TC.Lens.op_apply]
      cases hlk : ((psiRegs P k κ).lens .out).link (((d', h'), z'), (c', r', hh'), e') ω₁ with
      | none => simp
      | some pr =>
        simp only [Option.elim_some, Matrix.single_apply]
        split_ifs with hpr
        · have h1 := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .out)).mp hlk
          have : ω₁ = (((a, h'), z'), (c', r', hh'), e') := by
            rw [← h1.2, ← hpr.2]; rfl
          exact absurd this hne
        · simp
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [dotProduct]
  have hsum_psi : ∀ (f : PsiCfg P k κ → ℂ),
      ∑ ω : PsiCfg P k κ, f ω =
        ∑ d : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ r0 : TC.Dat k,
          ∑ hh : Fin 2, ∑ e : LowEnv P k κ, f (((d, h), z), (c, r0, hh), e) := fun f => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hsum_psi]
  have hmv : ∀ (d' : TC.Dat k) (h : Fin 2) (z : P.Junk) (c : Fin 2) (r' : TC.Dat k)
      (h' : Fin 2) (e' : LowEnv P k κ),
      star (ψ P S pA ηA pB ηB r false θ) (((d', h), z), (c, r', h'), e') *
        (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          envProdOp P Q) *ᵥ ψ P S pA ηA pB ηB r true θ) (((d', h), z), (c, r', h'), e') =
      ∑ d : TC.Dat k, ∑ h1 : Fin 2, ∑ z1 : P.Junk, ∑ c1 : Fin 2, ∑ r1 : TC.Dat k,
        ∑ h1' : Fin 2, ∑ e : LowEnv P k κ,
          star (ψ P S pA ηA pB ηB r false θ (((d', h), z), (c, r', h'), e')) *
            ((if d' = g ∧ d = a ∧ r' = j ∧ r1 = i ∧
                h = h1 ∧ z = z1 ∧ c = c1 ∧ h' = h1' then
              ∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)
              else 0) *
              ψ P S pA ηA pB ηB r true θ (((d, h1), z1), (c1, r1, h1'), e)) := fun d' h z c r' h' e' => by
    rw [Pi.star_apply, Matrix.mulVec, dotProduct, hsum_psi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [hop]
  have hRHS_rew : ∑ d' : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ r' : TC.Dat k,
      ∑ h' : Fin 2, ∑ e' : LowEnv P k κ,
        star (ψ P S pA ηA pB ηB r false θ) (((d', h), z), (c, r', h'), e') *
          (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            envProdOp P Q) *ᵥ ψ P S pA ηA pB ηB r true θ) (((d', h), z), (c, r', h'), e') =
      ∑ d' : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ r' : TC.Dat k,
        ∑ h' : Fin 2, ∑ e' : LowEnv P k κ,
        ∑ d : TC.Dat k, ∑ h1 : Fin 2, ∑ z1 : P.Junk, ∑ c1 : Fin 2, ∑ r1 : TC.Dat k,
          ∑ h1' : Fin 2, ∑ e : LowEnv P k κ,
            star (ψ P S pA ηA pB ηB r false θ (((d', h), z), (c, r', h'), e')) *
              ((if d' = g ∧ d = a ∧ r' = j ∧ r1 = i ∧
                  h = h1 ∧ z = z1 ∧ c = c1 ∧ h' = h1' then
                ∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)
                else 0) *
                ψ P S pA ηA pB ηB r true θ (((d, h1), z1), (c1, r1, h1'), e)) :=
    Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun h' _ =>
      Finset.sum_congr rfl fun e' _ => hmv d' h z c r' h' e'
  rw [hRHS_rew]
  trans (∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
      ∑ e' : LowEnv P k κ, ∑ e : LowEnv P k κ,
        (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)) *
          ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e) *
          star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')))
  · rw [crossWith, Matrix.of_apply]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    have h1 : ∀ e' : LowEnv P k κ,
        ∑ e : LowEnv P k κ,
          (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)) *
            ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e) *
            star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')) =
        if ∀ s : Fin P.L, ∃ l, e' s = some (slotLab P s l) then
          ∑ l : Fin P.L → LC.Lab1 k κ,
            (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s)
              (some (slotLab P s (l s)))) *
            ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'),
              fun s => some (slotLab P s (l s))) *
            star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e'))
        else 0 := by
      intro e'
      split_ifs with he'
      · exact LAppExtractAux.sum_filled_slotLab P _ fun e hnot => by
          rw [LAppExtractAux.ψ_eq_zero_of_not_slotLab P S pA ηA pB ηB r true θ hnot]
          simp
      · refine Finset.sum_eq_zero fun e _ => ?_
        push Not at he'; obtain ⟨s, hs⟩ := he'
        have h0 : LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s) = 0 := by
          by_contra hne
          obtain ⟨⟨l', hl'⟩, _⟩ := LAppExtractAux.isSlotLab_of_slotEntry_ne_zero P s hne
          exact hs l' hl'
        rw [Finset.prod_eq_zero (Finset.mem_univ s) h0, zero_mul, zero_mul]
    simp_rw [h1]
    rw [LAppExtractAux.sum_filled_slotLab P _ fun e' hnot => if_neg hnot]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [if_pos fun s => ⟨l' s, rfl⟩]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [LAppExtractAux.slotEntry_slotLab]
  · symm
    have hRHS_eq : ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
          ∑ e' : LowEnv P k κ, ∑ e : LowEnv P k κ,
            (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)) *
              ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e) *
              star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')) =
        ∑ d' : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ r' : TC.Dat k, ∑ h' : Fin 2,
          ∑ e' : LowEnv P k κ,
          ∑ d : TC.Dat k, ∑ h1 : Fin 2, ∑ z1 : P.Junk, ∑ c1 : Fin 2, ∑ r1 : TC.Dat k, ∑ h1' : Fin 2,
            ∑ e : LowEnv P k κ,
            star (ψ P S pA ηA pB ηB r false θ (((d', h), z), (c, r', h'), e')) *
            ((if d' = g ∧ d = a ∧ r' = j ∧ r1 = i ∧ h = h1 ∧ z = z1 ∧ c = c1 ∧ h' = h1' then
              ∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s) else 0) *
            ψ P S pA ηA pB ηB r true θ (((d, h1), z1), (c1, r1, h1'), e)) := by
      have hcoll : ∀ (z : P.Junk) (c h h' : Fin 2) (e' e : LowEnv P k κ),
          (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)) *
            ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e) *
            star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')) =
          star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')) *
            ((∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)) *
            ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e)) := fun _ _ _ _ _ _ => by ring
      rw [Fintype.sum_eq_single g (fun x hx => by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => ?_
        rw [if_neg (fun hc => hx hc.1), zero_mul, mul_zero])]
      have hstep : ∀ (h : Fin 2) (z : P.Junk) (c : Fin 2),
          ∑ r' : TC.Dat k, ∑ h' : Fin 2, ∑ e' : LowEnv P k κ,
            ∑ d : TC.Dat k, ∑ h1 : Fin 2, ∑ z1 : P.Junk, ∑ c1 : Fin 2, ∑ r1 : TC.Dat k, ∑ h1' : Fin 2,
              ∑ e : LowEnv P k κ,
              star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, r', h'), e')) *
              ((if g = g ∧ d = a ∧ r' = j ∧ r1 = i ∧ h = h1 ∧ z = z1 ∧ c = c1 ∧ h' = h1' then
                ∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s) else 0) *
              ψ P S pA ηA pB ηB r true θ (((d, h1), z1), (c1, r1, h1'), e)) =
          ∑ h' : Fin 2, ∑ e' : LowEnv P k κ, ∑ e : LowEnv P k κ,
            (∏ s : Fin P.L, LAppExtractAux.slotEntry (P.pattern s) (Q s) (e' s) (e s)) *
              ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e) *
              star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')) := by
        intro h z c
        rw [Fintype.sum_eq_single j (fun r' hr' =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by rw [if_neg (fun hc => hr' hc.2.2.1), zero_mul, mul_zero])]
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [Fintype.sum_eq_single a (fun d hd =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [if_neg (fun hc => hd hc.2.1), zero_mul, mul_zero])]
        rw [Fintype.sum_eq_single h (fun h1 hh1 =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
          rw [if_neg (fun hc => hh1 hc.2.2.2.2.1.symm), zero_mul, mul_zero])]
        rw [Fintype.sum_eq_single z (fun z1 hz1 =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [if_neg (fun hc => hz1 hc.2.2.2.2.2.1.symm), zero_mul, mul_zero])]
        rw [Fintype.sum_eq_single c (fun c1 hc1 =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
          rw [if_neg (fun hc => hc1 hc.2.2.2.2.2.2.1.symm), zero_mul, mul_zero])]
        rw [Fintype.sum_eq_single i (fun r1 hr1 =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [if_neg (fun hc => hr1 hc.2.2.2.1), zero_mul, mul_zero])]
        rw [Fintype.sum_eq_single h' (fun h1' hh1' =>
          Finset.sum_eq_zero fun _ _ => by
          rw [if_neg (fun hc => hh1' hc.2.2.2.2.2.2.2.symm), zero_mul, mul_zero])]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [if_pos ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hcoll]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun h _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => (hstep h z c).symm)
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    exact hRHS_eq.symm

namespace LAppExtractAux

private theorem sum2_prod_mul {ι α β γ δ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (Qm : ι → α → β → ℂ) (e₁ : ι → δ → β → ℂ) (e₂ : ι → γ → α → ℂ)
    (ψ₁ : (ι → δ) → ℂ) (ψ₂ : (ι → γ) → ℂ) :
    ∑ l' : ι → α, ∑ l : ι → β,
      (∏ s, Qm s (l' s) (l s)) * (∑ b : ι → δ, (∏ s, e₁ s (b s) (l s)) * ψ₁ b) *
        star (∑ b' : ι → γ, (∏ s, e₂ s (b' s) (l' s)) * ψ₂ b') =
    ∑ b' : ι → γ, ∑ b : ι → δ,
      (∏ s, ∑ l' : α, ∑ l : β, star (e₂ s (b' s) l') * (Qm s l' l * e₁ s (b s) l)) *
        (ψ₁ b * star (ψ₂ b')) := by
  simp_rw [star_sum, star_mul', star_prod]
  have hexp : ∀ (l' : ι → α) (l : ι → β),
      (∏ s, Qm s (l' s) (l s)) * (∑ b : ι → δ, (∏ s, e₁ s (b s) (l s)) * ψ₁ b) *
        (∑ b' : ι → γ, (∏ s, star (e₂ s (b' s) (l' s))) * star (ψ₂ b')) =
      ∑ b : ι → δ, ∑ b' : ι → γ,
        (∏ s, star (e₂ s (b' s) (l' s)) * (Qm s (l' s) (l s) * e₁ s (b s) (l s))) *
          (ψ₁ b * star (ψ₂ b')) := fun l' l => by
    rw [Finset.mul_sum (a := ∏ s, Qm s (l' s) (l s)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  simp_rw [hexp]
  let T (l' : ι → α) (l : ι → β) (b : ι → δ) (b' : ι → γ) : ℂ :=
    (∏ s, star (e₂ s (b' s) (l' s)) * (Qm s (l' s) (l s) * e₁ s (b s) (l s))) *
      (ψ₁ b * star (ψ₂ b'))
  change ∑ l', ∑ l, ∑ b, ∑ b', T l' l b b' = _
  have hsw : ∑ l', ∑ l, ∑ b, ∑ b', T l' l b b' = ∑ b', ∑ b, ∑ l', ∑ l, T l' l b b' := by
    calc ∑ l', ∑ l, ∑ b, ∑ b', T l' l b b'
        = ∑ l', ∑ b, ∑ l, ∑ b', T l' l b b' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l', ∑ b, ∑ b', ∑ l, T l' l b b' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b, ∑ l', ∑ b', ∑ l, T l' l b b' := Finset.sum_comm
      _ = ∑ b, ∑ b', ∑ l', ∑ l, T l' l b b' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b', ∑ b, ∑ l', ∑ l, T l' l b b' := Finset.sum_comm
  rw [hsw]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only [T]
  simp_rw [← Finset.sum_mul]
  congr 1
  have h1 : ∀ l' : ι → α,
      ∑ l : ι → β, ∏ s, star (e₂ s (b' s) (l' s)) * (Qm s (l' s) (l s) * e₁ s (b s) (l s)) =
      ∏ s, ∑ l : β, star (e₂ s (b' s) (l' s)) * (Qm s (l' s) l * e₁ s (b s) l) :=
    fun l' => (Fintype.prod_sum fun s l =>
      star (e₂ s (b' s) (l' s)) * (Qm s (l' s) l * e₁ s (b s) l)).symm
  simp_rw [h1]
  exact (Fintype.prod_sum fun s l' => ∑ l : β,
    star (e₂ s (b' s) l') * (Qm s l' l * e₁ s (b s) l)).symm

end LAppExtractAux

/-- **Gram representation of `crossWith`** (`TCGramBox.gram_insertion`, `app:extract`): `crossWith`
depends on the environment vectors and insertions `Q s` solely through `gramWith (Q s)`. -/
theorem crossWith_eq_crossOfGrams (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    crossWith P S pA ηA pB ηB r (t, UV) Q =
      crossOfGrams P S pA pB r UV fun s =>
        (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).gramWith (Q s) := by
  ext p q
  simp only [crossWith, crossOfGrams, Matrix.of_apply]
  have hinner : ∀ (z : P.Junk) (c h h' : Fin 2),
      ∑ l' : Fin P.L → LC.Lab1 k κ, ∑ l : Fin P.L → LC.Lab1 k κ,
        (∏ s : Fin P.L, Q s (l' s) (l s)) *
          ψ P S pA ηA pB ηB r true (t, UV) (((p.1, h), z), (c, p.2, h'),
            fun s => some (slotLab P s (l s))) *
          star (ψ P S pA ηA pB ηB r false (t, UV) (((q.1, h), z), (c, q.2, h'),
            fun s => some (slotLab P s (l' s)))) =
      ∑ b' : Fin P.L → LC.Br1 k, ∑ b : Fin P.L → LC.Br1 k,
        (∏ s : Fin P.L, (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).gramWith (Q s) (b' s) (b s)) *
          (branchPsi P S pA pB r UV true b p.1 h z (c, p.2, h') *
            star (branchPsi P S pA pB r UV false b' q.1 h z (c, q.2, h'))) := by
    intro z c h h'
    simp_rw [LAppExtractAux.ψ_eq_sum_branchPsi]
    refine (LAppExtractAux.sum2_prod_mul Q
      (fun s b l => (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e b l)
      (fun s b' l' => (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).e b' l')
      (fun b => branchPsi P S pA pB r UV true b p.1 h z (c, p.2, h'))
      (fun b' => branchPsi P S pA pB r UV false b' q.1 h z (c, q.2, h'))).trans ?_
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [TC.EnvBox.gramWith_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [hinner]
  simp only [branchCross, Finset.mul_sum]
  let e : P.Junk × Fin 2 × Fin 2 × Fin 2 × (Fin P.L → LC.Br1 k) × (Fin P.L → LC.Br1 k) ≃
      (Fin P.L → LC.Br1 k) × (Fin P.L → LC.Br1 k) × P.Junk × Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun ⟨z, c, h, h', b', b⟩ => (b', b, z, c, h, h')
      invFun := fun ⟨b', b, z, c, h, h'⟩ => (z, c, h, h', b', b)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem crossWith_update_smul (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ)
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) (s : Fin P.L) (c : ℂ) (M : CMatrix (LC.Lab1 k κ)) :
    crossWith P S pA ηA pB ηB r θ (Function.update Q s (c • M)) =
      c • crossWith P S pA ηA pB ηB r θ (Function.update Q s M) := by
  ext p q
  simp only [crossWith, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c0 _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ =>
    Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul]
  have heq : ∏ s' ∈ Finset.univ.erase s, Function.update Q s (c • M) s' (l' s') (l s') =
      ∏ s' ∈ Finset.univ.erase s, Function.update Q s M s' (l' s') (l s') :=
    Finset.prod_congr rfl fun s' hs' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs'),
        Function.update_of_ne (Finset.ne_of_mem_erase hs')]
  rw [heq]; ring

theorem crossWith_update_sum {ι : Type*} (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (θ : LC.Theta1 k κ) (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) (s : Fin P.L) (u : Finset ι)
    (M : ι → CMatrix (LC.Lab1 k κ)) :
    crossWith P S pA ηA pB ηB r θ (Function.update Q s (∑ x ∈ u, M x)) =
      ∑ x ∈ u, crossWith P S pA ηA pB ηB r θ (Function.update Q s (M x)) := by
  ext p q
  simp only [crossWith, Matrix.sum_apply, Matrix.of_apply]
  have hterm : ∀ (l' l : Fin P.L → LC.Lab1 k κ),
      ∏ s' : Fin P.L, Function.update Q s (∑ x ∈ u, M x) s' (l' s') (l s') =
      ∑ x ∈ u, ∏ s' : Fin P.L, Function.update Q s (M x) s' (l' s') (l s') := by
    intro l' l
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self,
      Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun s' hs' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs'),
        Function.update_of_ne (Finset.ne_of_mem_erase hs')]
  simp_rw [hterm, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext z; arg 2; ext c0; arg 2; ext h; arg 2; ext h'; arg 2; ext l'; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext z; arg 2; ext c0; arg 2; ext h; arg 2; ext h'; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext z; arg 2; ext c0; arg 2; ext h; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext z; arg 2; ext c0; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext z; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end CrossWithLemmas

end BranchGram

/-! ### Protocol Gram polynomial `crossPoly` -/

section CrossPoly

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- Cross block as a polynomial in `HiddenVar k κ` for arbitrary polynomial slot Gram matrices. -/
def crossPolyOfGrams {κ : Type} (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (p q : TC.Dat k × TC.Dat k) : MvPolynomial (HiddenVar k κ) ℂ :=
  ∑ b' : Fin P.L → LC.Br1 k, ∑ b : Fin P.L → LC.Br1 k,
    (∏ s : Fin P.L, G s (b' s) (b s)) * MvPolynomial.C (branchCross P S pA pB r UV b' b p q)

/-- Cross block for a slot configuration `cfg : Fin P.L → SlotInsert k` as a polynomial in the
visible entries and conjugates of `(X̂, Ŷ, Ẑ)`. -/
def crossPoly {κ : Type} (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (cfg : Fin P.L → SlotInsert k)
    (p q : TC.Dat k × TC.Dat k) : MvPolynomial (HiddenVar k κ) ℂ :=
  crossPolyOfGrams P S pA pB r UV (fun s => slotGramPoly κ ηA ηB (P.pattern s) (cfg s)) p q

variable {κ : Type}

namespace LAppExtractAux

private theorem crossPolyOfGrams_update_add {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (s : Fin P.L) (M₁ M₂ : Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (p q : TC.Dat k × TC.Dat k) :
    crossPolyOfGrams P S pA pB r UV (Function.update G s (M₁ + M₂)) p q =
      crossPolyOfGrams P S pA pB r UV (Function.update G s M₁) p q +
        crossPolyOfGrams P S pA pB r UV (Function.update G s M₂) p q := by
  simp only [crossPolyOfGrams, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← add_mul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  simp only [Function.update_self, Matrix.add_apply]
  have heq : ∀ (M : Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ)),
      ∏ s' ∈ Finset.univ.erase s, Function.update G s M s' (b' s') (b s') =
        ∏ s' ∈ Finset.univ.erase s, G s' (b' s') (b s') := fun M =>
    Finset.prod_congr rfl fun s' hs' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs')]
  rw [heq, heq, heq, add_mul]

private theorem crossPolyOfGrams_update_zero {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (s : Fin P.L) (p q : TC.Dat k × TC.Dat k) :
    crossPolyOfGrams P S pA pB r UV (Function.update G s 0) p q = 0 := by
  refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b _ => ?_
  have h0 : ∏ s' : Fin P.L, Function.update G s 0 s' (b' s') (b s') = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) (by simp)
  rw [h0, zero_mul]

private theorem crossPolyOfGrams_update_smul {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (s : Fin P.L) (c : MvPolynomial (HiddenVar k κ) ℂ)
    (M : Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (p q : TC.Dat k × TC.Dat k) :
    crossPolyOfGrams P S pA pB r UV (Function.update G s (c • M)) p q =
      c * crossPolyOfGrams P S pA pB r UV (Function.update G s M) p q := by
  simp only [crossPolyOfGrams, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun s' hs' => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs'),
      Function.update_of_ne (Finset.ne_of_mem_erase hs')]

private theorem crossPolyOfGrams_update_sum {k D : ℕ} {κ ι : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (s : Fin P.L) (u : Finset ι)
    (M : ι → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (p q : TC.Dat k × TC.Dat k) :
    crossPolyOfGrams P S pA pB r UV (Function.update G s (∑ x ∈ u, M x)) p q =
      ∑ x ∈ u, crossPolyOfGrams P S pA pB r UV (Function.update G s (M x)) p q := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [crossPolyOfGrams_update_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, crossPolyOfGrams_update_add, ih]

private theorem pderiv_finset_prod {σ ι : Type*} [DecidableEq ι] (v : σ) (t : Finset ι)
    (f : ι → MvPolynomial σ ℂ) :
    MvPolynomial.pderiv v (∏ s ∈ t, f s) =
      ∑ s ∈ t, ∏ s' ∈ t, (if s' = s then MvPolynomial.pderiv v (f s') else f s') := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, Finset.sum_insert ha, ih,
      Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert ha, if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun s' hs' => ?_
      rw [if_neg (fun h => ha (by subst h; exact hs'))]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.prod_insert ha, if_neg (fun h => ha (by subst h; exact hs))]

private theorem crossPoly_split_subset {k D : ℕ} {κ : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (pA ηA pB ηB r : ℝ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (T : Finset (Fin P.L)) (hT : ∀ s ∈ T, cfg s = .full)
    (p q : TC.Dat k × TC.Dat k) :
    crossPoly (κ := κ) P S pA ηA pB ηB r UV cfg p q =
      ∑ A ∈ T.powerset,
        crossPoly P S pA ηA pB ηB r UV
          (fun s => if s ∈ T then (if s ∈ A then .active else .idle) else cfg s) p q := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        rw [ih fun s hs => hT s (Finset.mem_insert_of_mem hs)]
        refine Finset.sum_congr rfl fun A hA => ?_
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        let G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ) :=
          fun s => slotGramPoly κ ηA ηB (P.pattern s)
            (if s ∈ T then (if s ∈ A then .active else .idle) else cfg s)
        have hLHS : crossPoly (κ := κ) P S pA ηA pB ηB r UV
            (fun s => if s ∈ T then (if s ∈ A then .active else .idle) else cfg s) p q =
            crossPolyOfGrams P S pA pB r UV
              (Function.update G a (slotGramPoly κ ηA ηB (P.pattern a) .full)) p q := by
          unfold crossPoly
          congr 1; funext s
          by_cases hs : s = a
          · subst s; simp [ha, hT a (Finset.mem_insert_self a T)]
          · simp [G, hs]
        have hR1 : crossPoly (κ := κ) P S pA ηA pB ηB r UV
            (fun s => if s ∈ insert a T then (if s ∈ A then .active else .idle) else cfg s) p q =
            crossPolyOfGrams P S pA pB r UV
              (Function.update G a (slotGramPoly κ ηA ηB (P.pattern a) .idle)) p q := by
          unfold crossPoly
          congr 1; funext s
          by_cases hs : s = a
          · subst hs; simp [haA]
          · simp [G, hs]
        have hR2 : crossPoly (κ := κ) P S pA ηA pB ηB r UV
            (fun s => if s ∈ insert a T then (if s ∈ insert a A then .active else .idle) else cfg s) p q =
            crossPolyOfGrams P S pA pB r UV
              (Function.update G a (slotGramPoly κ ηA ηB (P.pattern a) .active)) p q := by
          unfold crossPoly
          congr 1; funext s
          by_cases hs : s = a
          · subst hs; simp
          · simp [G, hs]
        rw [hLHS, hR1, hR2, slotGramPoly_full_eq_active_add_idle,
          crossPolyOfGrams_update_add, add_comm]
      · intro A hA B hB hEq
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [haA, haB]
        · have := congrArg (fun s => x ∈ s) hEq
          simpa [hx] using this
    · rw [Finset.disjoint_left]
      intro A hA hmem
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))

private theorem continuous_branchPrefixOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (b : Fin P.L → LC.Br1 k) (m : ℕ) :
    Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
      branchPrefixOp P S pA pB r UV b m := by
  have hbranch : ∀ (isB : Bool) (br : LC.Br1 k),
      Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
        slotBranch S pA pB r UV isB br := by
    intro isB br
    have hget : ∀ (pairFn : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) → LC.Pair (TC.Dat k))
        (_ : Continuous pairFn) (h : Fin 2),
        Continuous fun UV => ((pairFn UV).get h : CMatrix (TC.Dat k)) :=
      fun _ hp h => continuous_subtype_val.comp ((LC.continuous_pair_get h).comp hp)
    have hcore : ∀ (Pm : Matrix TC.Path TC.Path ℂ) (Qm : Matrix (Fin 2) (Fin 2) ℂ)
        {A : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) → CMatrix (TC.Dat k)},
        Continuous A → Continuous fun UV => S.coreOp Pm Qm (A UV) := by
      intro Pm Qm A hA
      refine continuous_matrix fun x y => ?_
      rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨a0, rfl⟩
      · rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨b0, rfl⟩
        · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
          exact continuous_const.mul (continuous_const.mul (hA.matrix_elem ux uy))
        · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
          exact continuous_const
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
        exact continuous_const
    cases isB <;> cases br
    all_goals try exact continuous_const
    all_goals
      simp only [slotBranch, LC.box1]
      refine Continuous.smul continuous_const (continuous_finsetSum _ fun h _ => ?_)
      exact hcore _ _
        ((hget _ (by first | exact continuous_fst | exact continuous_snd) h).matrix_mul
          continuous_const)
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    by_cases hm : m < P.L
    · simp only [branchPrefixOp, dif_pos hm]
      refine (continuous_const.matrix_mul ?_).matrix_mul ih
      refine continuous_matrix fun p q => ?_
      simp only [Matrix.kroneckerMap_apply]
      exact ((hbranch (P.pattern ⟨m, hm⟩) (b ⟨m, hm⟩)).matrix_elem p.1 q.1).mul continuous_const
    · simp only [branchPrefixOp, dif_neg hm]
      exact ih

private theorem continuous_branchCross {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (pA pB r : ℝ)
    (b' b : Fin P.L → LC.Br1 k) (p q : TC.Dat k × TC.Dat k) :
    Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
      branchCross P S pA pB r UV b' b p q := by
  have hpsi : ∀ (π : Bool) (br : Fin P.L → LC.Br1 k) (d : TC.Dat k) (h : Fin 2)
      (z : P.Junk) (ref : LC.Ref k),
      Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
        branchPsi P S pA pB r UV π br d h z ref := by
    intro π br d h z ref
    unfold branchPsi
    refine continuous_finsetSum _ fun d' _ => ?_
    have hrot : Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
        star (((if π then UV.1 else UV.2).get h : CMatrix (TC.Dat k)) d' d) := by
      have hp : Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
          if π then UV.1 else UV.2 := by cases π <;> [exact continuous_snd; exact continuous_fst]
      exact ((continuous_subtype_val.comp ((LC.continuous_pair_get h).comp hp)).matrix_elem d' d).star
    have hk : Continuous fun UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) =>
        branchKraus P S pA pB r UV br z :=
      (continuous_const.matrix_mul (continuous_branchPrefixOp P S pA pB r br P.L)).matrix_mul
        continuous_const
    exact hrot.mul (continuous_finsetSum _ fun inp _ =>
      (hk.matrix_elem _ inp).mul continuous_const)
  unfold branchCross
  exact continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun h' _ =>
      (hpsi true b p.1 h z (c, p.2, h')).mul (hpsi false b' q.1 h z (c, q.2, h')).star

private theorem toLabOp_update_tagged {k : ℕ} {κ : Type} [DecidableEq κ] {L : ℕ}
    (cfg : Fin L → SlotInsert k) (s : Fin L) (M : CMatrix (TagLab k)) :
    (fun r' => (Function.update cfg s (.tagged M) r').toLabOp κ) =
      Function.update (fun r' => (cfg r').toLabOp κ) s (liftTagOp κ M) := by
  funext r'
  by_cases h : r' = s
  · subst h; simp [SlotInsert.toLabOp]
  · simp [Function.update_of_ne h]

end LAppExtractAux

/-- **Activation-string decomposition** (`unequal.tex` `[S4]`): expanding `full = active + idle`
at every `B` slot decomposes `crossPoly` over activation subsets `A ⊆ slotsB P`. -/
theorem crossPoly_full_eq_sum_act (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (p q : TC.Dat k × TC.Dat k) :
    crossPoly (κ := κ) P S pA ηA pB ηB r UV (fun _ => .full) p q =
      ∑ A ∈ (slotsB P).powerset, crossPoly P S pA ηA pB ηB r UV (actCfg P A) p q := by
  have h := LAppExtractAux.crossPoly_split_subset (κ := κ) P S pA ηA pB ηB r UV
    (fun _ => .full) (slotsB P) (fun _ _ => rfl) p q
  rw [h]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold crossPoly
  congr 1; funext s
  by_cases hs : P.pattern s = true <;> simp [actCfg, mem_slotSet, hs]

variable [DecidableEq κ]

theorem crossPoly_onlyVisibleVars (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (cfg : Fin P.L → SlotInsert k)
    (p q : TC.Dat k × TC.Dat k) :
    OnlyVisibleVars (crossPoly (κ := κ) P S pA ηA pB ηB r UV cfg p q) := by
  unfold crossPoly crossPolyOfGrams
  refine OnlyVisibleVars.sum fun b' _ => OnlyVisibleVars.sum fun b _ =>
    (OnlyVisibleVars.prod fun s _ => ?_).mul (onlyVisibleVars_C _)
  exact slotGramPoly_onlyVisibleVars ηA ηB (P.pattern s) (cfg s) (b' s) (b s)

variable [Fintype κ]

theorem eval_crossPolyOfGrams (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (t : TC.HiddenTriple (TC.Dat k) κ) (p q : TC.Dat k × TC.Dat k) :
    evalHidden t (crossPolyOfGrams P S pA pB r UV G p q) =
      crossOfGrams P S pA pB r UV (fun s => (G s).map (evalHidden t)) p q := by
  simp [crossPolyOfGrams, crossOfGrams]

theorem eval_crossPoly (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (p q : TC.Dat k × TC.Dat k) :
    evalHidden t (crossPoly P S pA ηA pB ηB r UV cfg p q) =
      crossWith P S pA ηA pB ηB r (t, UV) (fun s => (cfg s).toLabOp κ) p q := by
  rw [crossPoly, eval_crossPolyOfGrams, crossWith_eq_crossOfGrams]
  have h : (fun s => (slotGramPoly κ ηA ηB (P.pattern s) (cfg s)).map (evalHidden t)) =
      fun s => (slotBox S pA ηA pB ηB r (t, UV) (P.pattern s)).gramWith ((cfg s).toLabOp κ) :=
    funext fun s => eval_slotGramPoly S hηA hηB t UV (P.pattern s) (cfg s)
  rw [h]

theorem eval_crossPoly_full (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (p q : TC.Dat k × TC.Dat k) :
    evalHidden θ.1 (crossPoly P S pA ηA pB ηB r θ.2 (fun _ => .full) p q) =
      psiCross P S pA ηA pB ηB r θ p q := by
  rw [eval_crossPoly P S hηA hηB θ.1 θ.2, ← crossWith_one_eq_psiCross]; rfl

theorem crossPoly_avoidsRow (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (cfg : Fin P.L → SlotInsert k)
    (p q : TC.Dat k × TC.Dat k) (m : HiddenMat) (hr : κ) :
    (chartOf k κ m).AvoidsRow (Sum.inr hr) (crossPoly P S pA ηA pB ηB r UV cfg p q) :=
  (crossPoly_onlyVisibleVars P S pA ηA pB ηB r UV cfg p q).avoidsRow m hr

theorem crossPoly_rowOnlyLeading (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (cfg : Fin P.L → SlotInsert k)
    (p q : TC.Dat k × TC.Dat k) (m : HiddenMat) (a : TC.Dat k) :
    (chartOf k κ m).RowOnlyLeading a (crossPoly P S pA ηA pB ηB r UV cfg p q) :=
  (crossPoly_onlyVisibleVars P S pA ηA pB ηB r UV cfg p q).rowOnlyLeading m a

theorem continuous_eval_crossPoly (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (cfg : Fin P.L → SlotInsert k) (p q : TC.Dat k × TC.Dat k) :
    Continuous fun θ : LC.Theta1 k κ =>
      evalHidden θ.1 (crossPoly P S pA ηA pB ηB r θ.2 cfg p q) := by
  simp only [crossPoly, crossPolyOfGrams, evalHidden_sum, evalHidden_mul, evalHidden_C]
  refine continuous_finsetSum _ fun b' _ => continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_evalHidden _).comp continuous_fst).mul
    ((LAppExtractAux.continuous_branchCross P S pA pB r b' b p q).comp continuous_snd)

/-- Evaluated activation-string decomposition of `psiCross`. -/
theorem psiCross_eq_sum_act (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (p q : TC.Dat k × TC.Dat k) :
    psiCross P S pA ηA pB ηB r θ p q =
      ∑ A ∈ (slotsB P).powerset,
        crossWith P S pA ηA pB ηB r θ (fun s => (actCfg (k := k) P A s).toLabOp κ) p q := by
  rw [← eval_crossPoly_full P S hηA hηB θ p q, crossPoly_full_eq_sum_act, evalHidden_sum]
  exact Finset.sum_congr rfl fun A _ => eval_crossPoly P S hηA hηB θ.1 θ.2 (actCfg P A) p q

end CrossPoly

/-! ### Partial derivatives: one change (`[L4]`) -/

section PDeriv

variable {k D : ℕ} {κ : Type} [DecidableEq κ]
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

namespace LAppExtractAux

private theorem pderiv_sum_prod_mul_C {σ ι α : Type*} [DecidableEq σ] [DecidableEq ι]
    [Fintype ι] [Fintype α] (vv : σ) (c : α → α → ℂ) (f : α → α → ι → MvPolynomial σ ℂ) :
    MvPolynomial.pderiv vv (∑ b' : α, ∑ b : α, (∏ s : ι, f b' b s) * MvPolynomial.C (c b' b)) =
      ∑ s : ι, ∑ b' : α, ∑ b : α,
        (∏ s' : ι, if s' = s then MvPolynomial.pderiv vv (f b' b s') else f b' b s') *
          MvPolynomial.C (c b' b) := by
  rw [map_sum]
  have h1 : ∀ b' b : α,
      MvPolynomial.pderiv vv ((∏ s : ι, f b' b s) * MvPolynomial.C (c b' b)) =
        ∑ s : ι, (∏ s' : ι, if s' = s then MvPolynomial.pderiv vv (f b' b s') else f b' b s') *
          MvPolynomial.C (c b' b) := fun b' b => by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      pderiv_finset_prod vv Finset.univ (f b' b), Finset.sum_mul]
  simp_rw [map_sum, h1]
  calc ∑ b' : α, ∑ b : α, ∑ s : ι, _
      = ∑ b' : α, ∑ s : ι, ∑ b : α, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s : ι, ∑ b' : α, ∑ b : α, _ := Finset.sum_comm

end LAppExtractAux

/-- Product rule over channel slots for `crossPolyOfGrams`. -/
theorem pderiv_crossPolyOfGrams (S : TC.Sectors k D) (pA pB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (G : Fin P.L → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ))
    (v : HiddenVar k κ) (p q : TC.Dat k × TC.Dat k) :
    MvPolynomial.pderiv v (crossPolyOfGrams P S pA pB r UV G p q) =
      ∑ s : Fin P.L,
        crossPolyOfGrams P S pA pB r UV
          (Function.update G s ((G s).map (MvPolynomial.pderiv v))) p q := by
  rw [crossPolyOfGrams, LAppExtractAux.pderiv_sum_prod_mul_C v
    (fun b' b => branchCross P S pA pB r UV b' b p q)
    (fun b' b s => G s (b' s) (b s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [crossPolyOfGrams]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun s' _ => ?_
  by_cases hs' : s' = s
  · rw [if_pos hs', hs', Function.update_self, Matrix.map_apply]
  · rw [if_neg hs', Function.update_of_ne hs']

/-- **Exact polynomial `[L4]` for `X` (`∂_{X_{al}}`)**: selects an open `A` slot `s`, inserts
`h_A conj(Z_{uv}) |P:l,v⟩⟨C:u,a|_s`, and closes slot `s`. -/
theorem pderiv_X_crossPoly (S : TC.Sectors k D) (pA : ℝ) {ηA : ℝ} (hηA : ηA ≠ 1)
    (pB ηB r : ℝ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (a l : TC.Dat k) (p q : TC.Dat k × TC.Dat k) :
    MvPolynomial.pderiv (varEntX (κ := κ) a l)
        (crossPoly P S pA ηA pB ηB r UV cfg p q) =
      ∑ s ∈ slotsA P,
        if (cfg s).isOpen then
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            MvPolynomial.C (changeScale ηA : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v) *
              crossPoly P S pA ηA pB ηB r UV
                (Function.update cfg s (.tagged (fwdTagMat l v u a))) p q
        else 0 := by
  rw [crossPoly, pderiv_crossPolyOfGrams]
  have hslot : ∀ s : Fin P.L,
      crossPolyOfGrams P S pA pB r UV
        (Function.update (fun s' => slotGramPoly κ ηA ηB (P.pattern s') (cfg s')) s
          ((slotGramPoly κ ηA ηB (P.pattern s) (cfg s)).map (MvPolynomial.pderiv (varEntX a l))))
        p q =
      if P.pattern s = false then
        if (cfg s).isOpen then
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            MvPolynomial.C (changeScale ηA : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v) *
              crossPoly P S pA ηA pB ηB r UV
                (Function.update cfg s (.tagged (fwdTagMat l v u a))) p q
        else 0
      else 0 := by
    intro s
    rw [pderiv_X_slotGramPoly hηA ηB (P.pattern s) (cfg s) a l]
    cases hp : P.pattern s
    · simp only [Bool.not_false, true_and, ↓reduceIte]
      split_ifs with ho
      · rw [LAppExtractAux.crossPolyOfGrams_update_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [LAppExtractAux.crossPolyOfGrams_update_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [LAppExtractAux.crossPolyOfGrams_update_smul]
        congr 2; funext s'
        by_cases hs' : s' = s
        · rw [hs', Function.update_self, Function.update_self, hp]
        · rw [Function.update_of_ne hs', Function.update_of_ne hs']
      · exact LAppExtractAux.crossPolyOfGrams_update_zero P S pA pB r UV _ s p q
    · simp [LAppExtractAux.crossPolyOfGrams_update_zero]
  simp_rw [hslot]
  rw [← Finset.sum_filter]; rfl

/-- **Exact polynomial `[L4]` for `Y` (`∂_{Y_{gi}}`)**: selects an open `B` slot `t`, inserts
`h_B conj(Z_{uv}) |P:i,u⟩⟨C:v,g|_t`, and closes slot `t`. -/
theorem pderiv_Y_crossPoly (S : TC.Sectors k D) (pA ηA pB : ℝ) {ηB : ℝ} (hηB : ηB ≠ 1)
    (r : ℝ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (g i : TC.Dat k) (p q : TC.Dat k × TC.Dat k) :
    MvPolynomial.pderiv (varEntY (κ := κ) g i)
        (crossPoly P S pA ηA pB ηB r UV cfg p q) =
      ∑ t ∈ slotsB P,
        if (cfg t).isOpen then
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v) *
              crossPoly P S pA ηA pB ηB r UV
                (Function.update cfg t (.tagged (fwdTagMat i u v g))) p q
        else 0 := by
  rw [crossPoly, pderiv_crossPolyOfGrams]
  have hslot : ∀ t : Fin P.L,
      crossPolyOfGrams P S pA pB r UV
        (Function.update (fun s' => slotGramPoly κ ηA ηB (P.pattern s') (cfg s')) t
          ((slotGramPoly κ ηA ηB (P.pattern t) (cfg t)).map (MvPolynomial.pderiv (varEntY g i))))
        p q =
      if P.pattern t = true then
        if (cfg t).isOpen then
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v) *
              crossPoly P S pA ηA pB ηB r UV
                (Function.update cfg t (.tagged (fwdTagMat i u v g))) p q
        else 0
      else 0 := by
    intro t
    rw [pderiv_Y_slotGramPoly ηA hηB (P.pattern t) (cfg t) g i]
    cases hp : P.pattern t
    · simp [LAppExtractAux.crossPolyOfGrams_update_zero]
    · simp only [true_and, ↓reduceIte]
      split_ifs with ho
      · rw [LAppExtractAux.crossPolyOfGrams_update_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [LAppExtractAux.crossPolyOfGrams_update_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [LAppExtractAux.crossPolyOfGrams_update_smul]
        congr 2; funext s'
        by_cases hs' : s' = t
        · rw [hs', Function.update_self, Function.update_self, hp]
        · rw [Function.update_of_ne hs', Function.update_of_ne hs']
      · exact LAppExtractAux.crossPolyOfGrams_update_zero P S pA pB r UV _ t p q
  simp_rw [hslot]
  rw [← Finset.sum_filter]; rfl

/-- **Exact polynomial `[L4]` for `Z` (`∂_{Z_{uv}}`, reverse change)**: selects an open `A` slot
(inserting `h_A conj(X_{aj}) |C:u,a⟩⟨P:j,v|`) or an open `B` slot (inserting
`h_B conj(Y_{gi}) |C:v,g⟩⟨P:i,u|`), closing the selected slot. -/
theorem pderiv_Z_crossPoly (S : TC.Sectors k D) (pA : ℝ) {ηA : ℝ} (hηA : ηA ≠ 1)
    (pB : ℝ) {ηB : ℝ} (hηB : ηB ≠ 1) (r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (u v : TC.Dat k) (p q : TC.Dat k × TC.Dat k) :
    MvPolynomial.pderiv (varEntZ (κ := κ) u v)
        (crossPoly P S pA ηA pB ηB r UV cfg p q) =
      (∑ s ∈ slotsA P,
        if (cfg s).isOpen then
          ∑ a : TC.Dat k, ∑ j : TC.Dat k,
            MvPolynomial.C (changeScale ηA : ℂ) * MvPolynomial.X (varCnjX (κ := κ) a j) *
              crossPoly P S pA ηA pB ηB r UV
                (Function.update cfg s (.tagged (revTagMat u a j v))) p q
        else 0) +
      (∑ t ∈ slotsB P,
        if (cfg t).isOpen then
          ∑ g : TC.Dat k, ∑ i : TC.Dat k,
            MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjY (κ := κ) g i) *
              crossPoly P S pA ηA pB ηB r UV
                (Function.update cfg t (.tagged (revTagMat v g i u))) p q
        else 0) := by
  rw [crossPoly, pderiv_crossPolyOfGrams,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin P.L => P.pattern s = false)]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hp : P.pattern s = false := mem_slotSet.mp hs
    rw [pderiv_Z_slotGramPoly hηA hηB (P.pattern s) (cfg s) u v, hp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with ho
    · rw [LAppExtractAux.crossPolyOfGrams_update_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [LAppExtractAux.crossPolyOfGrams_update_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LAppExtractAux.crossPolyOfGrams_update_smul]
      congr 2; funext s'
      by_cases hs' : s' = s
      · rw [hs', Function.update_self, Function.update_self, hp]
      · rw [Function.update_of_ne hs', Function.update_of_ne hs']
    · exact LAppExtractAux.crossPolyOfGrams_update_zero P S pA pB r UV _ s p q
  · have hB : Finset.univ.filter (fun s : Fin P.L => ¬ P.pattern s = false) = slotsB P :=
      Finset.filter_congr fun s _ => by cases P.pattern s <;> simp
    rw [hB]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hp : P.pattern t = true := mem_slotSet.mp ht
    rw [pderiv_Z_slotGramPoly hηA hηB (P.pattern t) (cfg t) u v, hp]
    simp only [↓reduceIte]
    split_ifs with ho
    · rw [LAppExtractAux.crossPolyOfGrams_update_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [LAppExtractAux.crossPolyOfGrams_update_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LAppExtractAux.crossPolyOfGrams_update_smul]
      congr 2; funext s'
      by_cases hs' : s' = t
      · rw [hs', Function.update_self, Function.update_self, hp]
      · rw [Function.update_of_ne hs', Function.update_of_ne hs']
    · exact LAppExtractAux.crossPolyOfGrams_update_zero P S pA pB r UV _ t p q

variable [Fintype κ]

/-- **Plan `pderiv_X`** (`[L4]`): differentiating `crossPoly` in `X_{al}` inserts
`changeLabOp κ ηA Z false a l` at one open `A` slot. -/
theorem pderiv_X (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (a l : TC.Dat k) (p q : TC.Dat k × TC.Dat k) :
    evalHidden t (MvPolynomial.pderiv (varEntX a l)
        (crossPoly P S pA ηA pB ηB r UV cfg p q)) =
      ∑ s ∈ slotsA P,
        if (cfg s).isOpen then
          crossWith P S pA ηA pB ηB r (t, UV)
            (Function.update (fun r' => (cfg r').toLabOp κ) s
              (changeLabOp κ ηA (TC.block t.2.2) false a l)) p q
        else 0 := by
  have hηA_cc : ηA ∈ Set.Icc (0 : ℝ) 1 := ⟨hηA.1, hηA.2.le⟩
  rw [pderiv_X_crossPoly P S pA hηA.2.ne pB ηB r UV cfg a l p q, evalHidden_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [changeLabOp, crossWith_update_smul, crossWith_update_sum]
    simp only [evalHidden_sum, evalHidden_mul, evalHidden_C, evalHidden_X, hiddenVal_varCnj,
      Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Bool.false_eq_true, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [crossWith_update_sum, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [crossWith_update_smul, Matrix.smul_apply, smul_eq_mul,
      eval_crossPoly P S hηA_cc hηB t UV, LAppExtractAux.toLabOp_update_tagged]
    change (changeScale ηA : ℂ) * star (TC.block t.2.2 u v) * _ = _
    ring
  · simp

/-- **Plan `pderiv_Y`** (`[L4]`): differentiating `crossPoly` in `Y_{gi}` inserts
`changeLabOp κ ηB Z true g i` at one open `B` slot. -/
theorem pderiv_Y (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (g i : TC.Dat k) (p q : TC.Dat k × TC.Dat k) :
    evalHidden t (MvPolynomial.pderiv (varEntY g i)
        (crossPoly P S pA ηA pB ηB r UV cfg p q)) =
      ∑ s ∈ slotsB P,
        if (cfg s).isOpen then
          crossWith P S pA ηA pB ηB r (t, UV)
            (Function.update (fun r' => (cfg r').toLabOp κ) s
              (changeLabOp κ ηB (TC.block t.2.2) true g i)) p q
        else 0 := by
  have hηB_cc : ηB ∈ Set.Icc (0 : ℝ) 1 := ⟨hηB.1, hηB.2.le⟩
  rw [pderiv_Y_crossPoly P S pA ηA pB hηB.2.ne r UV cfg g i p q, evalHidden_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [changeLabOp, crossWith_update_smul, crossWith_update_sum]
    simp only [evalHidden_sum, evalHidden_mul, evalHidden_C, evalHidden_X, hiddenVal_varCnj,
      Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [crossWith_update_sum, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [crossWith_update_smul, Matrix.smul_apply, smul_eq_mul,
      eval_crossPoly P S hηA hηB_cc t UV, LAppExtractAux.toLabOp_update_tagged]
    change (changeScale ηB : ℂ) * star (TC.block t.2.2 u v) * _ = _
    ring
  · simp

/-- **Plan `pderiv_Z_reverse`** (`[L4]`): differentiating `crossPoly` in `Z_{uv}` inserts
`revChangeLabOp` at one open `A` or `B` slot. -/
theorem pderiv_Z_reverse (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (cfg : Fin P.L → SlotInsert k) (u v : TC.Dat k) (p q : TC.Dat k × TC.Dat k) :
    evalHidden t (MvPolynomial.pderiv (varEntZ u v)
        (crossPoly P S pA ηA pB ηB r UV cfg p q)) =
      (∑ s ∈ slotsA P,
        if (cfg s).isOpen then
          crossWith P S pA ηA pB ηB r (t, UV)
            (Function.update (fun r' => (cfg r').toLabOp κ) s
              (revChangeLabOp κ ηA (TC.block t.1) false u v)) p q
        else 0) +
      (∑ s ∈ slotsB P,
        if (cfg s).isOpen then
          crossWith P S pA ηA pB ηB r (t, UV)
            (Function.update (fun r' => (cfg r').toLabOp κ) s
              (revChangeLabOp κ ηB (TC.block t.2.1) true u v)) p q
        else 0) := by
  have hηA_cc : ηA ∈ Set.Icc (0 : ℝ) 1 := ⟨hηA.1, hηA.2.le⟩
  have hηB_cc : ηB ∈ Set.Icc (0 : ℝ) 1 := ⟨hηB.1, hηB.2.le⟩
  rw [pderiv_Z_crossPoly P S pA hηA.2.ne pB hηB.2.ne r UV cfg u v p q,
    evalHidden_add, evalHidden_sum, evalHidden_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [revChangeLabOp, crossWith_update_smul, crossWith_update_sum]
      simp only [evalHidden_sum, evalHidden_mul, evalHidden_C, evalHidden_X, hiddenVal_varCnj,
        Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Bool.false_eq_true, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [crossWith_update_sum, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [crossWith_update_smul, Matrix.smul_apply, smul_eq_mul,
        eval_crossPoly P S hηA_cc hηB_cc t UV, LAppExtractAux.toLabOp_update_tagged]
      change (changeScale ηA : ℂ) * star (TC.block t.1 a j) * _ = _
      ring
    · simp
  · refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [revChangeLabOp, crossWith_update_smul, crossWith_update_sum]
      simp only [evalHidden_sum, evalHidden_mul, evalHidden_C, evalHidden_X, hiddenVal_varCnj,
        Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [crossWith_update_sum, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [crossWith_update_smul, Matrix.smul_apply, smul_eq_mul,
        eval_crossPoly P S hηA_cc hηB_cc t UV, LAppExtractAux.toLabOp_update_tagged]
      change (changeScale ηB : ℂ) * star (TC.block t.2.1 g i) * _ = _
      ring
    · simp

/-- `pderiv_X` on the unmodified cross block in `PsiCfg` inner-product form with `changeOp`. -/
theorem pderiv_X_full (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (a l a' i' g' j' : TC.Dat k) :
    evalHidden θ.1 (MvPolynomial.pderiv (varEntX a l)
        (crossPoly P S pA ηA pB ηB r θ.2 (fun _ => .full) (a', i') (g', j'))) =
      ∑ s ∈ slotsA P,
        star (ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
          (((psiRegs P k κ).op1 .out (Matrix.single g' a' 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j' i' 1) *
            changeOp P ηA θ.Z s false a l) *ᵥ
            ψ P S pA ηA pB ηB r true θ) := by
  rw [pderiv_X P S hηA hηB θ.1 θ.2 (fun _ => .full) a l (a', i') (g', j')]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [SlotInsert.isOpen, ↓reduceIte, SlotInsert.toLabOp, crossWith_eq_inner]
  congr 1
  conv_lhs => rw [← Matrix.mulVec_mulVec]
  conv_rhs => rw [changeOp, ← Matrix.mulVec_mulVec]
  congr 1
  conv_rhs => rw [← envProdOp_one_mulVec_ψ P S pA ηA pB ηB r true θ, Matrix.mulVec_mulVec,
    slotEnvOp_mul_envProdOp]
  simp [LC.Theta1.Z]

end PDeriv

/-! ### Shortest-sequence pair bridge (`[L5]`, `eq:shortest`) -/

section ShortestBridge

namespace LAppExtractAux

private theorem slotEntry_mask_diag {k : ℕ} {κ : Type} [DecidableEq κ] (b : Bool)
    {Q : CMatrix (LC.Lab1 k κ)} (hQ : Q = 1 ∨ Q = LC.activeProj ∨ Q = LC.idleProj)
    (o' o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    slotEntry b Q o' o = if o' = o then slotEntry b Q o o else 0 := by
  rcases hQ with rfl | rfl | rfl
  · cases b <;> cases o' <;> cases o <;> simp [slotEntry]
    · rename_i x y; cases x <;> cases y <;> simp [Matrix.one_apply]
    · rename_i x y; cases x <;> cases y <;> simp [Matrix.one_apply]
  · cases b <;> cases o' <;> cases o <;> simp [slotEntry, LC.activeProj, LC.idleProj]
    · rename_i x y; cases x with
      | inl l' => cases y with
        | inl l =>
          by_cases h : l' = l
          · subst h; simp
          · simp [h,
              show ¬ (LC.Lab1.idle = l' ∧ LC.Lab1.idle = l) from fun ⟨h1, h2⟩ => h (h1.symm.trans h2)]
        | inr l => simp
      | inr l' => cases y <;> simp
    · rename_i x y; cases x with
      | inl l' => cases y <;> simp
      | inr l' => cases y with
        | inl l => simp
        | inr l =>
          by_cases h : l' = l
          · subst h; simp
          · simp [h,
              show ¬ (LC.Lab1.idle = l' ∧ LC.Lab1.idle = l) from fun ⟨h1, h2⟩ => h (h1.symm.trans h2)]
  · cases b <;> cases o' <;> cases o <;> simp [slotEntry, LC.idleProj]
    · rename_i x y; cases x with
      | inl l' => cases y with
        | inl l =>
          by_cases h : l' = l
          · subst h; simp
          · simp [h,
              show ¬ (LC.Lab1.idle = l' ∧ LC.Lab1.idle = l) from fun ⟨h1, h2⟩ => h (h1.symm.trans h2)]
        | inr l => simp
      | inr l' => cases y <;> simp
    · rename_i x y; cases x with
      | inl l' => cases y <;> simp
      | inr l' => cases y with
        | inl l => simp
        | inr l =>
          by_cases h : l' = l
          · subst h; simp
          · simp [h,
              show ¬ (LC.Lab1.idle = l' ∧ LC.Lab1.idle = l) from fun ⟨h1, h2⟩ => h (h1.symm.trans h2)]

private theorem slotEntry_mask_idem {k : ℕ} {κ : Type} [DecidableEq κ] (b : Bool)
    {Q : CMatrix (LC.Lab1 k κ)} (hQ : Q = 1 ∨ Q = LC.activeProj ∨ Q = LC.idleProj)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    star (slotEntry b Q o o) * slotEntry b Q o o = slotEntry b Q o o := by
  rcases hQ with rfl | rfl | rfl
  · cases b <;> cases o <;> simp [slotEntry]
    · rename_i x; cases x <;> simp
    · rename_i x; cases x <;> simp
  · cases b <;> cases o <;> simp [slotEntry, LC.activeProj, LC.idleProj]
    · rename_i x; cases x with
      | inl l => simp [Matrix.single_apply]; split_ifs <;> simp
      | inr l => simp
    · rename_i x; cases x with
      | inl l => simp
      | inr l => simp [Matrix.single_apply]; split_ifs <;> simp
  · cases b <;> cases o <;> simp [slotEntry, LC.idleProj]
    · rename_i x; cases x with
      | inl l => by_cases hl : l = .idle <;> simp [Matrix.single_apply, hl]
      | inr l => simp
    · rename_i x; cases x with
      | inl l => simp
      | inr l => by_cases hl : l = .idle <;> simp [Matrix.single_apply, hl]

private theorem slotEntry_mask_tag_one {k D : ℕ} {κ : Type} [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    {Q : CMatrix (LC.Lab1 k κ)} (hQ : Q = 1 ∨ Q = LC.activeProj)
    (tl : TagLab k) :
    slotEntry (P.pattern s) Q (some (slotLab P s (tl.toLab1 κ)))
      (some (slotLab P s (tl.toLab1 κ))) = 1 := by
  rw [slotEntry_slotLab]
  rcases hQ with rfl | rfl
  · simp
  · cases tl <;> simp [LC.activeProj, LC.idleProj, TagLab.toLab1]

private theorem envProdOp_mask_mulVec {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ))
    (hQ : ∀ r' : Fin P.L, Q r' = 1 ∨ Q r' = LC.activeProj ∨ Q r' = LC.idleProj)
    (v : PsiCfg P k κ → ℂ) (ω : PsiCfg P k κ) :
    (envProdOp P Q *ᵥ v) ω =
      (∏ r' : Fin P.L, slotEntry (P.pattern r') (Q r') (ω.2.2 r') (ω.2.2 r')) * v ω := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ω]
  · change (if ω.1 = ω.1 ∧ ω.2.1 = ω.2.1 then
        ∏ r' : Fin P.L, slotEntry (P.pattern r') (Q r') (ω.2.2 r') (ω.2.2 r') else 0) * v ω = _
    simp
  · intro ω' _ hne
    have h0 : envProdOp P Q ω ω' = 0 := by
      change (if ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 then
          ∏ r' : Fin P.L, slotEntry (P.pattern r') (Q r') (ω.2.2 r') (ω'.2.2 r') else 0) = 0
      split_ifs with h12
      · have hne_e : ω.2.2 ≠ ω'.2.2 := fun he => hne (Prod.ext h12.1.symm (Prod.ext h12.2.symm he.symm))
        have ⟨r', hr'⟩ : ∃ r', ω.2.2 r' ≠ ω'.2.2 r' := by
          by_contra hall; push Not at hall; exact hne_e (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ r') ?_
        rw [slotEntry_mask_diag (P.pattern r') (hQ r'), if_neg hr']
      · rfl
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ ω) h

private theorem lens_op_mulVec_of_get {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V]
    [DecidableEq V] {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (A : CMatrix V) (v : Ω → ℂ)
    {ω : Ω} {u : V} (hu : ℓ.get ω = some u) :
    (ℓ.op A *ᵥ v) ω = ∑ u' : V, A u u' * v (ℓ.set ω u') := by
  have h := TC.Lens.op_mul_apply_of_get hℓ (A := A) (M := Matrix.of fun ω' _ => v ω')
    (a := ω) (a'' := ω) hu
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

private theorem star_op1_ref_op1_Oreg_mulVec_tag {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {s t : Fin P.L}
    {DX DZ : CMatrix (TC.Dat k)} (hDX : DX.IsHermitian) (hDZ : DZ.IsHermitian)
    (v : PsiCfg P k κ → ℂ) (g : TC.Dat k) (h : Fin 2) (z : P.Junk) (c h' : Fin 2)
    (l v_in : TC.Dat k) (env : LowEnv P k κ) (lt : LC.Lab1 k κ) :
    let e := Function.update (Function.update env t (some (slotLab P t lt)))
      s (some (slotLab P s (.tagP l v_in)))
    star (((psiRegs P k κ).op1 .ref DX *ᵥ ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ v))
      (((g, h), z), (c, l, h'), e)) =
      ∑ j : TC.Dat k, ∑ v' : TC.Dat k,
        DX j l * DZ v' v_in *
          star (v (((g, h), z), (c, j, h'),
            Function.update (Function.update env t (some (slotLab P t lt)))
              s (some (slotLab P s (.tagP l v'))))) := by
  intro e
  have href : ((psiRegs P k κ).op1 .ref DX *ᵥ ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ v))
      (((g, h), z), (c, l, h'), e) =
      ∑ j : TC.Dat k, DX l j * ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ v)
        (((g, h), z), (c, j, h'), e) := by
    rw [TC.Regs.op1, lens_op_mulVec_of_get ((psiRegs P k κ).lawful .ref) DX _ (u := l) rfl]
    rfl
  have hout : ∀ j : TC.Dat k,
      ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ v) (((g, h), z), (c, j, h'), e) =
      ∑ v' : TC.Dat k, DZ v_in v' * v (((g, h), z), (c, j, h'),
        Function.update (Function.update env t (some (slotLab P t lt)))
          s (some (slotLab P s (.tagP l v')))) := by
    intro j
    have hg : ((psiRegs P k κ).lens (Oreg s)).get (((g, h), z), (c, j, h'), e) = some v_in := by
      cases hs : P.pattern s <;> simp [psiRegs, e, slotLab, hs, TC.HasData.outField,
        LC.Lab1.outLens, TC.Lens.sum]
    rw [TC.Regs.op1, lens_op_mulVec_of_get ((psiRegs P k κ).lawful (Oreg s)) DZ _ hg]
    refine Finset.sum_congr rfl fun v' _ => ?_
    congr 2
    cases hs : P.pattern s <;>
      simp [psiRegs, e, slotLab, hs, TC.HasData.outField, LC.Lab1.outLens, TC.Lens.sum,
        Function.update_idem]
  rw [href]
  simp_rw [hout, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v' _ => ?_
  have h1 : star (DX l j) = DX j l := by
    have := congrFun (congrFun hDX j) l
    simpa [Matrix.conjTranspose_apply] using this
  have h2 : star (DZ v_in v') = DZ v' v_in := by
    have := congrFun (congrFun hDZ v') v_in
    simpa [Matrix.conjTranspose_apply] using this
  rw [h1, h2]
  ring

private theorem op1_ref_mulVec_apply {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (DY : CMatrix (TC.Dat k))
    (v : PsiCfg P k κ → ℂ) (a : TC.Dat k) (h : Fin 2) (z : P.Junk) (c h' : Fin 2)
    (i' : TC.Dat k) (env : LowEnv P k κ) :
    ((psiRegs P k κ).op1 .ref DY *ᵥ v) (((a, h), z), (c, i', h'), env) =
      ∑ i : TC.Dat k, DY i' i * v (((a, h), z), (c, i, h'), env) := by
  rw [TC.Regs.op1, lens_op_mulVec_of_get ((psiRegs P k κ).lawful .ref) DY _ (u := i') rfl]
  rfl

private theorem sum_cross_pair_bij {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ))
    (hQ : ∀ r' : Fin P.L, Q r' = 1 ∨ Q r' = LC.activeProj ∨ Q r' = LC.idleProj)
    {s t : Fin P.L} (hst : s ≠ t) (ls' ls lt' lt : TagLab k)
    (f : LowEnv P k κ → LowEnv P k κ → ℂ)
    (hf : ∀ e' e, ((¬ ∀ r', ∃ l, e' r' = some (slotLab P r' l)) ∨
        (¬ ∀ r', ∃ l, e r' = some (slotLab P r' l))) → f e' e = 0) :
    ∑ l' : Fin P.L → LC.Lab1 k κ, ∑ l : Fin P.L → LC.Lab1 k κ,
      (∏ r' : Fin P.L,
        Function.update (Function.update Q s (liftTagOp κ (Matrix.single ls' ls 1)))
          t (liftTagOp κ (Matrix.single lt' lt 1)) r' (l' r') (l r')) *
      f (fun r' => some (slotLab P r' (l' r'))) (fun r' => some (slotLab P r' (l r'))) =
    ∑ env : LowEnv P k κ,
      if env s = none ∧ env t = none then
        (∏ r' ∈ (Finset.univ.erase s).erase t,
          slotEntry (P.pattern r') (Q r') (env r') (env r')) *
        f (Function.update (Function.update env t (some (slotLab P t (lt'.toLab1 κ))))
            s (some (slotLab P s (ls'.toLab1 κ))))
          (Function.update (Function.update env s (some (slotLab P s (ls.toLab1 κ))))
            t (some (slotLab P t (lt.toLab1 κ))))
      else 0 := by
  let Q' := Function.update (Function.update Q s (liftTagOp κ (Matrix.single ls' ls 1)))
    t (liftTagOp κ (Matrix.single lt' lt 1))
  let gL (p : (Fin P.L → LC.Lab1 k κ) × (Fin P.L → LC.Lab1 k κ)) : ℂ :=
    (∏ r' : Fin P.L, Q' r' (p.1 r') (p.2 r')) *
      f (fun r' => some (slotLab P r' (p.1 r'))) (fun r' => some (slotLab P r' (p.2 r')))
  let gR (env : LowEnv P k κ) : ℂ :=
    if env s = none ∧ env t = none then
      (∏ r' ∈ (Finset.univ.erase s).erase t,
        slotEntry (P.pattern r') (Q r') (env r') (env r')) *
      f (Function.update (Function.update env t (some (slotLab P t (lt'.toLab1 κ))))
          s (some (slotLab P s (ls'.toLab1 κ))))
        (Function.update (Function.update env s (some (slotLab P s (ls.toLab1 κ))))
          t (some (slotLab P t (lt.toLab1 κ))))
    else 0
  have hlift : ∀ (a b : TagLab k) (x y : LC.Lab1 k κ),
      liftTagOp κ (Matrix.single a b 1) x y =
        if a.toLab1 κ = x ∧ b.toLab1 κ = y then 1 else 0 := by
    intro a b x y
    unfold liftTagOp
    rw [Matrix.of_apply]
    cases hx : TagLab.ofLab1? x <;> cases hy : TagLab.ofLab1? y
    · have : ¬ (a.toLab1 κ = x ∧ b.toLab1 κ = y) := fun ⟨h1, _⟩ => by
        rw [← h1, TagLab.ofLab1?_toLab1] at hx; cases hx
      simp [this]
    · have : ¬ (a.toLab1 κ = x ∧ b.toLab1 κ = y) := fun ⟨h1, _⟩ => by
        rw [← h1, TagLab.ofLab1?_toLab1] at hx; cases hx
      simp [this]
    · have : ¬ (a.toLab1 κ = x ∧ b.toLab1 κ = y) := fun ⟨_, h2⟩ => by
        rw [← h2, TagLab.ofLab1?_toLab1] at hy; cases hy
      simp [this]
    · rename_i tx ty
      have htx : tx.toLab1 κ = x := by cases x <;> simp [TagLab.ofLab1?] at hx <;> subst hx <;> rfl
      have hty : ty.toLab1 κ = y := by cases y <;> simp [TagLab.ofLab1?] at hy <;> subst hy <;> rfl
      rw [← htx, ← hty]
      have hinj : Function.Injective (TagLab.toLab1 (k := k) κ) := fun u v h => by
        simpa using congrArg TagLab.ofLab1? h
      simp [Matrix.single_apply, hinj.eq_iff]
  have hQ'_s : ∀ x y, Q' s x y = if ls'.toLab1 κ = x ∧ ls.toLab1 κ = y then 1 else 0 := by
    intro x y; simp [Q', Function.update_of_ne hst, hlift]
  have hQ'_t : ∀ x y, Q' t x y = if lt'.toLab1 κ = x ∧ lt.toLab1 κ = y then 1 else 0 := by
    intro x y; simp [Q', hlift]
  have hQ'_ne : ∀ r', r' ≠ s → r' ≠ t → ∀ x y, Q' r' x y =
      if x = y then slotEntry (P.pattern r') (Q r') (some (slotLab P r' y)) (some (slotLab P r' y)) else 0 := by
    intro r' hs' ht' x y
    simp only [Q', Function.update_of_ne ht', Function.update_of_ne hs']
    rw [← slotEntry_slotLab P r' (Q r') x y, slotEntry_mask_diag (P.pattern r') (hQ r')]
    exact if_congr (by simp [(slotLab_injective P r').eq_iff]) rfl rfl
  let SL := Finset.univ.filter fun p : (Fin P.L → LC.Lab1 k κ) × (Fin P.L → LC.Lab1 k κ) =>
    p.1 s = ls'.toLab1 κ ∧ p.2 s = ls.toLab1 κ ∧ p.1 t = lt'.toLab1 κ ∧ p.2 t = lt.toLab1 κ ∧
      ∀ r', r' ≠ s → r' ≠ t → p.1 r' = p.2 r'
  let SR := Finset.univ.filter fun env : LowEnv P k κ =>
    env s = none ∧ env t = none ∧ ∀ r', r' ≠ s → r' ≠ t → ∃ l, env r' = some (slotLab P r' l)
  let extract (env : LowEnv P k κ) (r' : Fin P.L) : LC.Lab1 k κ :=
    match P.pattern r', env r' with
    | false, some (.inl l) => l
    | true, some (.inr l) => l
    | _, _ => .idle
  have hslotLab_extr : ∀ (env : LowEnv P k κ) (r' : Fin P.L),
      (∃ l, env r' = some (slotLab P r' l)) → some (slotLab P r' (extract env r')) = env r' := by
    rintro env r' ⟨l, hl⟩
    cases hp : P.pattern r' <;> simp [extract, slotLab, hp, hl]
  have hL_eq : ∑ l' : Fin P.L → LC.Lab1 k κ, ∑ l : Fin P.L → LC.Lab1 k κ, gL (l', l) =
      ∑ p ∈ SL, gL p := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    dsimp only [gL]
    have h0 : ∏ r' : Fin P.L, Q' r' (p.1 r') (p.2 r') = 0 := by
      by_contra hne
      apply hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
      · have hs0 := Finset.prod_ne_zero_iff.mp hne s (Finset.mem_univ s)
        rw [hQ'_s] at hs0; split_ifs at hs0 with h; exact h.1.symm; exact absurd rfl hs0
      · have hs0 := Finset.prod_ne_zero_iff.mp hne s (Finset.mem_univ s)
        rw [hQ'_s] at hs0; split_ifs at hs0 with h; exact h.2.symm; exact absurd rfl hs0
      · have ht0 := Finset.prod_ne_zero_iff.mp hne t (Finset.mem_univ t)
        rw [hQ'_t] at ht0; split_ifs at ht0 with h; exact h.1.symm; exact absurd rfl ht0
      · have ht0 := Finset.prod_ne_zero_iff.mp hne t (Finset.mem_univ t)
        rw [hQ'_t] at ht0; split_ifs at ht0 with h; exact h.2.symm; exact absurd rfl ht0
      · intro r' hs' ht'
        have hr0 := Finset.prod_ne_zero_iff.mp hne r' (Finset.mem_univ r')
        rw [hQ'_ne r' hs' ht'] at hr0; split_ifs at hr0 with h; exact h; exact absurd rfl hr0
    rw [h0, zero_mul]
  have hR_eq : ∑ env : LowEnv P k κ, gR env = ∑ env ∈ SR, gR env := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun env _ henv => ?_
    dsimp only [gR]
    split_ifs with hst_none
    · have hbad : ¬ ∀ r', r' ≠ s → r' ≠ t → ∃ l, env r' = some (slotLab P r' l) := fun hall =>
        henv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst_none.1, hst_none.2, hall⟩)
      push Not at hbad
      obtain ⟨r', hs', ht', hno⟩ := hbad
      have hf0 : f (Function.update (Function.update env t (some (slotLab P t (lt'.toLab1 κ))))
            s (some (slotLab P s (ls'.toLab1 κ))))
          (Function.update (Function.update env s (some (slotLab P s (ls.toLab1 κ))))
            t (some (slotLab P t (lt.toLab1 κ)))) = 0 :=
        hf _ _ (Or.inl fun hall => by
          obtain ⟨l, hl⟩ := hall r'
          rw [Function.update_of_ne hs', Function.update_of_ne ht'] at hl
          exact hno l hl)
      rw [hf0, mul_zero]
    · rfl
  change ∑ l', ∑ l, gL (l', l) = ∑ env, gR env
  rw [hL_eq, hR_eq]
  refine Finset.sum_nbij'
    (fun p => Function.update (Function.update (fun r' => some (slotLab P r' (p.2 r'))) s none) t none)
    (fun env =>
      (fun r' => if r' = s then ls'.toLab1 κ else if r' = t then lt'.toLab1 κ else extract env r',
       fun r' => if r' = s then ls.toLab1 κ else if r' = t then lt.toLab1 κ else extract env r'))
    ?_ ?_ ?_ ?_ ?_
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update_of_ne hst], by simp, ?_⟩
    intro r' hs' ht'
    exact ⟨p.2 r', by simp [Function.update_of_ne ht', Function.update_of_ne hs']⟩
  · intro env _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp,
      by simp [hst.symm], by simp [hst.symm], ?_⟩
    intro r' hs' ht'; simp [hs', ht']
  · intro p hp
    obtain ⟨_, h1s, h2s, h1t, h2t, hrest⟩ := Finset.mem_filter.mp hp
    apply Prod.ext
    · funext r'
      by_cases hs' : r' = s
      · subst hs'; simp [h1s]
      · by_cases ht' : r' = t
        · subst ht'; simp [hst.symm, h1t]
        · simp only [hs', ht', ↓reduceIte, hrest r' hs' ht']
          cases hpat : P.pattern r' <;>
            simp [extract, Function.update_of_ne ht', Function.update_of_ne hs', slotLab, hpat]
    · funext r'
      by_cases hs' : r' = s
      · subst hs'; simp [h2s]
      · by_cases ht' : r' = t
        · subst ht'; simp [hst.symm, h2t]
        · simp only [hs', ht', ↓reduceIte]
          cases hpat : P.pattern r' <;>
            simp [extract, Function.update_of_ne ht', Function.update_of_ne hs', slotLab, hpat]
  · intro env henv
    obtain ⟨_, hns, hnt, hrest⟩ := Finset.mem_filter.mp henv
    funext r'
    by_cases hs' : r' = s
    · subst hs'; simp [Function.update_of_ne hst, hns]
    · by_cases ht' : r' = t
      · subst ht'; simp [hnt]
      · simp only [Function.update_of_ne ht', Function.update_of_ne hs', hs', ht', ↓reduceIte]
        exact hslotLab_extr env r' (hrest r' hs' ht')
  · intro p hp
    obtain ⟨_, h1s, h2s, h1t, h2t, hrest⟩ := Finset.mem_filter.mp hp
    dsimp only [gL, gR]
    rw [if_pos ⟨by simp [Function.update_of_ne hst], by simp⟩]
    congr 1
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase (Finset.univ.erase s) _ (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩)]
      rw [hQ'_s, if_pos ⟨h1s.symm, h2s.symm⟩, one_mul,
        hQ'_t, if_pos ⟨h1t.symm, h2t.symm⟩, one_mul]
      refine Finset.prod_congr rfl fun r' hr' => ?_
      have ht' : r' ≠ t := Finset.ne_of_mem_erase hr'
      have hs' : r' ≠ s := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr')
      rw [hQ'_ne r' hs' ht', if_pos (hrest r' hs' ht'),
        Function.update_of_ne ht', Function.update_of_ne hs']
    · congr 1
      · funext r'
        by_cases hs' : r' = s
        · subst hs'; simp [h1s]
        · by_cases ht' : r' = t
          · subst ht'; simp [hst.symm, h1t]
          · simp [Function.update_of_ne hs', Function.update_of_ne ht', hrest r' hs' ht']
      · funext r'
        by_cases ht' : r' = t
        · subst ht'; simp [h2t]
        · by_cases hs' : r' = s
          · subst hs'; simp [hst, h2s]
          · simp [Function.update_of_ne ht', Function.update_of_ne hs']

private theorem sum5_mul_sum4 {α : Type*} [Fintype α] (m' : ℂ) (A B C : α → α → ℂ)
    (Ψ₁ : α → α → α → α → ℂ) (Ψ₂ : α → α → α → α → α → ℂ) :
    (∑ g, ∑ v', ∑ l, ∑ j, ∑ v, A j l * B v v' * star (m' * Ψ₂ g j v' l v)) *
      (∑ a, ∑ u, ∑ i', ∑ i, C i' i * (m' * Ψ₁ a i u i')) =
    (star m' * m') *
      ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i',
        A j l * B v v' * C i' i * (Ψ₁ a i u i' * star (Ψ₂ g j v' l v)) := by
  have hL : (∑ g, ∑ v', ∑ l, ∑ j, ∑ v, A j l * B v v' * star (m' * Ψ₂ g j v' l v)) =
      star m' * ∑ g, ∑ v', ∑ l, ∑ j, ∑ v, A j l * B v v' * star (Ψ₂ g j v' l v) := by
    simp_rw [star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hR : (∑ a, ∑ u, ∑ i', ∑ i, C i' i * (m' * Ψ₁ a i u i')) =
      m' * ∑ a, ∑ u, ∑ i', ∑ i, C i' i * Ψ₁ a i u i' := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hF1 : (∑ g, ∑ v', ∑ l, ∑ j, ∑ v, A j l * B v v' * star (Ψ₂ g j v' l v)) =
      ∑ g, ∑ j, ∑ l, ∑ v, ∑ v', A j l * B v v' * star (Ψ₂ g j v' l v) :=
    Finset.sum_congr rfl fun g _ => by
      calc ∑ v', ∑ l, ∑ j, ∑ v, A j l * B v v' * star (Ψ₂ g j v' l v)
          = ∑ v', ∑ j, ∑ l, ∑ v, A j l * B v v' * star (Ψ₂ g j v' l v) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ v', ∑ l, ∑ v, A j l * B v v' * star (Ψ₂ g j v' l v) := Finset.sum_comm
        _ = ∑ j, ∑ l, ∑ v', ∑ v, A j l * B v v' * star (Ψ₂ g j v' l v) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ l, ∑ v, ∑ v', A j l * B v v' * star (Ψ₂ g j v' l v) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hF2 : (∑ a, ∑ u, ∑ i', ∑ i, C i' i * Ψ₁ a i u i') =
      ∑ a, ∑ i, ∑ u, ∑ i', C i' i * Ψ₁ a i u i' :=
    Finset.sum_congr rfl fun a _ => by
      calc ∑ u, ∑ i', ∑ i, C i' i * Ψ₁ a i u i'
          = ∑ u, ∑ i, ∑ i', C i' i * Ψ₁ a i u i' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ u, ∑ i', C i' i * Ψ₁ a i u i' := Finset.sum_comm
  rw [hL, hR, hF1, hF2]
  calc (star m' * ∑ g, ∑ j, ∑ l, ∑ v, ∑ v', A j l * B v v' * star (Ψ₂ g j v' l v)) *
        (m' * ∑ a, ∑ i, ∑ u, ∑ i', C i' i * Ψ₁ a i u i')
      = (star m' * m') *
        ((∑ g, ∑ j, ∑ l, ∑ v, ∑ v', A j l * B v v' * star (Ψ₂ g j v' l v)) *
          (∑ a, ∑ i, ∑ u, ∑ i', C i' i * Ψ₁ a i u i')) := by ring
    _ = (star m' * m') *
        ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i',
          A j l * B v v' * C i' i * (Ψ₁ a i u i' * star (Ψ₂ g j v' l v)) := by
        congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

private theorem sum9_if_mul {α : Type*} [Fintype α] (Q' : Prop) [Decidable Q'] (c0 : ℂ)
    (F H : α → α → α → α → α → α → α → α → α → ℂ) :
    (∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i',
      F a i g j l u v v' i' * if Q' then c0 * H a i g j l u v v' i' else 0) =
    if Q' then
      c0 * ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i',
        F a i g j l u v v' i' * H a i g j l u v v' i'
    else 0 := by
  by_cases hQ' : Q'
  · rw [if_pos hQ']
    simp only [if_pos hQ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · rw [if_neg hQ']
    simp only [if_neg hQ', mul_zero, Finset.sum_const_zero]

private theorem push_sum5 {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype ζ] (F : α → β → γ → δ → ε → ζ → ℂ) :
    (∑ x : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, ∑ f : ζ, F x b c d e f) =
      ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, ∑ f : ζ, ∑ x : α, F x b c d e f := by
  calc ∑ x, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F x b c d e f
      = ∑ b, ∑ x, ∑ c, ∑ d, ∑ e, ∑ f, F x b c d e f := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ x, ∑ d, ∑ e, ∑ f, F x b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ x, ∑ e, ∑ f, F x b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ x, ∑ f, F x b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ x, F x b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem push9_sum5 {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype ζ]
    (G : α → α → α → α → α → α → α → α → α → β → γ → δ → ε → ζ → ℂ) :
    (∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i',
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, G a i g j l u v v' i' b c d e f) =
    (∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
      ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f) := by
  calc _ = ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v',
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a, ∑ i, ∑ g, ∑ j, ∑ l,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ u, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a, ∑ i, ∑ g, ∑ j,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a, ∑ i, ∑ g,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a, ∑ i,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = ∑ a,
            ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ i, ∑ g, ∑ j, ∑ l, ∑ u, ∑ v, ∑ v', ∑ i', G a i g j l u v v' i' b c d e f :=
          Finset.sum_congr rfl fun _ _ => push_sum5 _
    _ = _ := push_sum5 _

end LAppExtractAux

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- **Unified shortest-sequence pair bridge (`[L5]`, eq. `(eq:shortest)`)**: for `s ∈ slotsA P`,
`t ∈ slotsB P`, Hermitian `DX, DZ`, arbitrary `DY`, and any diagonal slot mask `Q` (`1`,
`activeProj` or `idleProj` per slot, active/full at `s` and `t`), contracting the `(fwdA, revB)`
cross block equals `n^3 ⟨Γ_{ts} (D_X)_R (D_Z)_{O_s} M ψ_first, Γ_{st} (D_Y)_R M ψ_second⟩`
with `M = envProdOp P Q`. -/
theorem shortest_pair_mask_eq_inner_Γ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ)
    {s t : Fin P.L} (hs : s ∈ slotsA P) (ht : t ∈ slotsB P)
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ))
    (hQ : ∀ r' : Fin P.L, Q r' = 1 ∨ Q r' = LC.activeProj ∨ Q r' = LC.idleProj)
    (hQs : Q s = 1 ∨ Q s = LC.activeProj) (hQt : Q t = 1 ∨ Q t = LC.activeProj)
    {DX DZ : CMatrix (TC.Dat k)} (hDX : DX.IsHermitian) (hDZ : DZ.IsHermitian)
    (DY : CMatrix (TC.Dat k)) :
    ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
      ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
        DX j l * DZ v v' * DY i' i *
          crossWith P S pA ηA pB ηB r θ
            (Function.update (Function.update Q s (liftTagOp κ (fwdTagMat l v u a)))
              t (liftTagOp κ (revTagMat v' g i' u)))
            (a, i) (g, j) =
      ((2 ^ k : ℂ) ^ 3) *
        star (Γ P k κ t s *ᵥ ((psiRegs P k κ).op1 .ref DX *ᵥ
            ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ
              (envProdOp P Q *ᵥ ψ P S pA ηA pB ηB r false θ)))) ⬝ᵥ
          (Γ P k κ s t *ᵥ ((psiRegs P k κ).op1 .ref DY *ᵥ
            (envProdOp P Q *ᵥ ψ P S pA ηA pB ηB r true θ))) := by
  have hst : s ≠ t := ne_of_mem_slotSet_ne (by decide) hs ht
  have hcancel : (2 ^ k : ℂ) ^ 3 * ((2 ^ k : ℂ)⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero k two_ne_zero), one_pow]
  rw [inner_Γ_swap P hst, ← mul_assoc, hcancel, one_mul]
  have hmask_pair : ∀ (env : LowEnv P k κ) (tl1 tl2 : TagLab k),
      env s = none → env t = none →
      (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r')
          (Function.update (Function.update env t (some (slotLab P t (tl2.toLab1 κ))))
            s (some (slotLab P s (tl1.toLab1 κ))) r')
          (Function.update (Function.update env t (some (slotLab P t (tl2.toLab1 κ))))
            s (some (slotLab P s (tl1.toLab1 κ))) r')) =
      ∏ r' ∈ (Finset.univ.erase s).erase t,
        LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r') := by
    intro env tl1 tl2 _ _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase (Finset.univ.erase s) _ (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩)]
    simp only [Function.update_self, Function.update_of_ne hst.symm,
      LAppExtractAux.slotEntry_mask_tag_one P s hQs tl1,
      LAppExtractAux.slotEntry_mask_tag_one P t hQt tl2, one_mul]
    exact Finset.prod_congr rfl fun r' hr' => by
      have ht' : r' ≠ t := Finset.ne_of_mem_erase hr'
      have hs' : r' ≠ s := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr')
      simp [Function.update_of_ne hs', Function.update_of_ne ht']
  have hmask_pair' : ∀ (env : LowEnv P k κ) (tl1 tl2 : TagLab k),
      env s = none → env t = none →
      (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r')
          (Function.update (Function.update env s (some (slotLab P s (tl1.toLab1 κ))))
            t (some (slotLab P t (tl2.toLab1 κ))) r')
          (Function.update (Function.update env s (some (slotLab P s (tl1.toLab1 κ))))
            t (some (slotLab P t (tl2.toLab1 κ))) r')) =
      ∏ r' ∈ (Finset.univ.erase s).erase t,
        LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r') := by
    intro env tl1 tl2 hns hnt
    have hcomm : Function.update (Function.update env s (some (slotLab P s (tl1.toLab1 κ))))
          t (some (slotLab P t (tl2.toLab1 κ))) =
        Function.update (Function.update env t (some (slotLab P t (tl2.toLab1 κ))))
          s (some (slotLab P s (tl1.toLab1 κ))) := Function.update_comm hst _ _ _
    rw [hcomm]
    exact hmask_pair env tl1 tl2 hns hnt
  have hmask_sq : ∀ (env : LowEnv P k κ),
      star (∏ r' ∈ (Finset.univ.erase s).erase t,
          LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r')) *
        (∏ r' ∈ (Finset.univ.erase s).erase t,
          LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r')) =
      ∏ r' ∈ (Finset.univ.erase s).erase t,
        LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r') := by
    intro env
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r' _ =>
      LAppExtractAux.slotEntry_mask_idem (P.pattern r') (hQ r') (env r')
  -- Expand LHS via sum_cross_pair_bij
  have hLHS : ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
          DX j l * DZ v v' * DY i' i *
            crossWith P S pA ηA pB ηB r θ
              (Function.update (Function.update Q s (liftTagOp κ (fwdTagMat l v u a)))
                t (liftTagOp κ (revTagMat v' g i' u)))
              (a, i) (g, j) =
      ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, ∑ env : LowEnv P k κ,
        if env s = none ∧ env t = none then
          (∏ r' ∈ (Finset.univ.erase s).erase t,
            LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r')) *
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
            ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
              DX j l * DZ v v' * DY i' i *
                (ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'),
                    Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
                      t (some (slotLab P t (.tagP i' u)))) *
                  star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'),
                    Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
                      s (some (slotLab P s (.tagP l v))))))
        else 0 := by
    have hswap : ∀ (a i g j l u v v' i' : TC.Dat k),
        crossWith P S pA ηA pB ηB r θ
          (Function.update (Function.update Q s (liftTagOp κ (fwdTagMat l v u a)))
            t (liftTagOp κ (revTagMat v' g i' u)))
          (a, i) (g, j) =
        ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, ∑ env : LowEnv P k κ,
          if env s = none ∧ env t = none then
            (∏ r' ∈ (Finset.univ.erase s).erase t,
              LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r')) *
            (ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'),
                Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
                  t (some (slotLab P t (.tagP i' u)))) *
              star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'),
                Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
                  s (some (slotLab P s (.tagP l v))))))
          else 0 := by
      intro a i g j l u v v' i'
      rw [crossWith, Matrix.of_apply]
      have hreorder : ∀ (F : P.Junk → Fin 2 → Fin 2 → Fin 2 → ℂ),
          ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2, F z c h h' =
            ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, F z c h h' := by
        intro F
        conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hreorder]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h' _ => ?_
      have hbij := LAppExtractAux.sum_cross_pair_bij P Q hQ hst
        (.tagP l v) (.tagC u a) (.tagC v' g) (.tagP i' u)
        (fun e' e =>
          ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'), e) *
            star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'), e')))
        (fun e' e hor => by
          dsimp only
          rcases hor with h0 | h0
          · rw [LAppExtractAux.ψ_eq_zero_of_not_slotLab P S pA ηA pB ηB r false θ h0]; simp
          · rw [LAppExtractAux.ψ_eq_zero_of_not_slotLab P S pA ηA pB ηB r true θ h0]; simp)
      simpa only [fwdTagMat, revTagMat, mul_assoc, TagLab.toLab1] using hbij
    have hmul_sum5 : ∀ (c : ℂ) (F : Fin 2 → P.Junk → Fin 2 → Fin 2 → LowEnv P k κ → ℂ),
        c * (∑ h, ∑ z, ∑ c', ∑ h', ∑ env, F h z c' h' env) =
          ∑ h, ∑ z, ∑ c', ∑ h', ∑ env, c * F h z c' h' env := fun c F => by
      simp only [Finset.mul_sum]
    have hswap9 :
        ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
            DX j l * DZ v v' * DY i' i *
              crossWith P S pA ηA pB ηB r θ
                (Function.update (Function.update Q s (liftTagOp κ (fwdTagMat l v u a)))
                  t (liftTagOp κ (revTagMat v' g i' u)))
                (a, i) (g, j) =
        ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
            ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, ∑ env : LowEnv P k κ,
              DX j l * DZ v v' * DY i' i *
                if env s = none ∧ env t = none then
                  (∏ r' ∈ (Finset.univ.erase s).erase t,
                    LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r')) *
                  (ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'),
                      Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
                        t (some (slotLab P t (.tagP i' u)))) *
                    star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'),
                      Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
                        s (some (slotLab P s (.tagP l v))))))
                else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ =>
        Finset.sum_congr rfl fun i' _ => by rw [hswap, hmul_sum5]
    rw [hswap9]
    -- Move the 5 outer sums (h, z, c, h', env) past the 9 data sums
    rw [LAppExtractAux.push9_sum5]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h' _ =>
      Finset.sum_congr rfl fun env _ => ?_
    exact LAppExtractAux.sum9_if_mul (env s = none ∧ env t = none)
      (∏ r' ∈ (Finset.univ.erase s).erase t,
        LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r'))
      (fun _ i _ j l _ v v' i' => DX j l * DZ v v' * DY i' i)
      (fun a i g j l u v v' i' =>
        ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'),
            Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
              t (some (slotLab P t (.tagP i' u)))) *
          star (ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'),
            Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
              s (some (slotLab P s (.tagP l v))))))
  rw [hLHS]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h' _ =>
    Finset.sum_congr rfl fun env _ => ?_
  split_ifs with hst_none
  · -- Expand RHS at fixed (h, z, c, h', env)
    have hmask_PC : ∀ (l v v' g : TC.Dat k),
        (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r')
            (Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
              s (some (slotLab P s (.tagP l v))) r')
            (Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
              s (some (slotLab P s (.tagP l v))) r')) =
        ∏ r' ∈ (Finset.univ.erase s).erase t,
          LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r') :=
      fun l v v' g => hmask_pair env (.tagP l v) (.tagC v' g) hst_none.1 hst_none.2
    have hmask_CP : ∀ (u a i' u' : TC.Dat k),
        (∏ r' : Fin P.L, LAppExtractAux.slotEntry (P.pattern r') (Q r')
            (Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
              t (some (slotLab P t (.tagP i' u'))) r')
            (Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
              t (some (slotLab P t (.tagP i' u'))) r')) =
        ∏ r' ∈ (Finset.univ.erase s).erase t,
          LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r') :=
      fun u a i' u' => hmask_pair' env (.tagC u a) (.tagP i' u') hst_none.1 hst_none.2
    simp_rw [LAppExtractAux.star_op1_ref_op1_Oreg_mulVec_tag P hDX hDZ,
      LAppExtractAux.op1_ref_mulVec_apply,
      LAppExtractAux.envProdOp_mask_mulVec P Q hQ]
    simp_rw [hmask_PC, hmask_CP]
    let m : ℂ := ∏ r' ∈ (Finset.univ.erase s).erase t,
      LAppExtractAux.slotEntry (P.pattern r') (Q r') (env r') (env r')
    rw [LAppExtractAux.sum5_mul_sum4 m DX DZ DY
      (fun a i u i' => ψ P S pA ηA pB ηB r true θ (((a, h), z), (c, i, h'),
        Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
          t (some (slotLab P t (.tagP i' u)))))
      (fun g j v' l v => ψ P S pA ηA pB ηB r false θ (((g, h), z), (c, j, h'),
        Function.update (Function.update env t (some (slotLab P t (.tagC v' g))))
          s (some (slotLab P s (.tagP l v))))), hmask_sq env]
  · rfl

/-- Shortest-sequence pair bridge (`[L5]`, eq. `(eq:shortest)`) for the full cross block. -/
theorem shortest_pair_eq_inner_Γ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ)
    {s t : Fin P.L} (hs : s ∈ slotsA P) (ht : t ∈ slotsB P)
    {DX DZ : CMatrix (TC.Dat k)} (hDX : DX.IsHermitian) (hDZ : DZ.IsHermitian)
    (DY : CMatrix (TC.Dat k)) :
    ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
      ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
        DX j l * DZ v v' * DY i' i *
          crossWith P S pA ηA pB ηB r θ
            (Function.update
              (Function.update (fun _ => (1 : CMatrix (LC.Lab1 k κ)))
                s (liftTagOp κ (fwdTagMat l v u a)))
              t (liftTagOp κ (revTagMat v' g i' u)))
            (a, i) (g, j) =
      ((2 ^ k : ℂ) ^ 3) *
        star (Γ P k κ t s *ᵥ ((psiRegs P k κ).op1 .ref DX *ᵥ
            ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ ψ P S pA ηA pB ηB r false θ))) ⬝ᵥ
          (Γ P k κ s t *ᵥ ((psiRegs P k κ).op1 .ref DY *ᵥ ψ P S pA ηA pB ηB r true θ)) := by
  simpa only [envProdOp_one_mulVec_ψ] using
    shortest_pair_mask_eq_inner_Γ P S pA ηA pB ηB r θ hs ht (fun _ => 1)
      (fun _ => Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hDX hDZ DY

/-- Activation-string conditioned shortest-sequence pair bridge (`unequal.tex` `[S4]`). -/
theorem shortest_pair_act_eq_inner_Γ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ)
    (A : Finset (Fin P.L)) {s t : Fin P.L} (hs : s ∈ slotsA P) (ht : t ∈ slotsB P) (htA : t ∈ A)
    {DX DZ : CMatrix (TC.Dat k)} (hDX : DX.IsHermitian) (hDZ : DZ.IsHermitian)
    (DY : CMatrix (TC.Dat k)) :
    ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
      ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
        DX j l * DZ v v' * DY i' i *
          crossWith P S pA ηA pB ηB r θ
            (Function.update
              (Function.update (fun r' => (actCfg (k := k) P A r').toLabOp κ)
                s (liftTagOp κ (fwdTagMat l v u a)))
              t (liftTagOp κ (revTagMat v' g i' u)))
            (a, i) (g, j) =
      ((2 ^ k : ℂ) ^ 3) *
        star (Γ P k κ t s *ᵥ ((psiRegs P k κ).op1 .ref DX *ᵥ
            ((psiRegs P k κ).op1 (Oreg s) DZ *ᵥ
              (actProj P k κ A *ᵥ ψ P S pA ηA pB ηB r false θ)))) ⬝ᵥ
          (Γ P k κ s t *ᵥ ((psiRegs P k κ).op1 .ref DY *ᵥ
            (actProj P k κ A *ᵥ ψ P S pA ηA pB ηB r true θ))) := by
  unfold actProj
  refine shortest_pair_mask_eq_inner_Γ P S pA ηA pB ηB r θ hs ht
    (fun r' => (actCfg (k := k) P A r').toLabOp κ) ?_ ?_ ?_ hDX hDZ DY
  · intro r'
    dsimp only [actCfg]
    split_ifs <;> simp [SlotInsert.toLabOp]
  · left; simp [actCfg, mem_slotSet.mp hs, SlotInsert.toLabOp]
  · right; simp [actCfg, mem_slotSet.mp ht, htA, SlotInsert.toLabOp]

end ShortestBridge

end

end Indefinite.LApp
