import Indefinite.LAppHaarIBP
import Indefinite.LAppTestsLow

/-!
# Low-range extraction, part A: hidden-triple Haar charts, IBP and single-slot Gram polynomials
(`LAppExtractA`)

First, self-contained part of the Tier C module `LAppExtract` (row `LAppExtract` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  This file holds the protocol-independent layer (hidden-matrix
polynomial variables, Haar charts, `[L3]` integration by parts, tagged labels, `SlotInsert`, and
the single-slot Gram polynomial `slotGramPoly` with its evaluation and partial derivatives).
Consumers (`LAppSequences`, ...) import `Indefinite.LAppExtract`, which imports and re-exports this
file.

**Paper.**  Appendix C (`sections/locations.tex`), subsection "From a matrix entry to a pair of
calls" (`app:extract`):
* Eq. `(eq:haaribp)`: for `M̂ ∈ {X̂, Ŷ, Ẑ}` on `U(n + r_h)` with visible block `M` and an unused
  hidden row `k`, `𝔼 conj(M_{aj}) g = ∑_{l ≤ n} 𝔼 conj(M̂_{kj}) M̂_{kl} ∂_{M_{al}} g`, averaged
  over unused hidden rows at each step.
* Between paths, the environment-state overlaps are `η_A X_{aj} conj(Z_{uv})` at `A` and
  `η_B Y_{gi} conj(Z_{uv})` at `B`; within each path the environment states are orthonormal.
  Differentiating `X_{al}` replaces an open `A`-slot Gram matrix by
  `h_A ∑_{u,v} conj(Z_{uv}) |P:l,v⟩⟨C:u,a|` (`h_A = η_A / (1 - η_A)`), and similarly for `Y` and
  (reverse) for `Z`.

**Plan.**  Tier C outline Part 5.7 (row `LAppExtract`: imports `LAppTestsLow`,
`LAppHaarIBP`, `TCGramBox`; consumer `LAppSequences`), Part 3.2 (split rule), Part 6 X12;
lower-bound appendix outline §1.B `[L3]`–`[L4]`, §2.B `[L3]`–`[L4]`, and §5.3 entries `LAppExtract`
(`ibp_X`, `changeOp`, `pderiv_X`, `pderiv_Y`, `pderiv_Z_reverse`) and `LAppSequences`.

## Contents

* **Hidden-matrix variables & evaluation:** `HiddenMat` (`X | Y | Z`), `HiddenVar k κ`,
  `varEnt`, `varCnj`, visible shorthands `varEntX/Y/Z`, `varCnjX/Y/Z`, `rowFactorPoly` (matching
  `LAppRowWeights.defectRow`), `pderiv_visible_rowFactorPoly`, `OnlyVisibleVars`, `hiddenMatOf`,
  `hiddenVal`, `evalHidden`.
* **Haar charts & `[L3]` integration by parts:** `chartX`, `chartY`, `chartZ`, `chartOf`,
  `OnlyVisibleVars.avoidsRow`, `OnlyVisibleVars.rowOnlyLeading`, `rowFactorPoly_avoidsRow`,
  `rowFactorPoly_rowOnlyLeading`, parametric `ibp_mat` / `ibp_mat_poly` / `ibp_mat_avg_rows` /
  `ibp_mat_defect` / `ibp_mat_mu1` (and specializations `ibp_X`, `ibp_Y`, `ibp_Z`,
  `integral_mu1_eq_iterated`).
* **Tagged labels, `SlotInsert` and single-slot Gram polynomials:** `TagLab k`, `liftTagOp`,
  `fwdTagMat`, `revTagMat`, `SlotInsert k` (`full | active | idle | tagged M`), `changeScale`,
  `changeLabOp`, `revChangeLabOp`, `slotBox`, `openGramPoly`, `taggedGramPoly`, `slotGramPoly`,
  `slotGramPoly_full_eq_active_add_idle`, `slotGramPoly_onlyVisibleVars`, `eval_slotGramPoly`,
  and single-slot `[L4]` identities `pderiv_X_slotGramPoly`, `pderiv_Y_slotGramPoly`,
  `pderiv_Z_slotGramPoly`.

## Proof routes

* `integral_mu1_eq_iterated`: `MeasureTheory.integral_prod_symm` with
  `LC.integrable_compact_of_continuous`.
* `ibp_mat_mu1`: apply `integral_mu1_eq_iterated` on both sides, rewrite the inner integral by
  `ibp_mat`, and exchange the outer integral with `∑ l` (`MeasureTheory.integral_finset_sum`).
* `eval_slotGramPoly`: case split on `ins`, `isB` and `b', b : LC.Br1 k`; use
  `LC.envP_orthonormal`, `LC.envC_orthonormal`, `LC.gram_boxA1_out_ret`, `LC.gram_boxB1_out_ret`,
  `Real.mul_self_sqrt` (`η ∈ [0, 1]`) and support disjointness of `LC.activeProj`, `LC.idleProj`,
  `liftTagOp`.
* `pderiv_X_slotGramPoly`, `pderiv_Y_slotGramPoly`, `pderiv_Z_slotGramPoly`: entrywise on
  `b', b : LC.Br1 k` (`MvPolynomial.pderiv_mul`, `MvPolynomial.pderiv_X`, `MvPolynomial.pderiv_C`),
  using `((1 - η : ℝ) : ℂ) * (changeScale η : ℂ) = (η : ℂ)` when `η ≠ 1`.

Private helpers go in the namespace `Indefinite.LApp.LAppExtractAux`.
-/

set_option autoImplicit false

open MeasureTheory Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Hidden-matrix labels and polynomial variables -/

/-- Selector for the three hidden unitaries `(X̂, Ŷ, Ẑ)` of `TC.HiddenTriple`. -/
inductive HiddenMat : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Fintype

/-- Polynomial variables for all entries and complex conjugates of `(X̂, Ŷ, Ẑ)`:
`(m, Sum.inl (x, y))` is `M̂_{xy}` and `(m, Sum.inr (x, y))` is `conj(M̂_{xy})`. -/
abbrev HiddenVar (k : ℕ) (κ : Type) : Type :=
  HiddenMat × EntryIdx (TC.Dat k ⊕ κ)

instance instDecidableEqHiddenVar (k : ℕ) (κ : Type) [DecidableEq κ] :
    DecidableEq (HiddenVar k κ) := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  infer_instance

section Vars

variable {k : ℕ} {κ : Type}

/-- Entry variable `M̂_{xy}` of hidden matrix `m`. -/
def varEnt (m : HiddenMat) (x y : TC.Dat k ⊕ κ) : HiddenVar k κ := (m, Sum.inl (x, y))

/-- Conjugate entry variable `conj(M̂_{xy})` of hidden matrix `m`. -/
def varCnj (m : HiddenMat) (x y : TC.Dat k ⊕ κ) : HiddenVar k κ := (m, Sum.inr (x, y))

abbrev varEntX (a j : TC.Dat k) : HiddenVar k κ := varEnt .X (.inl a) (.inl j)
abbrev varCnjX (a j : TC.Dat k) : HiddenVar k κ := varCnj .X (.inl a) (.inl j)
abbrev varEntY (g i : TC.Dat k) : HiddenVar k κ := varEnt .Y (.inl g) (.inl i)
abbrev varCnjY (g i : TC.Dat k) : HiddenVar k κ := varCnj .Y (.inl g) (.inl i)
abbrev varEntZ (u v : TC.Dat k) : HiddenVar k κ := varEnt .Z (.inl u) (.inl v)
abbrev varCnjZ (u v : TC.Dat k) : HiddenVar k κ := varCnj .Z (.inl u) (.inl v)

theorem varEnt_ne_varCnj (m m' : HiddenMat) (x y x' y' : TC.Dat k ⊕ κ) :
    varEnt m x y ≠ varCnj m' x' y' := fun h => Sum.inl_ne_inr (Prod.mk.inj h).2

@[simp] theorem varEnt_inj {m m' : HiddenMat} {x y x' y' : TC.Dat k ⊕ κ} :
    varEnt m x y = varEnt m' x' y' ↔ m = m' ∧ x = x' ∧ y = y' := by
  simp [varEnt]

@[simp] theorem varCnj_inj {m m' : HiddenMat} {x y x' y' : TC.Dat k ⊕ κ} :
    varCnj m x y = varCnj m' x' y' ↔ m = m' ∧ x = x' ∧ y = y' := by
  simp [varCnj]

/-- Hidden-row defect factor `conj(M̂_{r j}) * M̂_{r l}` as a polynomial (matching
`LAppRowWeights.defectRow` upon evaluation). -/
def rowFactorPoly (m : HiddenMat) (r : κ) (j l : TC.Dat k) : MvPolynomial (HiddenVar k κ) ℂ :=
  MvPolynomial.X (varCnj m (.inr r) (.inl j)) * MvPolynomial.X (varEnt m (.inr r) (.inl l))

/-- Differentiating `rowFactorPoly` with respect to any visible entry vanishes. -/
theorem pderiv_visible_rowFactorPoly [DecidableEq κ] (m m' : HiddenMat) (r : κ)
    (j l a b : TC.Dat k) :
    MvPolynomial.pderiv (varEnt m' (.inl a) (.inl b)) (rowFactorPoly m r j l) = 0 := by
  rw [rowFactorPoly, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne (varEnt_ne_varCnj m' m _ _ _ _).symm,
    MvPolynomial.pderiv_X_of_ne (by simp [varEnt]), zero_mul, mul_zero, add_zero]

/-- A polynomial uses only visible-block entries and conjugates of `(X̂, Ŷ, Ẑ)`. -/
def OnlyVisibleVars [DecidableEq κ] (g : MvPolynomial (HiddenVar k κ) ℂ) : Prop :=
  ∀ v ∈ g.vars, ∃ (m : HiddenMat) (a b : TC.Dat k),
    v = varEnt m (.inl a) (.inl b) ∨ v = varCnj m (.inl a) (.inl b)

section OnlyVisible

variable [DecidableEq κ]

theorem onlyVisibleVars_C (c : ℂ) : OnlyVisibleVars (k := k) (κ := κ) (MvPolynomial.C c) := by
  intro v hv; simp at hv

theorem onlyVisibleVars_zero : OnlyVisibleVars (k := k) (κ := κ) 0 := by
  intro v hv; simp at hv

theorem onlyVisibleVars_one : OnlyVisibleVars (k := k) (κ := κ) 1 := by
  intro v hv; simp at hv

theorem onlyVisibleVars_X_ent (m : HiddenMat) (a b : TC.Dat k) :
    OnlyVisibleVars (MvPolynomial.X (varEnt (κ := κ) m (.inl a) (.inl b)) :
      MvPolynomial (HiddenVar k κ) ℂ) := by
  intro v hv; rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv; exact ⟨m, a, b, Or.inl hv⟩

theorem onlyVisibleVars_X_cnj (m : HiddenMat) (a b : TC.Dat k) :
    OnlyVisibleVars (MvPolynomial.X (varCnj (κ := κ) m (.inl a) (.inl b)) :
      MvPolynomial (HiddenVar k κ) ℂ) := by
  intro v hv; rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv; exact ⟨m, a, b, Or.inr hv⟩

theorem OnlyVisibleVars.add {f g : MvPolynomial (HiddenVar k κ) ℂ}
    (hf : OnlyVisibleVars f) (hg : OnlyVisibleVars g) : OnlyVisibleVars (f + g) := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset f g hv) with h | h
  · exact hf v h
  · exact hg v h

theorem OnlyVisibleVars.mul {f g : MvPolynomial (HiddenVar k κ) ℂ}
    (hf : OnlyVisibleVars f) (hg : OnlyVisibleVars g) : OnlyVisibleVars (f * g) := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul f g hv) with h | h
  · exact hf v h
  · exact hg v h

theorem OnlyVisibleVars.sum {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (HiddenVar k κ) ℂ} (hf : ∀ i ∈ s, OnlyVisibleVars (f i)) :
    OnlyVisibleVars (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using onlyVisibleVars_zero (k := k) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem OnlyVisibleVars.prod {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (HiddenVar k κ) ℂ} (hf : ∀ i ∈ s, OnlyVisibleVars (f i)) :
    OnlyVisibleVars (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using onlyVisibleVars_one (k := k) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end OnlyVisible

end Vars

/-! ### Evaluation on `TC.HiddenTriple` -/

section Eval

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Extract `X̂`, `Ŷ` or `Ẑ` from a hidden triple `t`. -/
def hiddenMatOf (t : TC.HiddenTriple (TC.Dat k) κ) : HiddenMat → LC.U (TC.Dat k ⊕ κ)
  | .X => t.1
  | .Y => t.2.1
  | .Z => t.2.2

/-- Valuation of all hidden-matrix variables at `t = (X̂, Ŷ, Ẑ)`. -/
def hiddenVal (t : TC.HiddenTriple (TC.Dat k) κ) : HiddenVar k κ → ℂ :=
  fun v => entryVal (hiddenMatOf t v.1 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) v.2

/-- Evaluate a polynomial in `HiddenVar k κ` at `t = (X̂, Ŷ, Ẑ)`. -/
def evalHidden (t : TC.HiddenTriple (TC.Dat k) κ) (g : MvPolynomial (HiddenVar k κ) ℂ) : ℂ :=
  MvPolynomial.eval (hiddenVal t) g

@[simp] theorem hiddenVal_varEnt (t : TC.HiddenTriple (TC.Dat k) κ) (m : HiddenMat)
    (x y : TC.Dat k ⊕ κ) :
    hiddenVal t (varEnt m x y) =
      (hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) x y := rfl

@[simp] theorem hiddenVal_varCnj (t : TC.HiddenTriple (TC.Dat k) κ) (m : HiddenMat)
    (x y : TC.Dat k ⊕ κ) :
    hiddenVal t (varCnj m x y) =
      star ((hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) x y) := rfl

@[simp] theorem evalHidden_C (t : TC.HiddenTriple (TC.Dat k) κ) (c : ℂ) :
    evalHidden t (MvPolynomial.C c) = c := MvPolynomial.eval_C c

@[simp] theorem evalHidden_X (t : TC.HiddenTriple (TC.Dat k) κ) (v : HiddenVar k κ) :
    evalHidden t (MvPolynomial.X v) = hiddenVal t v := MvPolynomial.eval_X v

@[simp] theorem evalHidden_zero (t : TC.HiddenTriple (TC.Dat k) κ) :
    evalHidden t (0 : MvPolynomial (HiddenVar k κ) ℂ) = 0 := map_zero _

@[simp] theorem evalHidden_one (t : TC.HiddenTriple (TC.Dat k) κ) :
    evalHidden t (1 : MvPolynomial (HiddenVar k κ) ℂ) = 1 := map_one _

@[simp] theorem evalHidden_add (t : TC.HiddenTriple (TC.Dat k) κ)
    (f g : MvPolynomial (HiddenVar k κ) ℂ) :
    evalHidden t (f + g) = evalHidden t f + evalHidden t g := map_add _ f g

@[simp] theorem evalHidden_mul (t : TC.HiddenTriple (TC.Dat k) κ)
    (f g : MvPolynomial (HiddenVar k κ) ℂ) :
    evalHidden t (f * g) = evalHidden t f * evalHidden t g := map_mul _ f g

@[simp] theorem evalHidden_sum {ι : Type*} (t : TC.HiddenTriple (TC.Dat k) κ)
    (s : Finset ι) (f : ι → MvPolynomial (HiddenVar k κ) ℂ) :
    evalHidden t (∑ i ∈ s, f i) = ∑ i ∈ s, evalHidden t (f i) := map_sum _ f s

@[simp] theorem evalHidden_prod {ι : Type*} (t : TC.HiddenTriple (TC.Dat k) κ)
    (s : Finset ι) (f : ι → MvPolynomial (HiddenVar k κ) ℂ) :
    evalHidden t (∏ i ∈ s, f i) = ∏ i ∈ s, evalHidden t (f i) := map_prod _ f s

@[simp] theorem evalHidden_rowFactorPoly (t : TC.HiddenTriple (TC.Dat k) κ)
    (m : HiddenMat) (r : κ) (j l : TC.Dat k) :
    evalHidden t (rowFactorPoly m r j l) =
      star ((hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl j)) *
        (hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) := by
  simp [rowFactorPoly]

theorem continuous_hiddenMatOf (m : HiddenMat) :
    Continuous fun t : TC.HiddenTriple (TC.Dat k) κ => hiddenMatOf t m := by
  cases m with
  | X => exact continuous_fst
  | Y => exact continuous_fst.comp continuous_snd
  | Z => exact continuous_snd.comp continuous_snd

theorem continuous_hiddenVal : Continuous (hiddenVal (k := k) (κ := κ)) := by
  refine continuous_pi fun v => ?_
  rcases v with ⟨m, ⟨x, y⟩ | ⟨x, y⟩⟩
  · exact (continuous_subtype_val.comp (continuous_hiddenMatOf m)).matrix_elem x y
  · exact ((continuous_subtype_val.comp (continuous_hiddenMatOf m)).matrix_elem x y).star

theorem continuous_evalHidden (g : MvPolynomial (HiddenVar k κ) ℂ) :
    Continuous fun t : TC.HiddenTriple (TC.Dat k) κ => evalHidden t g :=
  (MvPolynomial.continuous_eval g).comp continuous_hiddenVal

end Eval

/-! ### The three Haar charts on `TC.HiddenTriple` -/

section Charts

variable (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]

/-- Left-translation Haar chart for `X̂` on `TC.HiddenTriple (Dat k) κ`. -/
def chartX : HaarChart (TC.HiddenTriple (TC.Dat k) κ) (TC.haarTriple (TC.Dat k) κ)
    (TC.Dat k ⊕ κ) (HiddenVar k κ) where
  coord t := t.1
  act g t := (g * t.1, t.2)
  var := ⟨fun e => (.X, e), fun _ _ h => (Prod.mk.inj h).2⟩
  val := hiddenVal
  coord_act _ _ := rfl
  mp_act g := LC.mp_prod_left (LC.haar_mp_mul_left g)
  continuous_act :=
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  continuous_val := continuous_hiddenVal
  val_var _ _ := rfl
  val_act _ _ s hs := by
    rcases s with ⟨m, e⟩
    cases m with
    | X => exact absurd ⟨e, rfl⟩ hs
    | Y | Z => rfl

/-- Left-translation Haar chart for `Ŷ` on `TC.HiddenTriple (Dat k) κ`. -/
def chartY : HaarChart (TC.HiddenTriple (TC.Dat k) κ) (TC.haarTriple (TC.Dat k) κ)
    (TC.Dat k ⊕ κ) (HiddenVar k κ) where
  coord t := t.2.1
  act g t := (t.1, g * t.2.1, t.2.2)
  var := ⟨fun e => (.Y, e), fun _ _ h => (Prod.mk.inj h).2⟩
  val := hiddenVal
  coord_act _ _ := rfl
  mp_act g := LC.mp_prod_right (LC.mp_prod_left (LC.haar_mp_mul_left g))
  continuous_act :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  continuous_val := continuous_hiddenVal
  val_var _ _ := rfl
  val_act _ _ s hs := by
    rcases s with ⟨m, e⟩
    cases m with
    | Y => exact absurd ⟨e, rfl⟩ hs
    | X | Z => rfl

/-- Left-translation Haar chart for `Ẑ` on `TC.HiddenTriple (Dat k) κ`. -/
def chartZ : HaarChart (TC.HiddenTriple (TC.Dat k) κ) (TC.haarTriple (TC.Dat k) κ)
    (TC.Dat k ⊕ κ) (HiddenVar k κ) where
  coord t := t.2.2
  act g t := (t.1, t.2.1, g * t.2.2)
  var := ⟨fun e => (.Z, e), fun _ _ h => (Prod.mk.inj h).2⟩
  val := hiddenVal
  coord_act _ _ := rfl
  mp_act g := LC.mp_prod_right (LC.mp_prod_right (LC.haar_mp_mul_left g))
  continuous_act :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  continuous_val := continuous_hiddenVal
  val_var _ _ := rfl
  val_act _ _ s hs := by
    rcases s with ⟨m, e⟩
    cases m with
    | Z => exact absurd ⟨e, rfl⟩ hs
    | X | Y => rfl

/-- The Haar chart for hidden matrix `m ∈ {X, Y, Z}`. -/
def chartOf : HiddenMat →
    HaarChart (TC.HiddenTriple (TC.Dat k) κ) (TC.haarTriple (TC.Dat k) κ)
      (TC.Dat k ⊕ κ) (HiddenVar k κ)
  | .X => chartX k κ
  | .Y => chartY k κ
  | .Z => chartZ k κ

variable {k κ}

@[simp] theorem chartOf_eval (m : HiddenMat) (g : MvPolynomial (HiddenVar k κ) ℂ)
    (t : TC.HiddenTriple (TC.Dat k) κ) : (chartOf k κ m).eval g t = evalHidden t g := by
  cases m <;> rfl

@[simp] theorem chartOf_ent (m : HiddenMat) (x y : TC.Dat k ⊕ κ) :
    (chartOf k κ m).ent x y = varEnt m x y := by cases m <;> rfl

@[simp] theorem chartOf_cnj (m : HiddenMat) (x y : TC.Dat k ⊕ κ) :
    (chartOf k κ m).cnj x y = varCnj m x y := by cases m <;> rfl

@[simp] theorem chartOf_coord (m : HiddenMat) (t : TC.HiddenTriple (TC.Dat k) κ) :
    (chartOf k κ m).coord t = hiddenMatOf t m := by cases m <;> rfl

theorem OnlyVisibleVars.avoidsRow {g : MvPolynomial (HiddenVar k κ) ℂ}
    (hg : OnlyVisibleVars g) (m : HiddenMat) (r : κ) :
    (chartOf k κ m).AvoidsRow (Sum.inr r) g := by
  refine (chartOf k κ m).avoidsRow_of_vars fun y hy => ?_
  obtain ⟨m', a, b, h | h⟩ := hg _ hy
  · rw [chartOf_cnj] at h; exact varEnt_ne_varCnj m' m _ _ _ _ h.symm
  · rw [chartOf_cnj] at h; cases (varCnj_inj.mp h).2.1

theorem OnlyVisibleVars.rowOnlyLeading {g : MvPolynomial (HiddenVar k κ) ℂ}
    (hg : OnlyVisibleVars g) (m : HiddenMat) (a : TC.Dat k) :
    (chartOf k κ m).RowOnlyLeading a g := by
  refine (chartOf k κ m).rowOnlyLeading_of_vars fun c hc => ?_
  obtain ⟨m', a', b', h | h⟩ := hg _ hc
  · rw [chartOf_ent] at h; cases (varEnt_inj.mp h).2.2
  · rw [chartOf_ent] at h; exact varEnt_ne_varCnj m m' _ _ _ _ h

theorem rowFactorPoly_avoidsRow {m m' : HiddenMat} {r r' : κ} (h : m' ≠ m ∨ r' ≠ r)
    (j l : TC.Dat k) :
    (chartOf k κ m').AvoidsRow (Sum.inr r') (rowFactorPoly m r j l) := by
  refine HaarChart.AvoidsRow.mul ?_ ?_
  · refine (chartOf k κ m').avoidsRow_X fun y hy => ?_
    rw [chartOf_cnj] at hy
    obtain ⟨hm, hr, _⟩ := varCnj_inj.mp hy
    rcases h with hne | hne
    · exact hne hm.symm
    · exact hne (Sum.inr.inj hr).symm
  · refine (chartOf k κ m').avoidsRow_X fun y hy => ?_
    rw [chartOf_cnj] at hy; exact varEnt_ne_varCnj m m' _ _ _ _ hy

theorem rowFactorPoly_rowOnlyLeading (m m' : HiddenMat) (r : κ) (j l a : TC.Dat k) :
    (chartOf k κ m').RowOnlyLeading a (rowFactorPoly m r j l) := by
  refine HaarChart.RowOnlyLeading.mul ?_ ?_
  · refine (chartOf k κ m').rowOnlyLeading_X fun c hc => ?_
    rw [chartOf_ent] at hc; exact varEnt_ne_varCnj m' m _ _ _ _ hc.symm
  · refine (chartOf k κ m').rowOnlyLeading_X fun c hc => ?_
    rw [chartOf_ent] at hc; cases (varEnt_inj.mp hc).2.1

end Charts

/-! ### Integration by parts on `TC.HiddenTriple` and `LC.Theta1` (`[L3]`) -/

section IBP

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `[L3]`, eq. `(eq:haaribp)` for any hidden matrix `m ∈ {X, Y, Z}` and unused hidden row `r`. -/
theorem ibp_mat (m : HiddenMat) (a j : TC.Dat k) (r : κ) (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : (chartOf k κ m).AvoidsRow (Sum.inr r) g)
    (hg₂ : (chartOf k κ m).RowOnlyLeading a g) :
    ∫ t, star (TC.block (hiddenMatOf t m) a j) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      ∑ l : TC.Dat k,
        ∫ t, star ((hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl j)) *
          (hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) *
          evalHidden t (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) g)
          ∂TC.haarTriple (TC.Dat k) κ := by
  simpa only [HaarChart.mat, chartOf_coord, chartOf_eval, chartOf_ent] using
    haar_ibp_hidden_row (chartOf k κ m) a j r g hg₁ hg₂

/-- Polynomial-wrapped form of `ibp_mat` for direct iteration in `LAppSequences`. -/
theorem ibp_mat_poly (m : HiddenMat) (a j : TC.Dat k) (r : κ) (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : (chartOf k κ m).AvoidsRow (Sum.inr r) g)
    (hg₂ : (chartOf k κ m).RowOnlyLeading a g) :
    ∫ t, star (TC.block (hiddenMatOf t m) a j) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      ∑ l : TC.Dat k,
        ∫ t, evalHidden t (rowFactorPoly m r j l *
            MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) g)
          ∂TC.haarTriple (TC.Dat k) κ := by
  simpa only [evalHidden_mul, evalHidden_rowFactorPoly] using ibp_mat m a j r g hg₁ hg₂

/-- `ibp_mat` averaged over a nonempty set `K` of unused hidden rows. -/
theorem ibp_mat_avg_rows (m : HiddenMat) (a j : TC.Dat k) (K : Finset κ) (hK : K.Nonempty)
    (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : ∀ r ∈ K, (chartOf k κ m).AvoidsRow (Sum.inr r) g)
    (hg₂ : (chartOf k κ m).RowOnlyLeading a g) :
    ∫ t, star (TC.block (hiddenMatOf t m) a j) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      (K.card : ℂ)⁻¹ * ∑ l : TC.Dat k,
        ∫ t, rowDefect K (hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) j l *
          evalHidden t (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) g)
          ∂TC.haarTriple (TC.Dat k) κ := by
  simpa only [HaarChart.mat, chartOf_coord, chartOf_eval, chartOf_ent] using
    haar_ibp_avg_rows (chartOf k κ m) a j K hK g hg₁ hg₂

/-- `ibp_mat` with all hidden rows unused (`TC.defect`, factor `r_h⁻¹`). -/
theorem ibp_mat_defect [Nonempty κ] (m : HiddenMat) (a j : TC.Dat k)
    (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : ∀ r : κ, (chartOf k κ m).AvoidsRow (Sum.inr r) g)
    (hg₂ : (chartOf k κ m).RowOnlyLeading a g) :
    ∫ t, star (TC.block (hiddenMatOf t m) a j) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      (Fintype.card κ : ℂ)⁻¹ * ∑ l : TC.Dat k,
        ∫ t, TC.defect (hiddenMatOf t m) j l *
          evalHidden t (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) g)
          ∂TC.haarTriple (TC.Dat k) κ := by
  simpa only [HaarChart.mat, chartOf_coord, chartOf_eval, chartOf_ent] using
    haar_ibp_defect (chartOf k κ m) a j g hg₁ hg₂

/-- **Plan `ibp_X`** (`[L3]` for `X̂` against unused hidden row `r`). -/
theorem ibp_X (a j : TC.Dat k) (r : κ) (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : (chartX k κ).AvoidsRow (Sum.inr r) g) (hg₂ : (chartX k κ).RowOnlyLeading a g) :
    ∫ t, star (TC.block t.1 a j) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      ∑ l : TC.Dat k,
        ∫ t, star ((t.1 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl j)) *
          (t.1 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) *
          evalHidden t (MvPolynomial.pderiv (varEntX a l) g) ∂TC.haarTriple (TC.Dat k) κ :=
  ibp_mat .X a j r g hg₁ hg₂

/-- `[L3]` for `Ŷ` against unused hidden row `r`. -/
theorem ibp_Y (gIdx iIdx : TC.Dat k) (r : κ) (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : (chartY k κ).AvoidsRow (Sum.inr r) g) (hg₂ : (chartY k κ).RowOnlyLeading gIdx g) :
    ∫ t, star (TC.block t.2.1 gIdx iIdx) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      ∑ l : TC.Dat k,
        ∫ t, star ((t.2.1 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl iIdx)) *
          (t.2.1 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) *
          evalHidden t (MvPolynomial.pderiv (varEntY gIdx l) g) ∂TC.haarTriple (TC.Dat k) κ :=
  ibp_mat .Y gIdx iIdx r g hg₁ hg₂

/-- `[L3]` for `Ẑ` against unused hidden row `r`. -/
theorem ibp_Z (u v : TC.Dat k) (r : κ) (g : MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : (chartZ k κ).AvoidsRow (Sum.inr r) g) (hg₂ : (chartZ k κ).RowOnlyLeading u g) :
    ∫ t, star (TC.block t.2.2 u v) * evalHidden t g ∂TC.haarTriple (TC.Dat k) κ =
      ∑ v' : TC.Dat k,
        ∫ t, star ((t.2.2 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl v)) *
          (t.2.2 : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl v') *
          evalHidden t (MvPolynomial.pderiv (varEntZ u v') g) ∂TC.haarTriple (TC.Dat k) κ :=
  ibp_mat .Z u v r g hg₁ hg₂

/-- Fubini lift from `TC.haarTriple` (fixed terminal pairs `UV`) to `LC.mu1` (integrating over
`(X̂, Ŷ, Ẑ)` inside and `(U, V)` outside). -/
theorem integral_mu1_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : LC.Theta1 k κ → E} (hF : Continuous F) :
    ∫ θ, F θ ∂LC.mu1 k κ =
      ∫ uv, (∫ t, F (t, uv) ∂TC.haarTriple (TC.Dat k) κ)
        ∂((LC.haarPair (TC.Dat k)).prod (LC.haarPair (TC.Dat k))) :=
  integral_prod_symm F (LC.integrable_compact_of_continuous (LC.mu1 k κ) hF)

/-- `ibp_mat` lifted to `LC.Theta1 k κ` with `LC.mu1 k κ` for a `UV`-parametrized polynomial family. -/
theorem ibp_mat_mu1 (m : HiddenMat) (a j : TC.Dat k) (r : κ)
    (g : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k) → MvPolynomial (HiddenVar k κ) ℂ)
    (hg₁ : ∀ uv, (chartOf k κ m).AvoidsRow (Sum.inr r) (g uv))
    (hg₂ : ∀ uv, (chartOf k κ m).RowOnlyLeading a (g uv))
    (hcg : Continuous fun θ : LC.Theta1 k κ => evalHidden θ.1 (g θ.2))
    (hcd : ∀ l : TC.Dat k, Continuous fun θ : LC.Theta1 k κ =>
      evalHidden θ.1 (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) (g θ.2))) :
    ∫ θ, star (TC.block (hiddenMatOf θ.1 m) a j) * evalHidden θ.1 (g θ.2) ∂LC.mu1 k κ =
      ∑ l : TC.Dat k,
        ∫ θ, star ((hiddenMatOf θ.1 m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl j)) *
          (hiddenMatOf θ.1 m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) *
          evalHidden θ.1 (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) (g θ.2))
          ∂LC.mu1 k κ := by
  have hm : Continuous fun θ : LC.Theta1 k κ =>
      (hiddenMatOf θ.1 m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) :=
    continuous_subtype_val.comp ((continuous_hiddenMatOf m).comp continuous_fst)
  have hL : Continuous fun θ : LC.Theta1 k κ =>
      star (TC.block (hiddenMatOf θ.1 m) a j) * evalHidden θ.1 (g θ.2) :=
    ((hm.matrix_elem (.inl a) (.inl j)).star).mul hcg
  have hR : ∀ l : TC.Dat k, Continuous fun θ : LC.Theta1 k κ =>
      star ((hiddenMatOf θ.1 m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl j)) *
        (hiddenMatOf θ.1 m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) *
        evalHidden θ.1 (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) (g θ.2)) := fun l =>
    (((hm.matrix_elem (.inr r) (.inl j)).star).mul (hm.matrix_elem (.inr r) (.inl l))).mul (hcd l)
  rw [integral_mu1_eq_iterated hL]
  have hstep : ∀ uv, ∫ t, star (TC.block (hiddenMatOf t m) a j) * evalHidden t (g uv)
        ∂TC.haarTriple (TC.Dat k) κ =
      ∑ l : TC.Dat k,
        ∫ t, star ((hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl j)) *
          (hiddenMatOf t m : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r) (.inl l) *
          evalHidden t (MvPolynomial.pderiv (varEnt m (.inl a) (.inl l)) (g uv))
          ∂TC.haarTriple (TC.Dat k) κ :=
    fun uv => ibp_mat m a j r (g uv) (hg₁ uv) (hg₂ uv)
  simp_rw [hstep]
  rw [integral_finsetSum Finset.univ fun l _ =>
    (LC.integrable_compact_of_continuous (LC.mu1 k κ) (hR l)).integral_prod_right]
  exact Finset.sum_congr rfl fun l _ => (integral_mu1_eq_iterated (hR l)).symm

end IBP

/-! ### Tagged labels, `SlotInsert` and single-slot Gram polynomials -/

section SingleSlot

/-- Tagged environment labels (`P:(j, v)` outward or `C:(u, a)` return), independent of `κ`. -/
inductive TagLab (k : ℕ) : Type
  | tagP (j v : TC.Dat k)
  | tagC (u a : TC.Dat k)
  deriving DecidableEq, Fintype

namespace TagLab

variable {k : ℕ}

def toLab1 (κ : Type) : TagLab k → LC.Lab1 k κ
  | .tagP j v => .tagP j v
  | .tagC u a => .tagC u a

def ofLab1? {κ : Type} : LC.Lab1 k κ → Option (TagLab k)
  | .tagP j v => some (.tagP j v)
  | .tagC u a => some (.tagC u a)
  | _ => none

@[simp] theorem ofLab1?_toLab1 (κ : Type) (t : TagLab k) : ofLab1? (toLab1 κ t) = some t := by
  cases t <;> rfl

end TagLab

variable {k : ℕ}

/-- Embed `M : CMatrix (TagLab k)` into `CMatrix (LC.Lab1 k κ)` (zero off `{tagP, tagC}`). -/
def liftTagOp (κ : Type) (M : CMatrix (TagLab k)) : CMatrix (LC.Lab1 k κ) :=
  Matrix.of fun l' l =>
    match TagLab.ofLab1? l', TagLab.ofLab1? l with
    | some t', some t => M t' t
    | _, _ => 0

@[simp] theorem liftTagOp_tag (κ : Type) (M : CMatrix (TagLab k)) (t' t : TagLab k) :
    liftTagOp κ M (t'.toLab1 κ) (t.toLab1 κ) = M t' t := by simp [liftTagOp]

/-- Bare forward transition matrix `|P:l,v⟩⟨C:u,a|` on `TagLab k`. -/
def fwdTagMat (l v u a : TC.Dat k) : CMatrix (TagLab k) :=
  Matrix.single (.tagP l v) (.tagC u a) 1

/-- Bare reverse transition matrix `|C:u,a⟩⟨P:j,v|` on `TagLab k`. -/
def revTagMat (u a j v : TC.Dat k) : CMatrix (TagLab k) :=
  Matrix.single (.tagC u a) (.tagP j v) 1

@[simp] theorem fwdTagMat_conjTranspose (l v u a : TC.Dat k) :
    (fwdTagMat l v u a)ᴴ = revTagMat u a l v := by
  simp [fwdTagMat, revTagMat, Matrix.conjTranspose_single]

@[simp] theorem revTagMat_conjTranspose (u a j v : TC.Dat k) :
    (revTagMat u a j v)ᴴ = fwdTagMat j v u a := by
  simp [fwdTagMat, revTagMat, Matrix.conjTranspose_single]

/-- Environment insertion state of a single slot during the iterated Haar-IBP expansion:
* `full` (`1`), `active` (`LC.activeProj`): open slots still depending on `(X, Y, Z)`;
* `idle` (`LC.idleProj`), `tagged M` (`liftTagOp κ M`): closed slots (constant in `X, Y, Z`). -/
inductive SlotInsert (k : ℕ) : Type
  | full
  | active
  | idle
  | tagged (M : CMatrix (TagLab k))

namespace SlotInsert

def isOpen : SlotInsert k → Bool
  | .full => true
  | .active => true
  | .idle => false
  | .tagged _ => false

def toLabOp (κ : Type) [DecidableEq κ] : SlotInsert k → CMatrix (LC.Lab1 k κ)
  | .full => 1
  | .active => LC.activeProj
  | .idle => LC.idleProj
  | .tagged M => liftTagOp κ M

end SlotInsert

/-- The scaling factor `h₀ = η / (1 - η)` of one change (`locations.tex` `app:extract`). -/
def changeScale (η : ℝ) : ℝ := η / (1 - η)

/-- Single-slot forward change operator on `LC.Lab1 k κ` (`box = false` for `A`, `true` for `B`). -/
def changeLabOp (κ : Type) (η : ℝ) (Z : Matrix (TC.Dat k) (TC.Dat k) ℂ)
    (box : Bool) (a l : TC.Dat k) : CMatrix (LC.Lab1 k κ) :=
  (changeScale η : ℂ) • ∑ u : TC.Dat k, ∑ v : TC.Dat k,
    star (Z u v) • liftTagOp κ (if box then fwdTagMat l u v a else fwdTagMat l v u a)

/-- Single-slot reverse change operator (`∂_{Z_{uv}}`) on `LC.Lab1 k κ`. -/
def revChangeLabOp (κ : Type) (η : ℝ) (M : Matrix (TC.Dat k) (TC.Dat k) ℂ)
    (box : Bool) (u v : TC.Dat k) : CMatrix (LC.Lab1 k κ) :=
  (changeScale η : ℂ) • ∑ a : TC.Dat k, ∑ j : TC.Dat k,
    star (M a j) • liftTagOp κ (if box then revTagMat v a j u else revTagMat u a j v)

/-- The regime-1 box called by a slot (`false` = `boxA1`, `true` = `boxB1`). -/
def slotBox {D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D)
    (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) :
    Bool → TC.EnvBox (Fin D) (LC.Br1 k) (LC.Lab1 k κ)
  | false => LC.boxA1 S pA ηA θ
  | true => LC.boxB1 S pB ηB r θ

/-- Polynomial Gram matrix of an open (`full` or `active`) slot (`isB = false` for `A`,
`true` for `B`; `includeIdle = true` for `full`, `false` for `active`). -/
def openGramPoly (κ : Type) (η : ℝ) (isB includeIdle : Bool) :
    Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ) :=
  Matrix.of fun b' b =>
    match b', b with
    | .out j v, .out j' v' => if j = j' ∧ v = v' then 1 else 0
    | .ret u a, .ret u' a' => if u = u' ∧ a = a' then 1 else 0
    | .fail u, .fail u' => if u = u' then 1 else 0
    | .idle, .idle => if includeIdle then 1 else 0
    | .bot, .bot => 1
    | .unused, .unused => 1
    | .out j v, .ret u a =>
        if isB then
          MvPolynomial.C (η : ℂ) * MvPolynomial.X (varEntY (κ := κ) a j) *
            MvPolynomial.X (varCnjZ (κ := κ) v u)
        else
          MvPolynomial.C (η : ℂ) * MvPolynomial.X (varEntX (κ := κ) a j) *
            MvPolynomial.X (varCnjZ (κ := κ) u v)
    | .ret u a, .out j v =>
        if isB then
          MvPolynomial.C (η : ℂ) * MvPolynomial.X (varCnjY (κ := κ) a j) *
            MvPolynomial.X (varEntZ (κ := κ) v u)
        else
          MvPolynomial.C (η : ℂ) * MvPolynomial.X (varCnjX (κ := κ) a j) *
            MvPolynomial.X (varEntZ (κ := κ) u v)
    | _, _ => 0

/-- Constant polynomial Gram matrix of a tagged-sector insertion `liftTagOp κ M`. -/
def taggedGramPoly (κ : Type) (η : ℝ) (M : CMatrix (TagLab k)) :
    Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ) :=
  Matrix.of fun b' b =>
    match b', b with
    | .out j v, .out j' v' => MvPolynomial.C (((1 - η : ℝ) : ℂ) * M (.tagP j v) (.tagP j' v'))
    | .out j v, .ret u a => MvPolynomial.C (((1 - η : ℝ) : ℂ) * M (.tagP j v) (.tagC u a))
    | .ret u a, .out j v => MvPolynomial.C (((1 - η : ℝ) : ℂ) * M (.tagC u a) (.tagP j v))
    | .ret u a, .ret u' a' => MvPolynomial.C (((1 - η : ℝ) : ℂ) * M (.tagC u a) (.tagC u' a'))
    | _, _ => 0

/-- Polynomial Gram matrix of a `SlotInsert` at box `isB`. -/
def slotGramPoly (κ : Type) (ηA ηB : ℝ) (isB : Bool) :
    SlotInsert k → Matrix (LC.Br1 k) (LC.Br1 k) (MvPolynomial (HiddenVar k κ) ℂ)
  | .full => openGramPoly κ (if isB then ηB else ηA) isB true
  | .active => openGramPoly κ (if isB then ηB else ηA) isB false
  | .idle => Matrix.single .idle .idle 1
  | .tagged M => taggedGramPoly κ (if isB then ηB else ηA) M

theorem slotGramPoly_full_eq_active_add_idle (κ : Type) (ηA ηB : ℝ) (isB : Bool) :
    slotGramPoly (k := k) κ ηA ηB isB .full =
      slotGramPoly κ ηA ηB isB .active + slotGramPoly κ ηA ηB isB .idle := by
  refine Matrix.ext fun b' b => ?_
  by_cases h : LC.Br1.idle = b' ∧ LC.Br1.idle = b
  · rcases h with ⟨rfl, rfl⟩
    simp [slotGramPoly, openGramPoly]
  · simp only [slotGramPoly, Matrix.add_apply, Matrix.single_apply, if_neg h, add_zero]
    cases b' <;> cases b <;> first | exact absurd ⟨rfl, rfl⟩ h | rfl

namespace LAppExtractAux

private theorem onlyVisibleVars_openGramPoly {k : ℕ} {κ : Type} [DecidableEq κ] (η : ℝ)
    (isB includeIdle : Bool) (b' b : LC.Br1 k) :
    OnlyVisibleVars (openGramPoly κ η isB includeIdle b' b) := by
  cases b' <;> cases b <;> dsimp only [openGramPoly, Matrix.of_apply]
  all_goals try exact onlyVisibleVars_zero
  all_goals try exact onlyVisibleVars_one
  · split_ifs; exact onlyVisibleVars_one; exact onlyVisibleVars_zero
  · cases isB
    · exact ((onlyVisibleVars_C _).mul (onlyVisibleVars_X_ent _ _ _)).mul
        (onlyVisibleVars_X_cnj _ _ _)
    · exact ((onlyVisibleVars_C _).mul (onlyVisibleVars_X_ent _ _ _)).mul
        (onlyVisibleVars_X_cnj _ _ _)
  · cases isB
    · exact ((onlyVisibleVars_C _).mul (onlyVisibleVars_X_cnj _ _ _)).mul
        (onlyVisibleVars_X_ent _ _ _)
    · exact ((onlyVisibleVars_C _).mul (onlyVisibleVars_X_cnj _ _ _)).mul
        (onlyVisibleVars_X_ent _ _ _)
  · split_ifs; exact onlyVisibleVars_one; exact onlyVisibleVars_zero
  · split_ifs; exact onlyVisibleVars_one; exact onlyVisibleVars_zero
  · split_ifs; exact onlyVisibleVars_one; exact onlyVisibleVars_zero

private theorem star_sqrt_mul_sqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    star (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private theorem activeProj_mulVec_of_idle_zero {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {v : LC.Lab1 k κ → ℂ} (hv : v .idle = 0) :
    (LC.activeProj : CMatrix (LC.Lab1 k κ)) *ᵥ v = v := by
  ext l
  rw [LC.activeProj, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have h0 : ((LC.idleProj : CMatrix (LC.Lab1 k κ)) *ᵥ v) l = 0 := by
    simp only [LC.idleProj, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, one_mul,
      zero_mul]
    exact Finset.sum_eq_zero fun l' _ => by
      by_cases h1 : LC.Lab1.idle = l'
      · subst h1; simp [hv]
      · simp [h1]
  rw [h0, sub_zero]

private theorem activeProj_mulVec_idle {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] :
    (LC.activeProj : CMatrix (LC.Lab1 k κ)) *ᵥ Pi.single .idle 1 = 0 := by
  ext l
  by_cases hl : l = .idle
  · subst hl; simp [LC.activeProj, LC.idleProj]
  · simp [LC.activeProj, LC.idleProj, hl, eq_comm]

private theorem idleProj_mulVec_apply {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : LC.Lab1 k κ → ℂ) :
    (LC.idleProj : CMatrix (LC.Lab1 k κ)) *ᵥ v = v .idle • Pi.single .idle 1 := by
  ext l
  simp only [LC.idleProj, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, one_mul,
    zero_mul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single LC.Lab1.idle]
  · by_cases hl : l = .idle <;> simp [hl, Ne.symm]
  · intro l' _ hl'; simp [hl'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem liftTagOp_mulVec_sum {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (TagLab k)) (w v : LC.Lab1 k κ → ℂ) :
    star w ⬝ᵥ (liftTagOp κ M *ᵥ v) =
      ∑ t' : TagLab k, ∑ t : TagLab k,
        star (w (t'.toLab1 κ)) * M t' t * v (t.toLab1 κ) := by
  have hrow : ∀ l : LC.Lab1 k κ,
      (liftTagOp κ M *ᵥ v) l =
        match TagLab.ofLab1? l with
        | some t' => ∑ t : TagLab k, M t' t * v (t.toLab1 κ)
        | none => 0 := by
    intro l
    simp only [Matrix.mulVec, dotProduct, liftTagOp, Matrix.of_apply]
    cases h : TagLab.ofLab1? l with
    | none => simp
    | some t' =>
      have hinj : Function.Injective (TagLab.toLab1 (k := k) κ) := by
        intro a b hab
        have := congrArg TagLab.ofLab1? hab
        simpa using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (TagLab.toLab1 (k := k) κ)))]
      · rw [Finset.sum_image fun a _ b _ hab => hinj hab]
        exact Finset.sum_congr rfl fun t _ => by simp
      · intro l' _ hl'
        cases h' : TagLab.ofLab1? l' with
        | none => simp
        | some t =>
          exfalso; apply hl'
          refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
          cases l' <;> simp [TagLab.ofLab1?] at h' <;> subst h' <;> rfl
  simp only [dotProduct, Pi.star_apply, hrow]
  have hinj : Function.Injective (TagLab.toLab1 (k := k) κ) := by
    intro a b hab
    have := congrArg TagLab.ofLab1? hab
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (TagLab.toLab1 (k := k) κ)))]
  · rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp [Finset.mul_sum, mul_assoc]
  · intro l _ hl
    cases h : TagLab.ofLab1? l with
    | none => simp
    | some t' =>
      exfalso; apply hl
      refine Finset.mem_image.mpr ⟨t', Finset.mem_univ t', ?_⟩
      cases l <;> simp [TagLab.ofLab1?] at h <;> subst h <;> rfl

private theorem slotBox_e_idle_zero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) (isB : Bool)
    {b : LC.Br1 k} (hb : b ≠ .idle) :
    (slotBox S pA ηA pB ηB r θ isB).e b .idle = 0 := by
  cases isB <;> cases b <;> first | exact absurd rfl hb |
    simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envP, LC.envC, LC.coreVec]

private theorem slotBox_e_tag {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) (isB : Bool)
    (b : LC.Br1 k) (tl : TagLab k) :
    (slotBox S pA ηA pB ηB r θ isB).e b (tl.toLab1 κ) =
      match b, tl with
      | .out j v, .tagP j' v' => if j = j' ∧ v = v' then (Real.sqrt (1 - if isB then ηB else ηA) : ℂ) else 0
      | .ret u a, .tagC u' a' => if u = u' ∧ a = a' then (Real.sqrt (1 - if isB then ηB else ηA) : ℂ) else 0
      | _, _ => 0 := by
  cases isB <;> cases b <;> cases tl <;>
    simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envP, LC.envC, LC.coreVec,
      TagLab.toLab1, Pi.single_apply, eq_comm]

private theorem slotBox_gram_out_ret {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ} (hηA : 0 ≤ ηA) (hηB : 0 ≤ ηB)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (isB : Bool) (j v u a : TC.Dat k) :
    (slotBox S pA ηA pB ηB r (t, UV) isB).gram (.out j v) (.ret u a) =
      evalHidden t (openGramPoly κ (if isB then ηB else ηA) isB true (.out j v) (.ret u a)) := by
  cases isB
  · simpa [slotBox, openGramPoly, mul_assoc] using LC.gram_boxA1_out_ret S pA hηA (t, UV) j v u a
  · simpa [slotBox, openGramPoly, mul_assoc] using LC.gram_boxB1_out_ret S pB r hηB (t, UV) j v u a

private theorem slotBox_gram_ret_out {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ} (hηA : 0 ≤ ηA) (hηB : 0 ≤ ηB)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (isB : Bool) (u a j v : TC.Dat k) :
    (slotBox S pA ηA pB ηB r (t, UV) isB).gram (.ret u a) (.out j v) =
      evalHidden t (openGramPoly κ (if isB then ηB else ηA) isB true (.ret u a) (.out j v)) := by
  have hst : (slotBox S pA ηA pB ηB r (t, UV) isB).gram (.ret u a) (.out j v) =
      star ((slotBox S pA ηA pB ηB r (t, UV) isB).gram (.out j v) (.ret u a)) := by
    simp only [TC.EnvBox.gram_apply, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hst, slotBox_gram_out_ret S hηA hηB t UV isB j v u a]
  cases isB <;> simp [openGramPoly, star_mul', mul_assoc, mul_left_comm, mul_comm]

private theorem evalHidden_ite_one_zero {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : TC.HiddenTriple (TC.Dat k) κ) (P : Prop) [Decidable P] :
    evalHidden t (if P then 1 else 0) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem slotBox_gram_full {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ} (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (t : TC.HiddenTriple (TC.Dat k) κ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (isB : Bool) (b' b : LC.Br1 k) :
    (slotBox S pA ηA pB ηB r (t, UV) isB).gram b' b =
      evalHidden t (openGramPoly κ (if isB then ηB else ηA) isB true b' b) := by
  have he_out : ∀ (η : ℝ) (j v : TC.Dat k) (u' : TC.Dat k),
      star (LC.envP (κ := κ) η j v) ⬝ᵥ Pi.single (.fail u') 1 = 0 ∧
      star (LC.envP (κ := κ) η j v) ⬝ᵥ Pi.single .idle 1 = 0 ∧
      star (LC.envP (κ := κ) η j v) ⬝ᵥ Pi.single .bot 1 = 0 ∧
      star (LC.envP (κ := κ) η j v) ⬝ᵥ Pi.single .unused 1 = 0 := fun _ _ _ _ => by
    simp [LC.envP, LC.coreVec]
  have he_ret : ∀ (η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ)) (u a u' : TC.Dat k),
      star (LC.envC η X Z u a) ⬝ᵥ Pi.single (.fail u') 1 = 0 ∧
      star (LC.envC η X Z u a) ⬝ᵥ Pi.single .idle 1 = 0 ∧
      star (LC.envC η X Z u a) ⬝ᵥ Pi.single .bot 1 = 0 ∧
      star (LC.envC η X Z u a) ⬝ᵥ Pi.single .unused 1 = 0 := fun _ _ _ _ _ _ => by
    simp [LC.envC, LC.coreVec]
  have he_sgl : ∀ (l : LC.Lab1 k κ) (v : LC.Lab1 k κ → ℂ),
      star (Pi.single l (1 : ℂ) : LC.Lab1 k κ → ℂ) ⬝ᵥ v = v l := fun l v => by
    simp [dotProduct, Pi.single_apply]
  cases b' with
  | out j v =>
    cases b with
    | out j' v' =>
      cases isB
      · rw [openGramPoly, Matrix.of_apply, evalHidden_ite_one_zero]
        exact LC.envP_orthonormal (κ := κ) hηA j v j' v'
      · rw [openGramPoly, Matrix.of_apply, evalHidden_ite_one_zero]
        exact LC.envP_orthonormal (κ := κ) hηB j v j' v'
    | ret u a => exact slotBox_gram_out_ret S hηA.1 hηB.1 t UV isB j v u a
    | fail u =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_out _ j v u).1
    | idle =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_out _ j v j).2.1
    | bot =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_out _ j v j).2.2.1
    | unused =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_out _ j v j).2.2.2
  | ret u a =>
    cases b with
    | out j v => exact slotBox_gram_ret_out S hηA.1 hηB.1 t UV isB u a j v
    | ret u' a' =>
      cases isB
      · rw [openGramPoly, Matrix.of_apply, evalHidden_ite_one_zero]
        exact LC.envC_orthonormal hηA t.1 t.2.2 u a u' a'
      · rw [openGramPoly, Matrix.of_apply, evalHidden_ite_one_zero]
        exact LC.envC_orthonormal hηB t.2.1 (Matrix.UnitaryGroup.transpose t.2.2) u a u' a'
    | fail u' =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_ret _ _ _ u a u').1
    | idle =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_ret _ _ _ u a u).2.1
    | bot =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_ret _ _ _ u a u).2.2.1
    | unused =>
      cases isB <;> simpa [slotBox, LC.boxA1, LC.boxB1, LC.box1, openGramPoly] using (he_ret _ _ _ u a u).2.2.2
  | fail u =>
    cases b with
    | fail u' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_ite_one_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp only [slotBox, LC.boxA1, LC.boxB1, LC.box1, he_sgl, Pi.single_apply,
        LC.Lab1.fail.injEq]
    | out j v =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envP, LC.coreVec]
    | ret u' a' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envC, LC.coreVec]
    | idle =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | bot =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | unused =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
  | idle =>
    cases b with
    | idle =>
      rw [openGramPoly, Matrix.of_apply, if_pos rfl, evalHidden_one, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | out j v =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envP, LC.coreVec]
    | ret u' a' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envC, LC.coreVec]
    | fail u' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | bot =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | unused =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
  | bot =>
    cases b with
    | bot =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_one, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | out j v =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envP, LC.coreVec]
    | ret u' a' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envC, LC.coreVec]
    | fail u' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | idle =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | unused =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
  | unused =>
    cases b with
    | unused =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_one, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | out j v =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envP, LC.coreVec]
    | ret u' a' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1, LC.envC, LC.coreVec]
    | fail u' =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | idle =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]
    | bot =>
      rw [openGramPoly, Matrix.of_apply, evalHidden_zero, TC.EnvBox.gram_apply]
      cases isB <;> simp [slotBox, LC.boxA1, LC.boxB1, LC.box1]

private theorem sum4_tag_delta {k : ℕ} (f : TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → ℂ)
    (s : ℂ) (a b c d : TC.Dat k) :
    (∑ x : TC.Dat k, ∑ y : TC.Dat k, ∑ x' : TC.Dat k, ∑ y' : TC.Dat k,
        (if c = x' ∧ d = y' then
          star (if a = x ∧ b = y then s else 0) * f x y x' y' * s
        else 0)) =
      (star s * s) * f a b c d := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single d]
        · simp only [and_self, ↓reduceIte]; ring
        · intro y' _ hy'; simp [hy'.symm]
        · intro h; exact absurd (Finset.mem_univ d) h
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro y _ hy
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      rw [if_neg (fun h : a = a ∧ b = y => hy h.2.symm), star_zero, zero_mul, zero_mul, ite_self]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ?_
    rw [if_neg (fun h : a = x ∧ b = _ => hx h.1.symm), star_zero, zero_mul, zero_mul, ite_self]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem eval_taggedGramPoly_entry {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ} (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (t : TC.HiddenTriple (TC.Dat k) κ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (isB : Bool) (M : CMatrix (TagLab k))
    (b' b : LC.Br1 k) :
    evalHidden t (taggedGramPoly κ (if isB then ηB else ηA) M b' b) =
      (slotBox S pA ηA pB ηB r (t, UV) isB).gramWith (liftTagOp κ M) b' b := by
  rw [TC.EnvBox.gramWith_apply, liftTagOp_mulVec_sum]
  have hη : 0 ≤ 1 - if isB then ηB else ηA := by
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hηA.2, hηB.2]
  have hsq : star (Real.sqrt (1 - if isB then ηB else ηA) : ℂ) *
      (Real.sqrt (1 - if isB then ηB else ηA) : ℂ) = ((1 - if isB then ηB else ηA : ℝ) : ℂ) :=
    star_sqrt_mul_sqrt_of_nonneg hη
  simp_rw [slotBox_e_tag]
  have hsum_tag : ∀ (f : TagLab k → ℂ),
      ∑ tl : TagLab k, f tl =
        (∑ j, ∑ v, f (.tagP j v)) + (∑ u, ∑ a, f (.tagC u a)) := by
    intro f
    let e : (TC.Dat k × TC.Dat k) ⊕ (TC.Dat k × TC.Dat k) ≃ TagLab k :=
      { toFun := Sum.elim (fun p => .tagP p.1 p.2) (fun p => .tagC p.1 p.2)
        invFun := fun | .tagP j v => .inl (j, v) | .tagC u a => .inr (u, a)
        left_inv := fun p => by rcases p with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
        right_inv := fun tl => by cases tl <;> rfl }
    rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  rw [hsum_tag]
  simp_rw [hsum_tag]
  cases b' <;> cases b <;> dsimp only [taggedGramPoly, Matrix.of_apply]
  all_goals try (simp; done)
  · simp only [evalHidden_C, Complex.ofReal_sub, Complex.ofReal_one,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, star_zero, mul_ite, ite_self]
    rw [sum4_tag_delta (fun x y x' y' => M (.tagP x y) (.tagP x' y')), hsq,
      Complex.ofReal_sub, Complex.ofReal_one]
  · simp only [evalHidden_C, Complex.ofReal_sub, Complex.ofReal_one,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, star_zero, mul_ite, ite_self]
    rw [sum4_tag_delta (fun x y x' y' => M (.tagP x y) (.tagC x' y')), hsq,
      Complex.ofReal_sub, Complex.ofReal_one]
  · simp only [evalHidden_C, Complex.ofReal_sub, Complex.ofReal_one,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, star_zero, mul_ite, ite_self]
    rw [sum4_tag_delta (fun x y x' y' => M (.tagC x y) (.tagP x' y')), hsq,
      Complex.ofReal_sub, Complex.ofReal_one]
  · simp only [evalHidden_C, Complex.ofReal_sub, Complex.ofReal_one,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, star_zero, mul_ite, ite_self]
    rw [sum4_tag_delta (fun x y x' y' => M (.tagC x y) (.tagC x' y')), hsq,
      Complex.ofReal_sub, Complex.ofReal_one]

private theorem mul_changeScale_complex {η : ℝ} (hη : η ≠ 1) :
    (changeScale η : ℂ) * ((1 - η : ℝ) : ℂ) = (η : ℂ) := by
  have h1 : (1 - η : ℝ) ≠ 0 := sub_ne_zero.mpr hη.symm
  rw [← Complex.ofReal_mul, changeScale, div_mul_cancel₀ η h1]

private theorem pderiv_tagged_fwd_sum {k : ℕ} {κ : Type} [DecidableEq κ] {η : ℝ} (hη : η ≠ 1)
    (vvar : TC.Dat k → TC.Dat k → HiddenVar k κ) (a l : TC.Dat k) (swapZ : Bool)
    (b' b : LC.Br1 k) :
    (∑ u : TC.Dat k, ∑ v : TC.Dat k,
        (MvPolynomial.C (changeScale η : ℂ) *
          MvPolynomial.X (if swapZ then vvar v u else vvar u v)) •
          taggedGramPoly κ η (fwdTagMat l v u a)) b' b =
      match b', b with
      | .out j v, .ret u a' =>
          if a' = a ∧ j = l then
            MvPolynomial.C (η : ℂ) * MvPolynomial.X (if swapZ then vvar v u else vvar u v)
          else 0
      | _, _ => 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsc : (MvPolynomial.C (changeScale η : ℂ) : MvPolynomial (HiddenVar k κ) ℂ) *
        MvPolynomial.C ((1 - η : ℝ) : ℂ) = MvPolynomial.C (η : ℂ) := by
    rw [← map_mul, mul_changeScale_complex hη]
  cases b' <;> cases b <;> dsimp only [taggedGramPoly, fwdTagMat, Matrix.of_apply]
  all_goals try (simp [Matrix.single_apply]; done)
  case out.ret j v u a' =>
    simp only [Matrix.single_apply, TagLab.tagP.injEq, TagLab.tagC.injEq]
    by_cases h : a' = a ∧ j = l
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp only [and_self, ↓reduceIte, mul_one]
          calc MvPolynomial.C (changeScale η : ℂ) *
                MvPolynomial.X (if swapZ then vvar v u else vvar u v) *
                MvPolynomial.C ((1 - η : ℝ) : ℂ)
              = (MvPolynomial.C (changeScale η : ℂ) * MvPolynomial.C ((1 - η : ℝ) : ℂ)) *
                MvPolynomial.X (if swapZ then vvar v u else vvar u v) := by ring
            _ = MvPolynomial.C (η : ℂ) *
                MvPolynomial.X (if swapZ then vvar v u else vvar u v) := by rw [hsc]
        · intro v' _ hv'; simp [hv']
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun v' _ => by simp [hu']
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => ?_
      have : ¬ ((l = j ∧ v' = v) ∧ (u' = u ∧ a = a')) := fun ⟨⟨hl, _⟩, ⟨_, ha⟩⟩ => h ⟨ha.symm, hl.symm⟩
      simp [this]

private theorem pderiv_tagged_rev_sum {k : ℕ} {κ : Type} [DecidableEq κ] {η : ℝ} (hη : η ≠ 1)
    (vvar : TC.Dat k → TC.Dat k → HiddenVar k κ) (u v : TC.Dat k) (b' b : LC.Br1 k) :
    (∑ a : TC.Dat k, ∑ j : TC.Dat k,
        (MvPolynomial.C (changeScale η : ℂ) * MvPolynomial.X (vvar a j)) •
          taggedGramPoly κ η (revTagMat u a j v)) b' b =
      match b', b with
      | .ret u' a', .out j' v' =>
          if u' = u ∧ v' = v then
            MvPolynomial.C (η : ℂ) * MvPolynomial.X (vvar a' j')
          else 0
      | _, _ => 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsc : (MvPolynomial.C (changeScale η : ℂ) : MvPolynomial (HiddenVar k κ) ℂ) *
        MvPolynomial.C ((1 - η : ℝ) : ℂ) = MvPolynomial.C (η : ℂ) := by
    rw [← map_mul, mul_changeScale_complex hη]
  cases b' <;> cases b <;> dsimp only [taggedGramPoly, revTagMat, Matrix.of_apply]
  all_goals try (simp [Matrix.single_apply]; done)
  case ret.out u' a' j' v' =>
    simp only [Matrix.single_apply, TagLab.tagC.injEq, TagLab.tagP.injEq]
    by_cases h : u' = u ∧ v' = v
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single j']
        · simp only [and_self, ↓reduceIte, mul_one]
          calc MvPolynomial.C (changeScale η : ℂ) * MvPolynomial.X (vvar a' j') *
                MvPolynomial.C ((1 - η : ℝ) : ℂ)
              = (MvPolynomial.C (changeScale η : ℂ) * MvPolynomial.C ((1 - η : ℝ) : ℂ)) *
                MvPolynomial.X (vvar a' j') := by ring
            _ = MvPolynomial.C (η : ℂ) * MvPolynomial.X (vvar a' j') := by rw [hsc]
        · intro j _ hj; simp [hj]
        · intro hj; exact absurd (Finset.mem_univ j') hj
      · intro a _ ha
        exact Finset.sum_eq_zero fun j _ => by simp [ha]
      · intro ha; exact absurd (Finset.mem_univ a') ha
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
      have : ¬ ((u = u' ∧ a = a') ∧ (j = j' ∧ v = v')) := fun ⟨⟨hu, _⟩, ⟨_, hv⟩⟩ => h ⟨hu.symm, hv.symm⟩
      simp [this]

private theorem pderiv_ite_const {k : ℕ} {κ : Type} [DecidableEq κ] (v : HiddenVar k κ)
    (P : Prop) [Decidable P] :
    MvPolynomial.pderiv v (if P then (1 : MvPolynomial (HiddenVar k κ) ℂ) else 0) = 0 := by
  split_ifs
  · exact MvPolynomial.pderiv_one
  · exact map_zero _

private theorem pderiv_openGramPoly_const {k : ℕ} {κ : Type} [DecidableEq κ]
    (v : HiddenVar k κ) (η : ℝ) (isB includeIdle : Bool) (b' b : LC.Br1 k)
    (hor : ∀ j v' u a, ¬ (b' = .out j v' ∧ b = .ret u a))
    (hro : ∀ u a j v', ¬ (b' = .ret u a ∧ b = .out j v')) :
    MvPolynomial.pderiv v (openGramPoly κ η isB includeIdle b' b) = 0 := by
  cases b' <;> cases b <;> dsimp only [openGramPoly, Matrix.of_apply]
  · exact pderiv_ite_const v _
  · exact absurd ⟨rfl, rfl⟩ (hor _ _ _ _)
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact absurd ⟨rfl, rfl⟩ (hro _ _ _ _)
  · exact pderiv_ite_const v _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact pderiv_ite_const v _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact pderiv_ite_const v _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact MvPolynomial.pderiv_one
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact MvPolynomial.pderiv_one

private theorem pderiv_varEnt_eq_zero_of_ne_mat {k : ℕ} {κ : Type} [DecidableEq κ]
    {m m' : HiddenMat} (hm : m ≠ m') (x y a b : TC.Dat k) :
    MvPolynomial.pderiv (varEnt (κ := κ) m (.inl x) (.inl y))
      (MvPolynomial.X (varEnt (κ := κ) m' (.inl a) (.inl b)) : MvPolynomial (HiddenVar k κ) ℂ) = 0 :=
  MvPolynomial.pderiv_X_of_ne fun h => hm (varEnt_inj.mp h).1.symm

private theorem pderiv_varEnt_eq_zero_of_cnj {k : ℕ} {κ : Type} [DecidableEq κ]
    (m m' : HiddenMat) (x y a b : TC.Dat k) :
    MvPolynomial.pderiv (varEnt (κ := κ) m (.inl x) (.inl y))
      (MvPolynomial.X (varCnj (κ := κ) m' (.inl a) (.inl b)) : MvPolynomial (HiddenVar k κ) ℂ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (varEnt_ne_varCnj m m' _ _ _ _).symm

private theorem pderiv_taggedGramPoly_entry {k : ℕ} {κ : Type} [DecidableEq κ]
    (v : HiddenVar k κ) (η : ℝ) (M : CMatrix (TagLab k)) (b' b : LC.Br1 k) :
    MvPolynomial.pderiv v (taggedGramPoly κ η M b' b) = 0 := by
  cases b' <;> cases b <;> dsimp only [taggedGramPoly, Matrix.of_apply]
  · exact MvPolynomial.pderiv_C
  · exact MvPolynomial.pderiv_C
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact MvPolynomial.pderiv_C
  · exact MvPolynomial.pderiv_C
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _

private theorem pderiv_C_mul_X_mul_X {k : ℕ} {κ : Type} [DecidableEq κ] (c : ℂ)
    (w v₁ v₂ : HiddenVar k κ) :
    MvPolynomial.pderiv w (MvPolynomial.C c * MvPolynomial.X v₁ * MvPolynomial.X v₂) =
      MvPolynomial.C c *
        (MvPolynomial.pderiv w (MvPolynomial.X v₁) * MvPolynomial.X v₂ +
          MvPolynomial.X v₁ * MvPolynomial.pderiv w (MvPolynomial.X v₂)) := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  ring

end LAppExtractAux

theorem slotGramPoly_onlyVisibleVars {κ : Type} [DecidableEq κ] (ηA ηB : ℝ) (isB : Bool)
    (ins : SlotInsert k) (b' b : LC.Br1 k) :
    OnlyVisibleVars (slotGramPoly κ ηA ηB isB ins b' b) := by
  cases ins with
  | full => exact LAppExtractAux.onlyVisibleVars_openGramPoly _ isB true b' b
  | active => exact LAppExtractAux.onlyVisibleVars_openGramPoly _ isB false b' b
  | idle =>
    dsimp only [slotGramPoly, Matrix.single_apply]
    split_ifs
    · exact onlyVisibleVars_one
    · exact onlyVisibleVars_zero
  | tagged M =>
    cases b' <;> cases b <;> dsimp only [slotGramPoly, taggedGramPoly, Matrix.of_apply]
    · exact onlyVisibleVars_C _
    · exact onlyVisibleVars_C _
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_C _
    · exact onlyVisibleVars_C _
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero
    · exact onlyVisibleVars_zero

/-- Evaluating `slotGramPoly` at `t : TC.HiddenTriple` recovers the box Gram matrix with insertion
`ins.toLabOp κ` whenever `η_A, η_B ∈ [0, 1]`. -/
theorem eval_slotGramPoly {D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (isB : Bool) (ins : SlotInsert k) :
    (slotGramPoly κ ηA ηB isB ins).map (evalHidden t) =
      (slotBox S pA ηA pB ηB r (t, UV) isB).gramWith (ins.toLabOp κ) := by
  refine Matrix.ext fun b' b => ?_
  rw [Matrix.map_apply]
  cases ins with
  | full =>
    simp only [slotGramPoly, SlotInsert.toLabOp, TC.EnvBox.gramWith_one]
    exact (LAppExtractAux.slotBox_gram_full S hηA hηB t UV isB b' b).symm
  | active =>
    simp only [slotGramPoly, SlotInsert.toLabOp, TC.EnvBox.gramWith_apply]
    by_cases hb : b = .idle
    · subst hb
      have h0 : (slotBox S pA ηA pB ηB r (t, UV) isB).e .idle = Pi.single .idle 1 := by
        cases isB <;> rfl
      rw [h0, LAppExtractAux.activeProj_mulVec_idle, dotProduct_zero]
      cases b' <;> simp [openGramPoly]
    · rw [LAppExtractAux.activeProj_mulVec_of_idle_zero
        (LAppExtractAux.slotBox_e_idle_zero S pA ηA pB ηB r (t, UV) isB hb)]
      change _ = (slotBox S pA ηA pB ηB r (t, UV) isB).gram b' b
      rw [LAppExtractAux.slotBox_gram_full S hηA hηB t UV isB b' b]
      cases b' <;> cases b <;> first | exact absurd rfl hb | rfl
  | idle =>
    simp only [slotGramPoly, SlotInsert.toLabOp, TC.EnvBox.gramWith_apply,
      LAppExtractAux.idleProj_mulVec_apply, dotProduct_smul, smul_eq_mul]
    by_cases hb : b = .idle
    · subst hb
      have h0 : (slotBox S pA ηA pB ηB r (t, UV) isB).e .idle = Pi.single .idle 1 := by
        cases isB <;> rfl
      rw [h0, Pi.single_eq_same, one_mul]
      by_cases hb' : b' = .idle
      · subst hb'; rw [h0]; simp
      · have h0' := LAppExtractAux.slotBox_e_idle_zero S pA ηA pB ηB r (t, UV) isB hb'
        have hdot : star ((slotBox S pA ηA pB ηB r (t, UV) isB).e b') ⬝ᵥ Pi.single .idle 1 = 0 := by
          simp [dotProduct, Pi.single_apply, h0']
        rw [hdot]
        simp only [Matrix.single_apply, Ne.symm hb', false_and, ↓reduceIte, evalHidden_zero]
    · rw [LAppExtractAux.slotBox_e_idle_zero S pA ηA pB ηB r (t, UV) isB hb, zero_mul]
      have : ¬ (LC.Br1.idle = b' ∧ LC.Br1.idle = b) := fun h => hb h.2.symm
      simp [this]
  | tagged M =>
    exact LAppExtractAux.eval_taggedGramPoly_entry S hηA hηB t UV isB M b' b

/-- Single-slot `[L4]` identity for `∂_{X_{al}}`. -/
theorem pderiv_X_slotGramPoly {κ : Type} [DecidableEq κ] {ηA : ℝ} (hηA : ηA ≠ 1) (ηB : ℝ)
    (isB : Bool) (ins : SlotInsert k) (a l : TC.Dat k) :
    (slotGramPoly κ ηA ηB isB ins).map (MvPolynomial.pderiv (varEntX (κ := κ) a l)) =
      if !isB ∧ ins.isOpen then
        ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          (MvPolynomial.C (changeScale ηA : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v)) •
            slotGramPoly κ ηA ηB false (.tagged (fwdTagMat l v u a))
      else 0 := by
  refine Matrix.ext fun b' b => ?_
  rw [Matrix.map_apply]
  cases ins with
  | idle =>
    simp only [slotGramPoly, SlotInsert.isOpen, Bool.false_eq_true, and_false, ↓reduceIte,
      Matrix.zero_apply, Matrix.single_apply]
    exact LAppExtractAux.pderiv_ite_const _ _
  | tagged M =>
    simp only [slotGramPoly, SlotInsert.isOpen, Bool.false_eq_true, and_false, ↓reduceIte,
      Matrix.zero_apply]
    exact LAppExtractAux.pderiv_taggedGramPoly_entry _ _ M b' b
  | full | active =>
    cases isB
    · simp only [Bool.not_false, SlotInsert.isOpen, Bool.false_eq_true, and_self, ↓reduceIte,
        slotGramPoly]
      have hR := LAppExtractAux.pderiv_tagged_fwd_sum (k := k) (κ := κ) hηA
        (varCnjZ (κ := κ)) a l false b' b
      simp only [Bool.false_eq_true, ↓reduceIte] at hR
      rw [hR]
      cases b' with
      | out j v =>
        cases b with
        | ret u a' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, mul_zero, add_zero]
          by_cases h : a' = a ∧ j = l
          · rcases h with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, MvPolynomial.pderiv_X_self, one_mul]
          · rw [if_neg h, MvPolynomial.pderiv_X_of_ne
              (fun heq => h (by
                have ⟨_, h1, h2⟩ := varEnt_inj.mp heq
                exact ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)), zero_mul, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | ret u a' =>
        cases b with
        | out j v =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
    · simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte, Matrix.zero_apply,
        slotGramPoly]
      cases b' with
      | out j v =>
        cases b with
        | ret u a' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | ret u a' =>
        cases b with
        | out j v =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)

/-- Single-slot `[L4]` identity for `∂_{Y_{gi}}`. -/
theorem pderiv_Y_slotGramPoly {κ : Type} [DecidableEq κ] (ηA : ℝ) {ηB : ℝ} (hηB : ηB ≠ 1)
    (isB : Bool) (ins : SlotInsert k) (g i : TC.Dat k) :
    (slotGramPoly κ ηA ηB isB ins).map (MvPolynomial.pderiv (varEntY (κ := κ) g i)) =
      if isB ∧ ins.isOpen then
        ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          (MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v)) •
            slotGramPoly κ ηA ηB true (.tagged (fwdTagMat i u v g))
      else 0 := by
  refine Matrix.ext fun b' b => ?_
  rw [Matrix.map_apply]
  cases ins with
  | idle =>
    simp only [slotGramPoly, SlotInsert.isOpen, Bool.false_eq_true, and_false, ↓reduceIte,
      Matrix.zero_apply, Matrix.single_apply]
    exact LAppExtractAux.pderiv_ite_const _ _
  | tagged M =>
    simp only [slotGramPoly, SlotInsert.isOpen, Bool.false_eq_true, and_false, ↓reduceIte,
      Matrix.zero_apply]
    exact LAppExtractAux.pderiv_taggedGramPoly_entry _ _ M b' b
  | full | active =>
    cases isB
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Matrix.zero_apply, slotGramPoly]
      cases b' with
      | out j v =>
        cases b with
        | ret u a' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | ret u a' =>
        cases b with
        | out j v =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
    · simp only [SlotInsert.isOpen, and_self, ↓reduceIte, slotGramPoly]
      have hR := LAppExtractAux.pderiv_tagged_fwd_sum (k := k) (κ := κ) hηB
        (varCnjZ (κ := κ)) g i true b' b
      simp only [↓reduceIte] at hR
      have hsum_eq : (∑ u : TC.Dat k, ∑ v : TC.Dat k,
          (MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) u v)) •
            taggedGramPoly κ ηB (fwdTagMat i u v g)) =
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          (MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjZ (κ := κ) v u)) •
            taggedGramPoly κ ηB (fwdTagMat i v u g) := Finset.sum_comm
      rw [hsum_eq, hR]
      cases b' with
      | out j v =>
        cases b with
        | ret u a' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, mul_zero, add_zero]
          by_cases h : a' = g ∧ j = i
          · rcases h with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, MvPolynomial.pderiv_X_self, one_mul]
          · rw [if_neg h, MvPolynomial.pderiv_X_of_ne
              (fun heq => h (by
                have ⟨_, h1, h2⟩ := varEnt_inj.mp heq
                exact ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)), zero_mul, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | ret u a' =>
        cases b with
        | out j v =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)

/-- Single-slot `[L4]` identity for `∂_{Z_{uv}}` (reverse change at either box). -/
theorem pderiv_Z_slotGramPoly {κ : Type} [DecidableEq κ] {ηA ηB : ℝ} (hηA : ηA ≠ 1)
    (hηB : ηB ≠ 1) (isB : Bool) (ins : SlotInsert k) (u v : TC.Dat k) :
    (slotGramPoly κ ηA ηB isB ins).map (MvPolynomial.pderiv (varEntZ (κ := κ) u v)) =
      if ins.isOpen then
        if isB then
          ∑ g : TC.Dat k, ∑ i : TC.Dat k,
            (MvPolynomial.C (changeScale ηB : ℂ) * MvPolynomial.X (varCnjY (κ := κ) g i)) •
              slotGramPoly κ ηA ηB true (.tagged (revTagMat v g i u))
        else
          ∑ a : TC.Dat k, ∑ j : TC.Dat k,
            (MvPolynomial.C (changeScale ηA : ℂ) * MvPolynomial.X (varCnjX (κ := κ) a j)) •
              slotGramPoly κ ηA ηB false (.tagged (revTagMat u a j v))
      else 0 := by
  refine Matrix.ext fun b' b => ?_
  rw [Matrix.map_apply]
  cases ins with
  | idle =>
    simp only [slotGramPoly, SlotInsert.isOpen, Bool.false_eq_true, ↓reduceIte,
      Matrix.zero_apply, Matrix.single_apply]
    exact LAppExtractAux.pderiv_ite_const _ _
  | tagged M =>
    simp only [slotGramPoly, SlotInsert.isOpen, Bool.false_eq_true, ↓reduceIte,
      Matrix.zero_apply]
    exact LAppExtractAux.pderiv_taggedGramPoly_entry _ _ M b' b
  | full | active =>
    cases isB
    · simp only [SlotInsert.isOpen, Bool.false_eq_true, ↓reduceIte, slotGramPoly]
      rw [LAppExtractAux.pderiv_tagged_rev_sum hηA (varCnjX (κ := κ)) u v b' b]
      cases b' with
      | out j' v' =>
        cases b with
        | ret u' a' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | ret u' a' =>
        cases b with
        | out j' v' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, zero_mul, zero_add]
          by_cases h : u' = u ∧ v' = v
          · rcases h with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, MvPolynomial.pderiv_X_self, mul_one]
          · rw [if_neg h, MvPolynomial.pderiv_X_of_ne
              (fun heq => h (by
                have ⟨_, h1, h2⟩ := varEnt_inj.mp heq
                exact ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)), mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
    · simp only [SlotInsert.isOpen, ↓reduceIte, slotGramPoly]
      rw [LAppExtractAux.pderiv_tagged_rev_sum hηB (varCnjY (κ := κ)) v u b' b]
      cases b' with
      | out j' v' =>
        cases b with
        | ret u' a' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_ne_mat (by decide), zero_mul, zero_add,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | ret u' a' =>
        cases b with
        | out j' v' =>
          dsimp only [openGramPoly, Matrix.of_apply]
          simp only [↓reduceIte]
          rw [LAppExtractAux.pderiv_C_mul_X_mul_X,
            LAppExtractAux.pderiv_varEnt_eq_zero_of_cnj, zero_mul, zero_add]
          by_cases h : u' = v ∧ v' = u
          · rcases h with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, MvPolynomial.pderiv_X_self, mul_one]
          · rw [if_neg h, MvPolynomial.pderiv_X_of_ne
              (fun heq => h (by
                have ⟨_, h1, h2⟩ := varEnt_inj.mp heq
                exact ⟨Sum.inl.inj h2, Sum.inl.inj h1⟩)), mul_zero, mul_zero]
        | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)
      | _ => exact LAppExtractAux.pderiv_openGramPoly_const _ _ _ _ _ _ (by simp) (by simp)

end SingleSlot

end

end Indefinite.LApp
