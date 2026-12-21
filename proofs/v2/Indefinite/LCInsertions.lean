import Indefinite.LCInsertionsA
import Indefinite.LCBell

/-!
# Lower core: slot-local compressions and centering lemmas (`LCInsertions`)

The local centering lemmas of the lower bound in the purified model (LC D5): the slot-local
compression H6 and the centering lemmas L1 (fair sign), L2 (fair-sign derivative), L3 (traceless
operator on a fresh half) and L4 (branch restriction).  Together with `test_last`,
`insertion_last` and `orthogonal_last` (C24, `LCHistory`) they make the circuit terms of the
backward bound vanish.  This file re-exports `LCInsertionsA` (the box-level algebra and the label
operators `regOp`).

**Paper.**  Section 3 (`lower.tex`, `sec:causal`): the test `B_{Ht}` uses only `R` and the
environments through `t` and is centered, `T_t† B_{Ht} T_t = 0`; the derivative insertion is
centered, `T_i† ∂_H T_i = 0`, because `H` is traceless on a fresh Bell half.  Appendix B
(`force.tex`, `app:variation`): an insertion `E` replacing an isometry `T` is centered if
`T†E = 0`; the examples are a traceless operator on a fresh Bell half and the sign of a fair coin
choosing a trace-preserving operation; a centered last insertion makes the term zero.
`force.tex`, `sec:follow`: the boxes flip `h` with a fair coin on ordinary paths, and the last
sign has mean zero in the circuit.

**Plan.**  Tier C outline Part 5.2 (row `LCInsertions`: imports `LCHistory`, `LCBell`;
L1–L4, H6), R11; lower-bound outline 2.B (H6) and (L1)–(L4), D10, §5.3 entry `LCInsertions`;
consumers `LCBackward` (§5.3: `deriv_centered`, `centered` of `BackwardData`) and `LCWeights`
(§5.4, C42–C45: centering by the coins `x_s`, `y_t`, same-slot compressions, label projectors).

## Contents

* `liftData P R LA LB G = G ⊗ 1_{Mem} ⊗ 1_{R × Env}` (an operator on the data register), with
  `liftData_zero`, `liftData_one`, `liftData_mul`, `liftData_mul_liftRun`.
* `slotBox P VA VB t`: the padded Stinespring isometry of slot `t` on the labels `LA ⊕ LB`
  (`krausOf_slotBox`); its compressions and Gram matrices are those of `VA` at the slots of
  box `A` and of `VB` at the slots of box `B` (`slotBox_compress_of_false/true`,
  `slotBox_gram_of_false/true`).
* **H6** (slot-local compressions): for `SuppLT t Z` and a label operator `Q` on register `t`,
  `slot_compression`:
  `S_tᴴ (1 ⊗ Z (Q at t)) S'_t = (1 ⊗ Z) · liftData (Vᴴ (1 ⊗ Q) V') · blankProj t`,
  its version with an operator `G` on the data (`slot_compression_data`), and the insertion form
  `slotOp_conjTranspose_mul_slotOp`: `S_tᴴ S'_t = liftData (Vᴴ V') · blankProj t` (`S'_t` the
  slot operator of other boxes, for example the derivatives of the boxes).
* Centering from the box: `centeredTest_of_compress` (`Vᴴ (1 ⊗ Q) V = 0` makes `Z · (Q at t)`
  a centered test) and `centeredIns_of_gram` (`Vᴴ V' = 0` makes `S'_t` a centered insertion),
  with their forms for the box called at the slot (`_of_false`, `_of_true`).
* **L1** `fairSign_test_centered`, **L2** `fairSign_deriv_centered`, **L3**
  `traceless_fresh_centered`, with the transfers of `FairSign`, `FairSignDeriv`, `FreshHalf`
  from `VA` (resp. `VB`) to the slot box (`FairSign.slotBox_of_false`, …).
* **L4** `label_restrict` (a label projector at `t` keeps the diagonal terms of its labels) and
  `liftRun_regOp_mul_slotOp` (a label operator on register `t` commutes with the slot operators
  of all other slots; with `SuppLT.mul_regOp_comm` and `midOp_mul_liftRun`, it commutes with
  everything except the slot itself).
* The private wire of `LCBell(A)` has fresh halves: `freshHalf_wireOut` (outward: `v`) and
  `freshHalf_wireRet` (return: `u`).

## Conventions

* As in `LCHistory`: slots `t : Fin P.L`, tests on `R × Env` lifted by `liftRun`, slot operators
  `slotOp P R VA VB t` (box `A` when `P.pattern t = false`).  The second pair of boxes
  `VA', VB'` in H6 is arbitrary (no isometry is assumed anywhere in this file).
* The register-`t` part of a test is `regOp t Q` (`LCInsertionsA`, zero convention); the part on
  `R` and the registers `< t` is `Z` with `SuppLT t Z`.  The tests of the families are such
  products or finite sums of them (`CenteredTest.add`, `.smul`); on the configurations where
  register `t` is filled (the only ones a compression by `S_t` sees) every test supported up to
  `t` is such a sum, but `regOp t Q` vanishes where register `t` is blank.
* The hypotheses of L1–L3 are on the slot box; `*.slotBox_of_false` (`_true`) transfer them from
  the box `VA` (`VB`) called at the slot, with `Q.submatrix Sum.inl Sum.inl` (`inr`) the part of
  the label operator on the labels of that box; `centeredTest_of_compress_of_false` (`_true`) and
  `centeredIns_of_gram_of_false` (`_true`) state the centering conditions directly for `VA` (`VB`).
* L3 needs the Gram matrix to be diagonal in the fresh half on the labels of the branch.  The
  two-path private wire `wireIso S` of `LCBell` uses the same labels `wire u v` on both paths
  (fresh half `v` on path 0, `u` on path 1); its compressions are `wire_compression` (both
  partial traces), and `compress_fresh` with a path projector as `O` gives each path.

## Deviations from the plans

* `slot_compression` is stated for `Y = Z · (Q at t)` with `SuppLT t Z` (the plan's
  `Y_{<t} ⊗ Y_t`), with the compression written as `liftData` of the box compression times
  `blankProj t`; `slot_compression_data` adds an operator on the data, and
  `slotOp_conjTranspose_mul_slotOp` is the insertion form.
* L1–L3 are stated with the general predicates `FairSign`, `FairSignDeriv`, `FreshHalf` of
  `LCInsertionsA` (the plan's `FairSignBox` is a special case: `FairSignBox.fairSign`,
  `FairSignBox.fairSignDeriv`).  L4 is `label_restrict` plus the commutation
  `liftRun_regOp_mul_slotOp`.
* Added: `liftData`, `slotBox`, `centeredTest_of_compress`, `centeredIns_of_gram` (and their
  `_of_false`/`_of_true` forms), the transfer lemmas and the wire instances.

## Use by later modules

* `LCBackward`: `slotOp_add`/`slotOp_smul` (`LCPurifiedA`) write the derivative insertion of
  slot `i` as `slotOp P R dVA dVB i`; `centeredIns_of_gram_of_false/true` (with
  `FreshHalf.compress_eq_zero` or `FairSignDeriv.conjTranspose_mul_eq_zero` on the box) and
  `fairSign_deriv_centered` give `deriv_centered`; `centeredTest_of_compress`,
  `fairSign_test_centered`, `traceless_fresh_centered` and `SuppLT.suppLE_mul_regOp` give the
  fields `centered` and `suppLE` of `BackwardData`.
* `LCWeights` (and the regime modules): `regOp`, `labProj`, `slot_compression`,
  `label_restrict` (same-slot compressions, label projectors), L1 for the coins `x_s`, `y_t`,
  L2 for the derivative insertions, `refEnv_op1_slotIn_eq_regOp` for the data registers.

## Proof route

* `slotOp_conjTranspose_mul_slotOp`: entrywise (`Matrix.mul_apply`, `Fintype.sum_prod_type`,
  `slotOp_apply`, `Matrix.conjTranspose_apply`).  `(S_tᴴ S'_t) ω₁ ω₂` sums over the
  configurations `((y, m), r, κ)` with `κ t = some l`, `update κ t none = κ₁ = κ₂`; this gives
  `[m₁ = m₂] [r₁ = r₂] [κ₁ = κ₂] [κ₁ t = none] Σ_l (K_lᴴ K'_l) x₁ x₂`, which is the right side by
  `TC.conjTranspose_stine_mul_stine`, `liftData` (`Matrix.kroneckerMap_apply`,
  `Matrix.one_apply`) and `blankProj` (`Matrix.mul_diagonal`).  The sum over the configurations
  with `κ t = some l` is a sum over `l` (`Function.update_eq_iff`, `Function.update_idem`,
  `Fintype.sum_option`-style splitting of `κ t`).
* `slot_compression_data`: the same expansion; the middle factor
  `liftData G * liftRun (Z * regOp t Q)` has entries `G y y' [m = m'] (Z * regOp t Q) q q'`, and
  at `q = (r₁, κ₁[t ↦ l])`, `q' = (r₂, κ₂[t ↦ l'])` with `κ₁ t = κ₂ t = none`:
  `(Z * regOp t Q) q q' = Z (r₁, κ₁) (r₂, κ₂) · Q l l'` (by `SuppLT t Z`: the middle
  configuration must carry `some l` at `t`, and `cutEnv t` forgets register `t`).  Then
  `compress_eq_sum` and `liftRun_apply`; the factor `[κ₁ t = none]` on the left is implied by
  `Z (r₁, κ₁) (r₂, κ₂) ≠ 0` and `κ₂ t = none` (`SuppLT t Z`).
* `liftRun_regOp_mul_slotOp`: entrywise as `liftRun_mul_slotOp` (`LCHistoryA`); for `j > t` it
  is `liftRun_mul_slotOp` with `suppLE_regOp`.  For `j < t` both sides are
  `[m₁ = m₂] [r₁ = r₂] [κ₂ j = none] [κ₁, κ₂ agree off {j, t}] Q° (κ₁ t) (κ₂ t) ·
  (κ₁ j).elim 0 (K · x₁ x₂)` (`Function.update_comm`, `Function.update_noteq`).
* `freshHalf_wireOut`, `freshHalf_wireRet`: entrywise with `wireOut_apply`, `wireRet_apply`
  (`LCBellA`): `K_{(u,v)} = n^{-1/2} |v⟩⟨u|` (resp. `|u⟩⟨v|`), so
  `K_{(u,v)}ᴴ K_{(u',v')} = [v = v'] n⁻¹ |u⟩⟨u'|` (`LCBellAAux.inv_sqrt_card_mul_self`-type
  scalar lemmas); take `M u u' = n⁻¹ • Matrix.single u u' 1`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Data operators and the box of a slot -/

section Defs

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
  (LA LB : Type) [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

/-- The operator `G` on the data register, lifted to the run space:
`G ⊗ 1_{Mem} ⊗ 1_{R × Env}` on `Omega`. -/
def liftData (G : CMatrix (Fin D)) : CMatrix (Omega P R LA LB) :=
  (G ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))

variable {LA LB} in
/-- **The box of slot `t`**: the Stinespring isometry `Σ_e K_e ⊗ |e⟩` of the padded Kraus family
`K = P.slotKraus (krausOf VA) (krausOf VB) t` on the common labels `LA ⊕ LB` (box `A` at the
slots with `P.pattern t = false`, box `B` otherwise).  Its Kraus operators are those of
`slotOp P R VA VB t`. -/
def slotBox (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (t : Fin P.L) : Matrix (Fin D × (LA ⊕ LB)) (Fin D) ℂ :=
  TC.stine (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t)

end Defs

section SlotBox

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {LA LB : Type} [Fintype LA] [Fintype LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-! ### The box of a slot -/

omit [Fintype LA] [Fintype LB] in
@[simp] theorem krausOf_slotBox (t : Fin P.L) :
    TC.krausOf (slotBox P VA VB t) = P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t :=
  rfl

/-- At a slot of box `A` the compressions by the slot box are those of `VA`, on the labels of
`A`. -/
theorem slotBox_compress_of_false {t : Fin P.L} (ht : P.pattern t = false)
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ)
    (O : CMatrix (Fin D)) (Q : CMatrix (LA ⊕ LB)) :
    (slotBox P VA VB t)ᴴ * (O ⊗ₖ Q) * slotBox P VA' VB' t =
      VAᴴ * (O ⊗ₖ Q.submatrix Sum.inl Sum.inl) * VA' := by
  rw [compress_eq_sum, compress_eq_sum]
  simp [Fintype.sum_sum_type, TC.Protocol.slotKraus, ht]

/-- At a slot of box `B` the compressions by the slot box are those of `VB`, on the labels of
`B`. -/
theorem slotBox_compress_of_true {t : Fin P.L} (ht : P.pattern t = true)
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ)
    (O : CMatrix (Fin D)) (Q : CMatrix (LA ⊕ LB)) :
    (slotBox P VA VB t)ᴴ * (O ⊗ₖ Q) * slotBox P VA' VB' t =
      VBᴴ * (O ⊗ₖ Q.submatrix Sum.inr Sum.inr) * VB' := by
  rw [compress_eq_sum, compress_eq_sum]
  simp [Fintype.sum_sum_type, TC.Protocol.slotKraus, ht]

theorem slotBox_gram_of_false {t : Fin P.L} (ht : P.pattern t = false)
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ) :
    (slotBox P VA VB t)ᴴ * slotBox P VA' VB' t = VAᴴ * VA' := by
  rw [slotBox, slotBox, TC.conjTranspose_stine_mul_stine,
    ← TC.sum_krausOf_conjTranspose_mul VA VA']
  simp [Fintype.sum_sum_type, TC.Protocol.slotKraus, ht]

theorem slotBox_gram_of_true {t : Fin P.L} (ht : P.pattern t = true)
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ) :
    (slotBox P VA VB t)ᴴ * slotBox P VA' VB' t = VBᴴ * VB' := by
  rw [slotBox, slotBox, TC.conjTranspose_stine_mul_stine,
    ← TC.sum_krausOf_conjTranspose_mul VB VB']
  simp [Fintype.sum_sum_type, TC.Protocol.slotKraus, ht]

end SlotBox

section Transfers

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {LA LB : Type}
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-! ### Transfers from the box called at a slot to the slot box -/

theorem FairSign.slotBox_of_false {t : Fin P.L} (ht : P.pattern t = false)
    {Q : CMatrix (LA ⊕ LB)} (h : FairSign VA (Q.submatrix Sum.inl Sum.inl)) :
    FairSign (slotBox P VA VB t) Q := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨Equiv.sumCongr σ (Equiv.refl LB), ?_⟩
  rintro (l | m) (l' | m')
  · simpa [TC.Protocol.slotKraus, ht] using hσ l l'
  all_goals simp [TC.Protocol.slotKraus, ht]

theorem FairSign.slotBox_of_true {t : Fin P.L} (ht : P.pattern t = true)
    {Q : CMatrix (LA ⊕ LB)} (h : FairSign VB (Q.submatrix Sum.inr Sum.inr)) :
    FairSign (slotBox P VA VB t) Q := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨Equiv.sumCongr (Equiv.refl LA) σ, ?_⟩
  rintro (l | m) (l' | m')
  · simp [TC.Protocol.slotKraus, ht]
  · simp [TC.Protocol.slotKraus, ht]
  · simp [TC.Protocol.slotKraus, ht]
  · simpa [TC.Protocol.slotKraus, ht] using hσ m m'

theorem FairSignDeriv.slotBox_of_false {t : Fin P.L} (ht : P.pattern t = false)
    {VA' : Matrix (Fin D × LA) (Fin D) ℂ} (VB' : Matrix (Fin D × LB) (Fin D) ℂ)
    (h : FairSignDeriv VA VA') : FairSignDeriv (slotBox P VA VB t) (slotBox P VA' VB' t) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨Equiv.sumCongr σ (Equiv.refl LB), ?_⟩
  rintro (l | m)
  · simpa [TC.Protocol.slotKraus, ht] using hσ l
  · simp [TC.Protocol.slotKraus, ht]

theorem FairSignDeriv.slotBox_of_true {t : Fin P.L} (ht : P.pattern t = true)
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) {VB' : Matrix (Fin D × LB) (Fin D) ℂ}
    (h : FairSignDeriv VB VB') : FairSignDeriv (slotBox P VA VB t) (slotBox P VA' VB' t) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨Equiv.sumCongr (Equiv.refl LA) σ, ?_⟩
  rintro (l | m)
  · simp [TC.Protocol.slotKraus, ht]
  · simpa [TC.Protocol.slotKraus, ht] using hσ m

theorem FreshHalf.slotBox_of_false {t : Fin P.L} (ht : P.pattern t = false) {ι φ : Type*}
    [DecidableEq φ] {e : ι × φ → LA} (h : FreshHalf VA e) :
    FreshHalf (slotBox P VA VB t) (Sum.inl ∘ e) := by
  obtain ⟨he, M, hM⟩ := h
  refine ⟨Sum.inl_injective.comp he, M, fun u v u' v' => ?_⟩
  simpa [TC.Protocol.slotKraus, ht] using hM u v u' v'

theorem FreshHalf.slotBox_of_true {t : Fin P.L} (ht : P.pattern t = true) {ι φ : Type*}
    [DecidableEq φ] {e : ι × φ → LB} (h : FreshHalf VB e) :
    FreshHalf (slotBox P VA VB t) (Sum.inr ∘ e) := by
  obtain ⟨he, M, hM⟩ := h
  refine ⟨Sum.inr_injective.comp he, M, fun u v u' v' => ?_⟩
  simpa [TC.Protocol.slotKraus, ht] using hM u v u' v'

end Transfers

section Slots

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-! ### Data operators -/

omit [Fintype R] [Fintype LA] [Fintype LB] in
@[simp] theorem liftData_zero : liftData P R LA LB (0 : CMatrix (Fin D)) = 0 := by
  simp [liftData]

omit [Fintype R] [Fintype LA] [Fintype LB] in
theorem liftData_one : liftData P R LA LB (1 : CMatrix (Fin D)) = 1 := by
  rw [liftData, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem liftData_mul (G G' : CMatrix (Fin D)) :
    liftData P R LA LB G * liftData P R LA LB G' = liftData P R LA LB (G * G') := by
  rw [liftData, liftData, liftData, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]

/-- Operators on the data commute with the tests. -/
theorem liftData_mul_liftRun (G : CMatrix (Fin D)) (Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftData P R LA LB G * liftRun P Z = liftRun P Z * liftData P R LA LB G := by
  rw [liftData, liftRun, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-! ### (H6) Slot-local compressions -/

namespace LCInsertionsAux

private theorem sum_env_eq_sum_option {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (t : Fin L) (κ₀ : TC.Env L Lab) (f : TC.Env L Lab → ℂ)
    (hf : ∀ κ, Function.update κ t none ≠ Function.update κ₀ t none → f κ = 0) :
    ∑ κ : TC.Env L Lab, f κ = ∑ w : Option Lab, f (Function.update κ₀ t w) := by
  have hinj : Function.Injective (Function.update κ₀ t) := by
    intro w₁ w₂ h
    simpa using congrFun h t
  refine (Fintype.sum_of_injective (Function.update κ₀ t) hinj _ _ (fun κ hκ => ?_)
    (fun _ => rfl)).symm
  refine hf κ fun heq => hκ ⟨κ t, ?_⟩
  funext j
  by_cases hj : j = t
  · subst hj; simp
  · simpa [Function.update_of_ne hj] using (congrFun heq j).symm

private theorem cutEnv_update_self {L : ℕ} {Lab : Type} (t : Fin L) (κ : TC.Env L Lab)
    (w : Option Lab) : cutEnv (t : ℕ) (Function.update κ t w) = cutEnv (t : ℕ) κ := by
  funext j
  rw [cutEnv_apply, cutEnv_apply]
  split_ifs with h
  · exact Function.update_of_ne (Fin.ne_of_lt h) _ _
  · rfl

private theorem update_eq_self_of_eq_none {L : ℕ} {Lab : Type} (t : Fin L) (κ : TC.Env L Lab)
    (h : κ t = none) : Function.update κ t none = κ := by
  rw [← h, Function.update_eq_self]

private theorem mul_regOp_apply {R : Type} {L : ℕ} {Lab : Type} [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] {t : Fin L} {Z : CMatrix (R × TC.Env L Lab)}
    (hZ : SuppLT (t : ℕ) Z) (Q : CMatrix Lab) (r₁ r₂ : R) (κ₁ κ₂ : TC.Env L Lab) :
    (Z * regOp (R := R) t Q) (r₁, κ₁) (r₂, κ₂) =
      if ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → j ≠ t → κ₁ j = κ₂ j then
        Z (r₁, cutEnv (t : ℕ) κ₁) (r₂, cutEnv (t : ℕ) κ₂) *
          ((κ₁ t).elim 0 fun l => (κ₂ t).elim 0 fun l' => Q l l')
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
  · rw [sum_env_eq_sum_option t κ₂ _ (fun κ'' hne => by
      rw [regOp_apply, if_neg (fun h => hne h.2), mul_zero])]
    simp only [regOp_apply, Function.update_idem, Function.update_self, true_and, if_true]
    by_cases hrest : ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → j ≠ t → κ₁ j = κ₂ j
    · rw [if_pos hrest, Finset.sum_eq_single (κ₁ t)]
      · have hall : ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ₁ j = Function.update κ₂ t (κ₁ t) j := by
          intro j hj
          by_cases hjt : j = t
          · subst hjt; simp
          · rw [Function.update_of_ne hjt]; exact hrest j hj hjt
        rw [hZ r₁ r₂ κ₁ (Function.update κ₂ t (κ₁ t)), if_pos hall, cutEnv_update_self]
      · intro w _ hw
        have hnot : ¬ ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ₁ j = Function.update κ₂ t w j := by
          intro hall
          have := hall t le_rfl
          simp only [Function.update_self] at this
          exact hw this.symm
        rw [hZ r₁ r₂ κ₁ (Function.update κ₂ t w), if_neg hnot, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hrest]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : ¬ ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ₁ j = Function.update κ₂ t w j := by
        intro hall
        apply hrest
        intro j hj hjt
        have := hall j hj
        rwa [Function.update_of_ne hjt] at this
      rw [hZ r₁ r₂ κ₁ (Function.update κ₂ t w), if_neg hnot, zero_mul]
  · intro r'' _ hr''
    refine Finset.sum_eq_zero fun κ'' _ => ?_
    rw [regOp_apply, if_neg (fun h => hr'' h.1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ r₂) h

end LCInsertionsAux

/-- **(H6) Slot-local compression, insertion form**: `S_tᴴ S'_t = (Vᴴ V' ⊗ 1) · blankProj t`
for the slot operators `S_t`, `S'_t` of two pairs of boxes, with `V`, `V'` their slot boxes. -/
theorem slotOp_conjTranspose_mul_slotOp (VA' : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB' : Matrix (Fin D × LB) (Fin D) ℂ) (t : Fin P.L) :
    (slotOp P R VA VB t)ᴴ * slotOp P R VA' VB' t =
      liftData P R LA LB ((slotBox P VA VB t)ᴴ * slotBox P VA' VB' t) *
        blankProj P R LA LB t := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, blankProj, Matrix.mul_diagonal]
  simp_rw [Fintype.sum_prod_type, Matrix.conjTranspose_apply, slotOp_apply]
  simp only [liftData, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  have hL : ∑ y : Fin D, ∑ m' : P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LA ⊕ LB),
        star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' t none = κ₁ then
          (κ' t).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁
        else 0) *
        (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂ then
          (κ' t).elim 0 fun l => P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l y x₂
        else 0) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂ ∧ κ₁ t = none then
        ∑ l : LA ⊕ LB, ∑ y : Fin D,
          star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
            P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l y x₂
      else 0 := by
    by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂ ∧ κ₁ t = none
    · obtain ⟨rfl, rfl, rfl, hκ₁⟩ := hcond
      rw [if_pos ⟨rfl, rfl, rfl, hκ₁⟩]
      have hterm : ∀ y : Fin D, ∑ m' : P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LA ⊕ LB),
          star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' t none = κ₁ then
            (κ' t).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁
          else 0) *
          (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' t none = κ₁ then
            (κ' t).elim 0 fun l => P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l y x₂
          else 0) =
        ∑ l : LA ⊕ LB,
          star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
            P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l y x₂ := by
        intro y
        rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₁]
          · rw [LCInsertionsAux.sum_env_eq_sum_option t κ₁ _ (fun κ' hne => by
              have hne' : Function.update κ' t none ≠ κ₁ := by
                rwa [LCInsertionsAux.update_eq_self_of_eq_none t κ₁ hκ₁] at hne
              simp [hne'])]
            simp only [true_and, Function.update_idem,
              LCInsertionsAux.update_eq_self_of_eq_none t κ₁ hκ₁, if_true, Function.update_self]
            rw [Fintype.sum_option]
            simp only [Option.elim_none, star_zero, zero_mul, zero_add, Option.elim_some]
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
          · intro h; exact absurd (Finset.mem_univ r₁) h
        · intro m' _ hm'
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hm']
        · intro h; exact absurd (Finset.mem_univ m₁) h
      simp_rw [hterm]
      exact Finset.sum_comm
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
      by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' t none = κ₁
      · by_cases h2 : m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂
        · exfalso
          apply hcond
          refine ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2, ?_⟩
          have := congrFun h1.2.2 t
          simpa using this.symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  rw [hL]
  by_cases hκ₂ : κ₂ t = none
  · by_cases hm : m₁ = m₂
    · by_cases hr : r₁ = r₂
      · by_cases hκ : κ₁ = κ₂
        · subst hm; subst hr; subst hκ
          simp only [hκ₂, and_self, if_true, mul_one, slotBox, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fintype.sum_prod_type, TC.stine_apply]
          exact Finset.sum_comm
        · simp [hκ]
      · simp [hr]
    · simp [hm]
  · simp only [hκ₂, if_false, mul_zero]
    rw [if_neg]
    rintro ⟨_, _, hκ, hκ₁⟩
    exact hκ₂ (hκ ▸ hκ₁)

/-- **(H6) Slot-local compression with an operator on the data**: for a test `Z` supported
before `t` and a label operator `Q` on register `t`,
`S_tᴴ (G ⊗ 1) (1 ⊗ Z (Q at t)) S'_t = (1 ⊗ Z) · (Vᴴ (G ⊗ Q) V' ⊗ 1) · blankProj t`. -/
theorem slot_compression_data {t : Fin P.L} {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (t : ℕ) Z) (G : CMatrix (Fin D)) (Q : CMatrix (LA ⊕ LB))
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ) :
    (slotOp P R VA VB t)ᴴ * (liftData P R LA LB G * liftRun P (Z * regOp t Q)) *
        slotOp P R VA' VB' t =
      liftRun P Z * liftData P R LA LB ((slotBox P VA VB t)ᴴ * (G ⊗ₖ Q) * slotBox P VA' VB' t) *
        blankProj P R LA LB t := by
  let M : CMatrix (Omega P R LA LB) :=
    (G ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (Z * regOp (R := R) t Q)
  have hmid : liftData P R LA LB G * liftRun P (Z * regOp t Q) = M := by
    rw [liftData, liftRun, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hrhs_mat : liftRun P Z *
      liftData P R LA LB ((slotBox P VA VB t)ᴴ * (G ⊗ₖ Q) * slotBox P VA' VB' t) =
      (((slotBox P VA VB t)ᴴ * (G ⊗ₖ Q) * slotBox P VA' VB' t) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ Z := by
    rw [liftRun, liftData, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, hmid, hrhs_mat]
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, blankProj, Matrix.mul_diagonal]
  by_cases hcond : m₁ = m₂ ∧ κ₁ t = none ∧ κ₂ t = none
  · obtain ⟨rfl, hκ₁, hκ₂⟩ := hcond
    simp only [hκ₂, if_true, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_one]
    rw [Fintype.sum_prod_type]
    have houter : ∑ xm' : Fin D × P.Mem, ∑ q' : R × TC.Env P.L (LA ⊕ LB),
        (slotOp P R VA VB t)ᴴ ((x₁, m₁), r₁, κ₁) (xm', q') *
          ((M * slotOp P R VA' VB' t) (xm', q') ((x₂, m₁), r₂, κ₂)) =
      ∑ y : Fin D, ∑ l : LA ⊕ LB,
        star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
          ((M * slotOp P R VA' VB' t)
            ((y, m₁), r₁, Function.update κ₁ t (some l)) ((x₂, m₁), r₂, κ₂)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single m₁]
      · simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r₁]
        · rw [LCInsertionsAux.sum_env_eq_sum_option t κ₁ _ (fun κ' hne => by
            rw [Matrix.conjTranspose_apply, slotOp_apply]
            have hne' : Function.update κ' t none ≠ κ₁ := by
              rwa [LCInsertionsAux.update_eq_self_of_eq_none t κ₁ hκ₁] at hne
            simp [hne'])]
          simp only [Matrix.conjTranspose_apply, slotOp_apply, true_and, Function.update_idem,
            LCInsertionsAux.update_eq_self_of_eq_none t κ₁ hκ₁, if_true, Function.update_self]
          rw [Fintype.sum_option]
          simp only [Option.elim_none, star_zero, zero_mul, zero_add, Option.elim_some]
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun κ' _ => ?_
          rw [Matrix.conjTranspose_apply, slotOp_apply, if_neg (fun h => hr' h.2.1), star_zero,
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun q' _ => ?_
        rw [Matrix.conjTranspose_apply, slotOp_apply, if_neg (fun h => hm' h.1), star_zero,
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ m₁) h
    have hinner : ∀ (y : Fin D) (l : LA ⊕ LB),
        (M * slotOp P R VA' VB' t)
          ((y, m₁), r₁, Function.update κ₁ t (some l)) ((x₂, m₁), r₂, κ₂) =
      ∑ y' : Fin D, ∑ l' : LA ⊕ LB,
        G y y' * (Z (r₁, κ₁) (r₂, κ₂) * Q l l') *
          P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂ := by
      intro y l
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.sum_eq_single m₁]
      · simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r₂]
        · rw [LCInsertionsAux.sum_env_eq_sum_option t κ₂ _ (fun κ'' hne => by
            rw [slotOp_apply]
            have hne' : Function.update κ'' t none ≠ κ₂ := by
              rwa [LCInsertionsAux.update_eq_self_of_eq_none t κ₂ hκ₂] at hne
            simp [hne'])]
          simp only [M, slotOp_apply, true_and, Function.update_idem,
            LCInsertionsAux.update_eq_self_of_eq_none t κ₂ hκ₂, if_true, Function.update_self,
            Matrix.kroneckerMap_apply, Matrix.one_apply, mul_one]
          rw [Fintype.sum_option]
          simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [LCInsertionsAux.mul_regOp_apply hZ Q r₁ r₂, LCInsertionsAux.cutEnv_update_self,
            LCInsertionsAux.cutEnv_update_self]
          have hiff : (∀ j : Fin P.L, (t : ℕ) ≤ (j : ℕ) → j ≠ t →
              Function.update κ₁ t (some l) j = Function.update κ₂ t (some l') j) ↔
              ∀ j : Fin P.L, (t : ℕ) ≤ (j : ℕ) → κ₁ j = κ₂ j := by
            constructor
            · intro h j hj
              by_cases hjt : j = t
              · subst hjt; rw [hκ₁, hκ₂]
              · simpa [Function.update_of_ne hjt] using h j hj hjt
            · intro h j hj hjt
              simp only [Function.update_of_ne hjt]
              exact h j hj
          simp only [hiff, Function.update_self, Option.elim_some]
          by_cases hall : ∀ j : Fin P.L, (t : ℕ) ≤ (j : ℕ) → κ₁ j = κ₂ j
          · rw [if_pos hall, hZ r₁ r₂ κ₁ κ₂, if_pos hall]
          · rw [if_neg hall, hZ r₁ r₂ κ₁ κ₂, if_neg hall, zero_mul, mul_zero, zero_mul]
        · intro r'' _ hr''
          refine Finset.sum_eq_zero fun κ'' _ => ?_
          rw [slotOp_apply, if_neg (fun h => hr'' h.2.1), mul_zero]
        · intro h; exact absurd (Finset.mem_univ r₂) h
      · intro m'' _ hm''
        refine Finset.sum_eq_zero fun q'' _ => ?_
        rw [slotOp_apply, if_neg (fun h => hm'' h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ m₁) h
    rw [houter]
    simp_rw [hinner, Finset.mul_sum]
    rw [compress_eq_sum, krausOf_slotBox, krausOf_slotBox, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    calc ∑ y, ∑ l, ∑ y', ∑ l',
            star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              (G y y' * (Z (r₁, κ₁) (r₂, κ₂) * Q l l') *
                P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂)
        = ∑ l, ∑ y, ∑ y', ∑ l',
            star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              (G y y' * (Z (r₁, κ₁) (r₂, κ₂) * Q l l') *
                P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂) := Finset.sum_comm
      _ = ∑ l, ∑ y, ∑ l', ∑ y',
            star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              (G y y' * (Z (r₁, κ₁) (r₂, κ₂) * Q l l') *
                P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l, ∑ l', ∑ y, ∑ y',
            star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              (G y y' * (Z (r₁, κ₁) (r₂, κ₂) * Q l l') *
                P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l, ∑ l', ∑ y', ∑ y,
            star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              (G y y' * (Z (r₁, κ₁) (r₂, κ₂) * Q l l') *
                P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l, ∑ l', ∑ y', ∑ y,
            Q l l' * (star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              G y y' * P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂) *
              Z (r₁, κ₁) (r₂, κ₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ l, ∑ l', (∑ y', ∑ y,
            Q l l' * (star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l y x₁) *
              G y y' * P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t l' y' x₂)) *
              Z (r₁, κ₁) (r₂, κ₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp_rw [← Finset.sum_mul]
  · have hLHS : ((slotOp P R VA VB t)ᴴ * (M * slotOp P R VA' VB' t))
        ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨⟨y, m'⟩, r', κ'⟩ _ => ?_
      by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' t none = κ₁
      · have hκ₁ : κ₁ t = none := by simpa using (congrFun h1.2.2 t).symm
        have hzero : (M * slotOp P R VA' VB' t)
            ((y, m'), r', κ') ((x₂, m₂), r₂, κ₂) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun ⟨⟨y', m''⟩, r'', κ''⟩ _ => ?_
          rw [slotOp_apply]
          by_cases h2 : m'' = m₂ ∧ r'' = r₂ ∧ Function.update κ'' t none = κ₂
          · have hκ₂ : κ₂ t = none := by simpa using (congrFun h2.2.2 t).symm
            have hmne : m' ≠ m'' := fun heq => hcond ⟨h1.1.symm.trans (heq.trans h2.1), hκ₁, hκ₂⟩
            simp [M, Matrix.kroneckerMap_apply, hmne]
          · rw [if_neg h2, mul_zero]
        rw [hzero, mul_zero]
      · rw [Matrix.conjTranspose_apply, slotOp_apply, if_neg h1, star_zero, zero_mul]
    rw [Matrix.mul_apply] at hLHS
    rw [hLHS]
    symm
    by_cases hκ₂ : κ₂ t = none
    · rw [if_pos hκ₂, mul_one]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hm : m₁ = m₂
      · have hκ₁ : κ₁ t ≠ none := fun h => hcond ⟨hm, h, hκ₂⟩
        have hZ0 : Z (r₁, κ₁) (r₂, κ₂) = 0 := by
          rw [hZ r₁ r₂ κ₁ κ₂, if_neg]
          intro hall
          exact hκ₁ (by rw [hall t le_rfl, hκ₂])
        rw [hZ0, mul_zero]
      · simp [hm]
    · rw [if_neg hκ₂, mul_zero]

/-- **(H6) Slot-local compression** (the plan's `slot_compression`): for `Y = Y_{<t} ⊗ Y_t`
with `Y_{<t} = Z` supported before `t` and `Y_t = Q` on register `t`,
`S_tᴴ (1 ⊗ Y) S'_t = (1 ⊗ Z) · (Vᴴ (1 ⊗ Q) V' ⊗ 1) · blankProj t`. -/
theorem slot_compression {t : Fin P.L} {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (t : ℕ) Z) (Q : CMatrix (LA ⊕ LB))
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ) :
    (slotOp P R VA VB t)ᴴ * liftRun P (Z * regOp t Q) * slotOp P R VA' VB' t =
      liftRun P Z *
          liftData P R LA LB
            ((slotBox P VA VB t)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Q) * slotBox P VA' VB' t) *
        blankProj P R LA LB t := by
  have h := slot_compression_data P VA VB hZ 1 Q VA' VB'
  rwa [liftData_one, Matrix.one_mul] at h

/-! ### Centering from the box -/

/-- A label operator whose compression by the slot box vanishes gives centered tests
`Z · (Q at t)` for every `Z` supported before `t`. -/
theorem centeredTest_of_compress {t : Fin P.L} {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (t : ℕ) Z) {Q : CMatrix (LA ⊕ LB)}
    (hQ : (slotBox P VA VB t)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Q) * slotBox P VA VB t = 0) :
    CenteredTest P VA VB t (Z * regOp t Q) := by
  unfold CenteredTest
  rw [slot_compression P VA VB hZ Q VA VB, hQ, liftData_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The slot operator of boxes `VA', VB'` (for example the derivatives of `VA`, `VB`) is a
centered insertion if the slot boxes are orthogonal, `Vᴴ V' = 0`. -/
theorem centeredIns_of_gram (VA' : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB' : Matrix (Fin D × LB) (Fin D) ℂ) {t : Fin P.L}
    (h : (slotBox P VA VB t)ᴴ * slotBox P VA' VB' t = 0) :
    CenteredIns P VA VB t (slotOp P R VA' VB' t) := by
  unfold CenteredIns
  rw [slotOp_conjTranspose_mul_slotOp P VA VB VA' VB' t, h, liftData_zero, Matrix.zero_mul]

/-- `centeredTest_of_compress` at a slot of box `A`: the condition is on `VA` and the part of `Q`
on the labels of `A`. -/
theorem centeredTest_of_compress_of_false {t : Fin P.L} (ht : P.pattern t = false)
    {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hZ : SuppLT (t : ℕ) Z) {Q : CMatrix (LA ⊕ LB)}
    (hQ : VAᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Q.submatrix Sum.inl Sum.inl) * VA = 0) :
    CenteredTest P VA VB t (Z * regOp t Q) :=
  centeredTest_of_compress P VA VB hZ (by rw [slotBox_compress_of_false P VA VB ht]; exact hQ)

/-- `centeredTest_of_compress` at a slot of box `B`. -/
theorem centeredTest_of_compress_of_true {t : Fin P.L} (ht : P.pattern t = true)
    {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hZ : SuppLT (t : ℕ) Z) {Q : CMatrix (LA ⊕ LB)}
    (hQ : VBᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Q.submatrix Sum.inr Sum.inr) * VB = 0) :
    CenteredTest P VA VB t (Z * regOp t Q) :=
  centeredTest_of_compress P VA VB hZ (by rw [slotBox_compress_of_true P VA VB ht]; exact hQ)

/-- `centeredIns_of_gram` at a slot of box `A`: the insertion is centered if `VAᴴ VA' = 0` (for
example `VA' = (1 ⊗ Q) VA` with `Q` traceless on a fresh half, `FreshHalf.compress_eq_zero`). -/
theorem centeredIns_of_gram_of_false {t : Fin P.L} (ht : P.pattern t = false)
    {VA' : Matrix (Fin D × LA) (Fin D) ℂ} (VB' : Matrix (Fin D × LB) (Fin D) ℂ)
    (h : VAᴴ * VA' = 0) : CenteredIns P VA VB t (slotOp P R VA' VB' t) :=
  centeredIns_of_gram P VA VB VA' VB' (by rw [slotBox_gram_of_false P VA VB ht]; exact h)

/-- `centeredIns_of_gram` at a slot of box `B`. -/
theorem centeredIns_of_gram_of_true {t : Fin P.L} (ht : P.pattern t = true)
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) {VB' : Matrix (Fin D × LB) (Fin D) ℂ}
    (h : VBᴴ * VB' = 0) : CenteredIns P VA VB t (slotOp P R VA' VB' t) :=
  centeredIns_of_gram P VA VB VA' VB' (by rw [slotBox_gram_of_true P VA VB ht]; exact h)

/-! ### (L1)–(L3) Centered tests and insertions -/

/-- **(L1) Fair sign** (the plan's `fairSign_test_centered`): if flipping the fair coin of the
slot box negates the label operator `Q` (`FairSign`), then `Z · (Q at t)` is a centered test
for every `Z` supported before `t` (registers disjoint from the output and from the coin). -/
theorem fairSign_test_centered {t : Fin P.L} {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (t : ℕ) Z) {Q : CMatrix (LA ⊕ LB)} (h : FairSign (slotBox P VA VB t) Q) :
    CenteredTest P VA VB t (Z * regOp t Q) :=
  centeredTest_of_compress P VA VB hZ h.compress_eq_zero

/-- **(L2) Fair-sign derivative** (the plan's `fairSign_deriv_centered`): an insertion whose
diagonal Gram terms with the slot box change sign with the coin is centered. -/
theorem fairSign_deriv_centered (VA' : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB' : Matrix (Fin D × LB) (Fin D) ℂ) {t : Fin P.L}
    (h : FairSignDeriv (slotBox P VA VB t) (slotBox P VA' VB' t)) :
    CenteredIns P VA VB t (slotOp P R VA' VB' t) :=
  centeredIns_of_gram P VA VB VA' VB' h.conjTranspose_mul_eq_zero

/-- **(L3) Traceless on a fresh half** (the plan's `traceless_fresh_centered`): a label operator
on the labels `e (u, v)` of a fresh half of the slot box whose partial trace over the fresh half
vanishes gives centered tests. -/
theorem traceless_fresh_centered {t : Fin P.L} {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (t : ℕ) Z) {ι φ : Type*} [Fintype ι] [Fintype φ] [DecidableEq φ]
    {e : ι × φ → LA ⊕ LB} (h : FreshHalf (slotBox P VA VB t) e) {Q : CMatrix (LA ⊕ LB)}
    (hQ : ∀ x y, Q x y ≠ 0 → (∃ p, e p = x) ∧ ∃ p', e p' = y)
    (hX : partialTraceB (Q.submatrix e e) = 0) :
    CenteredTest P VA VB t (Z * regOp t Q) :=
  centeredTest_of_compress P VA VB hZ (h.compress_eq_zero hQ hX)

/-! ### (L4) Branch restriction -/

/-- **(L4) Branch restriction** (the plan's `label_restrict`): with the projector onto the labels
`p` at register `t`, the compression only sees the branches with those labels, and the cross
terms between different labels vanish. -/
theorem label_restrict {t : Fin P.L} {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hZ : SuppLT (t : ℕ) Z) (p : LA ⊕ LB → Prop) [DecidablePred p]
    (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ) :
    (slotOp P R VA VB t)ᴴ * liftRun P (Z * regOp t (labProj p)) * slotOp P R VA' VB' t =
      liftRun P Z *
          liftData P R LA LB (∑ e ∈ Finset.univ.filter p,
            (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t e)ᴴ *
              P.slotKraus (TC.krausOf VA') (TC.krausOf VB') t e) *
        blankProj P R LA LB t := by
  rw [slot_compression P VA VB hZ (labProj p) VA' VB', compress_labProj]
  simp only [Matrix.mul_one, krausOf_slotBox]

/-- **(L4) Label operators commute with the other slots**: an operator on the label of register
`t` commutes with the slot operator of every slot `j ≠ t` (any boxes). -/
theorem liftRun_regOp_mul_slotOp {t j : Fin P.L} (hjt : j ≠ t) (Q : CMatrix (LA ⊕ LB)) :
    liftRun P (regOp (R := R) t Q) * slotOp P R VA VB j =
      slotOp P R VA VB j * liftRun P (regOp (R := R) t Q) := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  have hL : (liftRun P (regOp (R := R) t Q) * slotOp P R VA VB j)
      ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧
          Function.update (Function.update κ₁ t none) j none =
            Function.update (Function.update κ₂ t none) j none then
        ((κ₁ t).elim 0 fun l => (κ₂ t).elim 0 fun l' => Q l l') *
          ((κ₁ j).elim 0 fun e => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j e x₁ x₂)
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (x₁, m₁)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp_rw [liftRun_apply, if_true, regOp_apply, slotOp_apply]
        by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧
            Function.update (Function.update κ₁ t none) j none =
              Function.update (Function.update κ₂ t none) j none
        · obtain ⟨rfl, rfl, hκ₂j, hrest⟩ := hcond
          rw [if_pos ⟨rfl, rfl, hκ₂j, hrest⟩, Finset.sum_eq_single (Function.update κ₂ j (κ₁ j))]
          · have hu1 : Function.update κ₁ t none =
                Function.update (Function.update κ₂ j (κ₁ j)) t none := by
              rw [Function.update_comm hjt]
              funext i
              by_cases hij : i = j
              · subst hij; simp [Function.update_of_ne hjt]
              · simpa [Function.update_of_ne hij] using congrFun hrest i
            have hu2 : Function.update (Function.update κ₂ j (κ₁ j)) j none = κ₂ := by
              rw [Function.update_idem, LCInsertionsAux.update_eq_self_of_eq_none j κ₂ hκ₂j]
            simp only [hu1, hu2, and_self, if_true, Function.update_of_ne hjt.symm,
              Function.update_self]
          · intro κ' _ hκ'
            by_cases h1 : Function.update κ₁ t none = Function.update κ' t none
            · have h2 : Function.update κ' j none ≠ κ₂ := by
                intro heq
                apply hκ'
                funext i
                by_cases hij : i = j
                · subst hij
                  have := congrFun h1 i
                  simpa [Function.update_of_ne hjt] using this.symm
                · have := congrFun heq i
                  simpa [Function.update_of_ne hij] using this
              simp [h1, h2]
            · simp [h1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun κ' _ => ?_
          by_cases h1 : Function.update κ₁ t none = Function.update κ' t none
          · by_cases h2 : m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update κ' j none = κ₂
            · exfalso
              apply hcond
              refine ⟨h2.1, h2.2.1, by simpa using (congrFun h2.2.2 j).symm, ?_⟩
              funext i
              by_cases hij : i = j
              · subst hij; simp
              · simp only [Function.update_of_ne hij]
                by_cases hit : i = t
                · subst hit; simp
                · have h1i := congrFun h1 i
                  have h2i := congrFun h2.2.2 i
                  simp only [Function.update_of_ne hit] at h1i ⊢
                  simp only [Function.update_of_ne hij] at h2i
                  exact h1i.trans h2i
            · simp [h1, h2]
          · simp [h1]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun κ' _ => ?_
        rw [liftRun_apply, if_pos rfl, regOp_apply, if_neg (fun h => hr' h.1.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    · intro xm' _ hxm'
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [liftRun_apply, if_neg hxm'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (slotOp P R VA VB j * liftRun P (regOp (R := R) t Q))
      ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧
          Function.update (Function.update κ₁ t none) j none =
            Function.update (Function.update κ₂ t none) j none then
        ((κ₁ j).elim 0 fun e => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j e x₁ x₂) *
          ((κ₁ t).elim 0 fun l => (κ₂ t).elim 0 fun l' => Q l l')
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (x₂, m₂)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · simp_rw [liftRun_apply, if_true, regOp_apply, slotOp_apply]
        by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧
            Function.update (Function.update κ₁ t none) j none =
              Function.update (Function.update κ₂ t none) j none
        · obtain ⟨rfl, rfl, hκ₂j, hrest⟩ := hcond
          rw [if_pos ⟨rfl, rfl, hκ₂j, hrest⟩, Finset.sum_eq_single (Function.update κ₁ j none)]
          · have hu2 : Function.update (Function.update κ₁ j none) t none =
                Function.update κ₂ t none := by
              rw [Function.update_comm hjt, hrest, Function.update_comm hjt.symm,
                LCInsertionsAux.update_eq_self_of_eq_none j κ₂ hκ₂j]
            simp only [hu2, and_self, if_true, Function.update_of_ne hjt.symm]
          · intro κ' _ hκ'
            rw [if_neg (fun h => hκ' h.2.2.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun κ' _ => ?_
          by_cases h1 : m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update κ₁ j none = κ'
          · by_cases h2 : Function.update κ' t none = Function.update κ₂ t none
            · exfalso
              apply hcond
              have hu : Function.update (Function.update κ₁ j none) t none =
                  Function.update κ₂ t none := h1.2.2 ▸ h2
              have hκ₂j : κ₂ j = none := by
                have := congrFun hu j
                simpa [Function.update_of_ne hjt] using this.symm
              refine ⟨h1.1, h1.2.1, hκ₂j, ?_⟩
              calc Function.update (Function.update κ₁ t none) j none
                  = Function.update (Function.update κ₁ j none) t none :=
                    Function.update_comm hjt.symm _ _ _
                _ = Function.update κ₂ t none := hu
                _ = Function.update (Function.update κ₂ j none) t none := by
                    rw [LCInsertionsAux.update_eq_self_of_eq_none j κ₂ hκ₂j]
                _ = Function.update (Function.update κ₂ t none) j none :=
                    Function.update_comm hjt _ _ _
            · simp [h1, h2]
          · simp [h1]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun κ' _ => ?_
        rw [liftRun_apply, if_pos rfl, regOp_apply, if_neg (fun h => hr' h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    · intro xm' _ hxm'
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [liftRun_apply, if_neg hxm', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  split_ifs
  · exact mul_comm _ _
  · rfl

end Slots

/-! ### Fresh halves of the private wire -/

section Wire

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The outward private wire has the fresh half `v`** (L3 for `wireOut`, `LCBellA`): its
input is stored in `u`, and `(v, output)` is a fresh Bell pair. -/
theorem freshHalf_wireOut : FreshHalf (wireOut ι) (id : ι × ι → ι × ι) := by
  refine ⟨Function.injective_id, fun u u' => (Fintype.card ι : ℂ)⁻¹ • Matrix.single u u' 1, ?_⟩
  intro u v u' v'
  ext x x'
  simp only [id, Matrix.mul_apply, Matrix.conjTranspose_apply, TC.krausOf_apply, wireOut_apply]
  by_cases hv : v = v'
  · subst hv
    rw [if_pos rfl, Finset.sum_eq_single v]
    · by_cases hu : u = x <;> by_cases hu' : u' = x'
      · subst hu; subst hu'
        simp [star_inv₀, Complex.conj_ofReal, LCBellAAux.inv_sqrt_card_mul_self]
      · simp [hu, hu']
      · simp [hu, hu']
      · simp [hu, hu']
    · intro y _ hy
      simp [hy.symm]
    · intro h
      exact absurd (Finset.mem_univ v) h
  · rw [if_neg hv, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : v = y
    · subst h1
      simp [Ne.symm hv]
    · simp [h1]

/-- **The return private wire has the fresh half `u`** (L3 for `wireRet`): its input is stored
in `v`, and `(u, output)` is a fresh Bell pair; the pair `(stored, fresh) = (v, u)` is the label
`(u, v)`. -/
theorem freshHalf_wireRet : FreshHalf (wireRet ι) (Prod.swap : ι × ι → ι × ι) := by
  refine ⟨Prod.swap_injective, fun u u' => (Fintype.card ι : ℂ)⁻¹ • Matrix.single u u' 1, ?_⟩
  intro u v u' v'
  ext x x'
  simp only [Prod.swap_prod_mk, Matrix.mul_apply, Matrix.conjTranspose_apply, TC.krausOf_apply,
    wireRet_apply]
  by_cases hv : v = v'
  · subst hv
    rw [if_pos rfl, Finset.sum_eq_single v]
    · by_cases hu : u = x <;> by_cases hu' : u' = x'
      · subst hu; subst hu'
        simp [star_inv₀, Complex.conj_ofReal, LCBellAAux.inv_sqrt_card_mul_self]
      · simp [hu, hu']
      · simp [hu, hu']
      · simp [hu, hu']
    · intro y _ hy
      simp [hy.symm]
    · intro h
      exact absurd (Finset.mem_univ v) h
  · rw [if_neg hv, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : v = y
    · subst h1
      simp [Ne.symm hv]
    · simp [h1]

end Wire

end

end Indefinite.LC
