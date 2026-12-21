import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Tier C shared layer, part A: partial data fields and their operators (`TCRegistersA`)

**Paper.** Section 3 (`sec:paths`, eq. `(private)`): every call stores its input in one
environment register and creates a fresh `n`-level register in a Bell pair with its output; the
tests of `sec:causal` (`Φ_{F u_s} Φ_{v_s v_t} Φ_{R u_t}`, eq. `(paulis)`) and of Appendices B, D
and E act on these registers.  In the purified model (a sum over label strings) a register exists
only on the configurations where its call took place with a label that carries data, so a data
register is a *partial* field of the configuration.

**Plan.** Tier C outline 3.3 ("Registers"), 5.1 (row `TCRegisters`) and resolution R6;
source lower-bound appendix outline 5.1 (`LAppRegisters`).  The module `TCRegisters` is split in two
at this boundary: this file is the generic layer (partial fields and the operators they carry);
`TCRegisters` holds the register layout of the purified model (`Env`, `HasData`, `Addr`, `Regs`,
`op1`, `op2`).  Consumers import `TCRegisters` only.

## Contents

* `Lens α V`: a partial field of type `V` on configurations `α` (`get : α → Option V`,
  `set : α → V → α`).  `Lens.Lawful` collects the four lens laws (the same four laws that
  `TCSectors` proves for the data of the target: `data_setData`, `setData_setData`,
  `setData_eq_self`, `setData_of_data_eq_none`); `Lens.Indep` says that two fields can be written
  independently.
* Combinators, with their laws: `empty` (no field), `whole` (the configuration is the field),
  `fst`, `snd` (a field of one factor of a product), `sum` (fields on the two summands),
  `option` (`none` carries no data), `pi i` (coordinate `i` of a function, used for the slots of
  an environment) and `pair` (the joint field of two fields, present where both are).
* `ℓ.link a a'` (`some (v, v')` iff `a, a'` carry the field with values `v, v'` and agree off it)
  and the operator `ℓ.op A`: the matrix `A` on the field.

## Convention: operators vanish where the field is absent

`ℓ.op A` acts as `A` on the field and as `0` on the configurations without the field.  The source
plan's remark "an operator acts as the identity on configurations whose label at that slot
carries no data" is replaced by this *zero convention*, for three reasons:
* `ℓ.op` is linear, multiplicative and `*`-preserving (`op_add`, `op_mul`, `op_conjTranspose`),
  and `ℓ.op 1` is the projector onto the configurations that carry the field;
* products over independent fields multiply out with no hypothesis:
  `(ℓ.pair ℓ').op (A ⊗ₖ B) = ℓ.op A * ℓ'.op B` (`op_pair_kronecker`).  With the identity
  convention this fails wherever exactly one of the fields is present, and so do the Bell
  identities of `TCRegisterOps`;
* a test on an absent register vanishes, so it is automatically centred (D10 of
  lower-bound outline); with the identity convention `Φ - I/N` would contribute `1 - 1/N` on
  every label without data.

The unital extension `ℓ.op A + (1 - ℓ.op 1)` is recovered where it is needed; for the target,
`TCSectors.dataOp A = S.lens.op A + S.unusedProj` (`Sectors.dataOp_eq_lens_op` in
`TCRegisters`).

## Main statements

* `link_eq_some_iff`, `link_swap` (lawful lenses);
* linearity: `op_zero`, `op_add`, `op_smul`, `op_neg`, `op_sub`, `op_sum` (no hypothesis);
* `op_mul_apply_of_get`, `mul_op_apply_of_get` (row and column expansions), `op_mul`,
  `op_conjTranspose`, `op_transpose`, `op_isHermitian`;
* independent fields: `op_commute`, `op_pair_kronecker`, `op_pair_swap`, `op_pair_assoc`;
* products of types: `op_fst` (`= ℓ.op A ⊗ₖ 1`), `op_snd` (`= 1 ⊗ₖ ℓ.op A`), `pair_snd`,
  `op_pair_snd`; `op_empty`, `op_whole`.

## Proof route

* `link_eq_some_iff`: unfold `link`, case on `ℓ.get a` and `ℓ.get a'`; the backward direction uses
  `get_set` to compute `ℓ.get (ℓ.set a v')`.  `link_swap` follows: `a' = ℓ.set a v'` and
  `ℓ.get a = some v` give `a = ℓ.set a' v` (`set_set`, `set_get`).
* `op_mul_apply_of_get`: in `∑ a', ℓ.op A a a' * M a' a''` only the `a' = ℓ.set a v'` survive, and
  `v' ↦ ℓ.set a v'` is injective (`get_set`); use `Finset.sum_bij_ne_zero` or rewrite the sum over
  `α` as a sum over `V` plus terms that vanish (`Finset.sum_subset`).  `mul_op_apply_of_get` is
  the same on the other side.  `op_mul` is entrywise from these two (case on `ℓ.get a`).
* `op_conjTranspose`, `op_transpose`: entrywise from `link_swap`.
* `op_commute`, `op_pair_kronecker`: entrywise; in `(ℓ.op A * ℓ'.op B) a a''` the only surviving
  middle configuration is `ℓ.set a (v'')` with `v''` read off `a''` (`Finset.sum_eq_single`); the
  independence laws move the reads and writes past each other.
* `op_pair_swap`, `op_pair_assoc`: the two joint fields have the same `get` and `set` up to
  `Prod.swap`, resp. `Equiv.prodAssoc` (`set_comm`, resp. the independence of `ℓ₃` from `ℓ₁` and
  `ℓ₂`, which keeps the presence test unchanged after `ℓ₃.set`), so their `link`s correspond;
  no lawfulness is needed.
* `op_fst`, `op_snd`: entrywise, `kronecker_apply`, `one_apply`, case on `ℓ.get`.
* Private helpers go in the namespace `Indefinite.TC.TCRegistersAAux`.
-/

open scoped Kronecker
open Matrix

namespace Indefinite.TC

noncomputable section

/-- A *partial data field* of type `V` on the configurations `α`.  `get a` is the value of the
field at `a`, or `none` if `a` carries no such field (for example a blank slot, or a label
without data); `set a v` writes `v` into the field (a configuration without the field is left
unchanged, see `Lens.Lawful`). -/
structure Lens (α : Type*) (V : Type*) where
  /-- The value of the field (`none`: this configuration has no such field). -/
  get : α → Option V
  /-- Write a value into the field. -/
  set : α → V → α

namespace Lens

variable {α β γ ι V W Y : Type*}

/-- The lens laws for a partial field: writing sets the value where the field exists (and does
not create it elsewhere), the last write wins, writing the current value changes nothing, and
configurations without the field are fixed by writes. -/
structure Lawful (ℓ : Lens α V) : Prop where
  get_set : ∀ a v, ℓ.get (ℓ.set a v) = (ℓ.get a).map fun _ => v
  set_set : ∀ a v v', ℓ.set (ℓ.set a v) v' = ℓ.set a v'
  set_get : ∀ a v, ℓ.get a = some v → ℓ.set a v = a
  set_of_get_eq_none : ∀ a v, ℓ.get a = none → ℓ.set a v = a

/-- Two fields are *independent*: writing either one does not change the other (its value, or
whether it exists), and the two writes commute. -/
structure Indep (ℓ : Lens α V) (ℓ' : Lens α W) : Prop where
  get_left_set_right : ∀ a w, ℓ.get (ℓ'.set a w) = ℓ.get a
  get_right_set_left : ∀ a v, ℓ'.get (ℓ.set a v) = ℓ'.get a
  set_comm : ∀ a v w, ℓ.set (ℓ'.set a w) v = ℓ'.set (ℓ.set a v) w

/-! ### Basic fields and combinators -/

/-- The empty field: no configuration carries it. -/
def empty : Lens α V where
  get _ := none
  set a _ := a

/-- The whole configuration is the field: always present, and `set` replaces it. -/
def whole : Lens V V where
  get := some
  set _ v := v

/-- A field of the first factor of a product. -/
def fst (ℓ : Lens α V) : Lens (α × β) V where
  get p := ℓ.get p.1
  set p v := (ℓ.set p.1 v, p.2)

/-- A field of the second factor of a product. -/
def snd (ℓ : Lens β V) : Lens (α × β) V where
  get p := ℓ.get p.2
  set p v := (p.1, ℓ.set p.2 v)

/-- Fields on the two summands of a sum type (for example the labels `LA ⊕ LB` of two boxes). -/
def sum (ℓ : Lens α V) (ℓ' : Lens β V) : Lens (α ⊕ β) V where
  get := Sum.elim ℓ.get ℓ'.get
  set x v := Sum.map (fun a => ℓ.set a v) (fun b => ℓ'.set b v) x

/-- The field of `some a` is the field of `a`; `none` (a blank slot) carries no data. -/
def option (ℓ : Lens α V) : Lens (Option α) V where
  get o := o.bind ℓ.get
  set o v := o.map fun a => ℓ.set a v

/-- The field `ℓ` of coordinate `i` of a function (for example slot `i` of an environment). -/
def pi [DecidableEq ι] (i : ι) (ℓ : Lens γ V) : Lens (ι → γ) V where
  get f := ℓ.get (f i)
  set f v := Function.update f i (ℓ.set (f i) v)

/-- The joint field of two fields: present exactly where both are, with value the pair of
values.  Where one of them is absent, `set` does nothing (so that `pair` is lawful,
`Lawful.pair`). -/
def pair (ℓ : Lens α V) (ℓ' : Lens α W) : Lens α (V × W) where
  get a := (ℓ.get a).bind fun v => (ℓ'.get a).map fun w => (v, w)
  set a p := if (ℓ.get a).isSome ∧ (ℓ'.get a).isSome then ℓ.set (ℓ'.set a p.2) p.1 else a

/-! ### Lawfulness of the combinators -/

theorem Lawful.empty : (Lens.empty : Lens α V).Lawful :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Lawful.whole : (Lens.whole : Lens V V).Lawful where
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  set_get a v h := by
    simp only [Lens.whole, Option.some.injEq] at h ⊢
    exact h.symm
  set_of_get_eq_none a v h := by
    simp [Lens.whole] at h

theorem Lawful.fst {ℓ : Lens α V} (h : ℓ.Lawful) : (ℓ.fst (β := β)).Lawful where
  get_set p v := h.get_set p.1 v
  set_set p v v' := Prod.ext (h.set_set p.1 v v') rfl
  set_get p v hp := Prod.ext (h.set_get p.1 v hp) rfl
  set_of_get_eq_none p v hp := Prod.ext (h.set_of_get_eq_none p.1 v hp) rfl

theorem Lawful.snd {ℓ : Lens β V} (h : ℓ.Lawful) : (ℓ.snd (α := α)).Lawful where
  get_set p v := h.get_set p.2 v
  set_set p v v' := Prod.ext rfl (h.set_set p.2 v v')
  set_get p v hp := Prod.ext rfl (h.set_get p.2 v hp)
  set_of_get_eq_none p v hp := Prod.ext rfl (h.set_of_get_eq_none p.2 v hp)

theorem Lawful.sum {ℓ : Lens α V} {ℓ' : Lens β V} (h : ℓ.Lawful) (h' : ℓ'.Lawful) :
    (ℓ.sum ℓ').Lawful where
  get_set x v := by
    cases x with
    | inl a => exact h.get_set a v
    | inr b => exact h'.get_set b v
  set_set x v v' := by
    cases x with
    | inl a => exact congrArg Sum.inl (h.set_set a v v')
    | inr b => exact congrArg Sum.inr (h'.set_set b v v')
  set_get x v hx := by
    cases x with
    | inl a => exact congrArg Sum.inl (h.set_get a v hx)
    | inr b => exact congrArg Sum.inr (h'.set_get b v hx)
  set_of_get_eq_none x v hx := by
    cases x with
    | inl a => exact congrArg Sum.inl (h.set_of_get_eq_none a v hx)
    | inr b => exact congrArg Sum.inr (h'.set_of_get_eq_none b v hx)

theorem Lawful.option {ℓ : Lens α V} (h : ℓ.Lawful) : ℓ.option.Lawful where
  get_set o v := by
    cases o with
    | none => rfl
    | some a => exact h.get_set a v
  set_set o v v' := by
    cases o with
    | none => rfl
    | some a => exact congrArg some (h.set_set a v v')
  set_get o v ho := by
    cases o with
    | none => exact absurd ho (by simp [Lens.option])
    | some a => exact congrArg some (h.set_get a v ho)
  set_of_get_eq_none o v ho := by
    cases o with
    | none => rfl
    | some a => exact congrArg some (h.set_of_get_eq_none a v ho)

theorem Lawful.pi [DecidableEq ι] {ℓ : Lens γ V} (h : ℓ.Lawful) (i : ι) :
    (Lens.pi i ℓ).Lawful where
  get_set f v := by simp [Lens.pi, h.get_set]
  set_set f v v' := by simp [Lens.pi, h.set_set]
  set_get f v hf := by simp [Lens.pi, h.set_get _ _ hf]
  set_of_get_eq_none f v hf := by simp [Lens.pi, h.set_of_get_eq_none _ _ hf]

/-! #### Private helpers: reading and writing a joint field -/

private theorem pair_get_apply (ℓ : Lens α V) (ℓ' : Lens α W) (a : α) :
    (ℓ.pair ℓ').get a = (ℓ.get a).bind fun v => (ℓ'.get a).map fun w => (v, w) := rfl

private theorem pair_get_eq_some_iff {ℓ : Lens α V} {ℓ' : Lens α W} {a : α} {v : V} {w : W} :
    (ℓ.pair ℓ').get a = some (v, w) ↔ ℓ.get a = some v ∧ ℓ'.get a = some w := by
  rw [pair_get_apply]
  cases ℓ.get a <;> cases ℓ'.get a <;> simp

private theorem pair_get_eq_none_iff {ℓ : Lens α V} {ℓ' : Lens α W} {a : α} :
    (ℓ.pair ℓ').get a = none ↔ ℓ.get a = none ∨ ℓ'.get a = none := by
  rw [pair_get_apply]
  cases ℓ.get a <;> cases ℓ'.get a <;> simp

private theorem pair_set_of_get {ℓ : Lens α V} {ℓ' : Lens α W} {a : α} {v : V} {w : W}
    (h1 : ℓ.get a = some v) (h2 : ℓ'.get a = some w) (v' : V) (w' : W) :
    (ℓ.pair ℓ').set a (v', w') = ℓ.set (ℓ'.set a w') v' := by
  simp [Lens.pair, h1, h2]

private theorem pair_set_of_not {ℓ : Lens α V} {ℓ' : Lens α W} {a : α}
    (h : ℓ.get a = none ∨ ℓ'.get a = none) (p : V × W) : (ℓ.pair ℓ').set a p = a := by
  rcases h with h | h <;> simp [Lens.pair, h]

private theorem lens_ext {ℓ ℓ' : Lens α V} (hg : ∀ a, ℓ.get a = ℓ'.get a)
    (hs : ∀ a v, ℓ.set a v = ℓ'.set a v) : ℓ = ℓ' := by
  cases ℓ with
  | mk g s =>
    cases ℓ' with
    | mk g' s' =>
      have e1 : g = g' := funext fun a => hg a
      have e2 : s = s' := funext fun a => funext fun v => hs a v
      rw [e1, e2]

private theorem get_set_of_get {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a : α} {v : V}
    (ha : ℓ.get a = some v) (v' : V) : ℓ.get (ℓ.set a v') = some v' := by
  rw [hℓ.get_set, ha, Option.map_some]

private theorem set_injective {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a : α} {v : V}
    (ha : ℓ.get a = some v) : Function.Injective (ℓ.set a) := by
  intro v₁ v₂ h
  have h' := congrArg ℓ.get h
  rw [get_set_of_get hℓ ha v₁, get_set_of_get hℓ ha v₂] at h'
  exact Option.some.inj h'

/-- The joint field of two lawful independent fields is lawful. -/
theorem Lawful.pair {ℓ : Lens α V} {ℓ' : Lens α W} (h : ℓ.Lawful) (h' : ℓ'.Lawful)
    (hi : ℓ.Indep ℓ') : (ℓ.pair ℓ').Lawful := by
  refine ⟨fun a p => ?_, fun a p p' => ?_, fun a p hp => ?_, fun a p hp => ?_⟩
  · -- `get_set`
    obtain ⟨v₀, w₀⟩ := p
    cases h1 : ℓ.get a with
    | none =>
      rw [pair_set_of_not (ℓ' := ℓ') (Or.inl h1), pair_get_eq_none_iff (ℓ' := ℓ').2 (Or.inl h1),
        Option.map_none]
    | some v =>
      cases h2 : ℓ'.get a with
      | none =>
        rw [pair_set_of_not (ℓ := ℓ) (Or.inr h2), pair_get_eq_none_iff (ℓ := ℓ).2 (Or.inr h2),
          Option.map_none]
      | some w =>
        have h1' : ℓ.get (ℓ.set (ℓ'.set a w₀) v₀) = some v₀ := by
          rw [h.get_set, hi.get_left_set_right, h1, Option.map_some]
        have h2' : ℓ'.get (ℓ.set (ℓ'.set a w₀) v₀) = some w₀ := by
          rw [hi.get_right_set_left, h'.get_set, h2, Option.map_some]
        rw [pair_set_of_get h1 h2, pair_get_eq_some_iff.2 ⟨h1, h2⟩, Option.map_some]
        exact pair_get_eq_some_iff.2 ⟨h1', h2'⟩
  · -- `set_set`
    obtain ⟨v₀, w₀⟩ := p
    obtain ⟨v₁, w₁⟩ := p'
    cases h1 : ℓ.get a with
    | none =>
      rw [pair_set_of_not (ℓ' := ℓ') (Or.inl h1) (v₀, w₀),
        pair_set_of_not (ℓ' := ℓ') (Or.inl h1) (v₁, w₁)]
    | some v =>
      cases h2 : ℓ'.get a with
      | none =>
        rw [pair_set_of_not (ℓ := ℓ) (Or.inr h2) (v₀, w₀),
          pair_set_of_not (ℓ := ℓ) (Or.inr h2) (v₁, w₁)]
      | some w =>
        have h1' : ℓ.get (ℓ.set (ℓ'.set a w₀) v₀) = some v₀ := by
          rw [h.get_set, hi.get_left_set_right, h1, Option.map_some]
        have h2' : ℓ'.get (ℓ.set (ℓ'.set a w₀) v₀) = some w₀ := by
          rw [hi.get_right_set_left, h'.get_set, h2, Option.map_some]
        rw [pair_set_of_get h1 h2 v₀ w₀, pair_set_of_get h1' h2' v₁ w₁, pair_set_of_get h1 h2 v₁ w₁,
          ← hi.set_comm, h'.set_set, h.set_set]
  · -- `set_get`
    obtain ⟨v, w⟩ := p
    obtain ⟨h1, h2⟩ := pair_get_eq_some_iff.1 hp
    rw [pair_set_of_get h1 h2, h'.set_get a w h2, h.set_get a v h1]
  · -- `set_of_get_eq_none`
    exact pair_set_of_not (pair_get_eq_none_iff.1 hp) p

/-! ### Independence of the combinators -/

theorem Indep.symm {ℓ : Lens α V} {ℓ' : Lens α W} (h : ℓ.Indep ℓ') : ℓ'.Indep ℓ :=
  ⟨h.get_right_set_left, h.get_left_set_right, fun a w v => (h.set_comm a v w).symm⟩

theorem indep_empty (ℓ' : Lens α W) : (Lens.empty : Lens α V).Indep ℓ' :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Fields of different factors of a product are independent. -/
theorem indep_fst_snd (ℓ : Lens α V) (ℓ' : Lens β W) :
    (ℓ.fst (β := β)).Indep (ℓ'.snd (α := α)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Indep.fst {ℓ : Lens α V} {ℓ' : Lens α W} (h : ℓ.Indep ℓ') :
    (ℓ.fst (β := β)).Indep (ℓ'.fst (β := β)) :=
  ⟨fun p w => h.get_left_set_right p.1 w, fun p v => h.get_right_set_left p.1 v,
    fun p v w => Prod.ext (h.set_comm p.1 v w) rfl⟩

theorem Indep.snd {ℓ : Lens β V} {ℓ' : Lens β W} (h : ℓ.Indep ℓ') :
    (ℓ.snd (α := α)).Indep (ℓ'.snd (α := α)) :=
  ⟨fun p w => h.get_left_set_right p.2 w, fun p v => h.get_right_set_left p.2 v,
    fun p v w => Prod.ext rfl (h.set_comm p.2 v w)⟩

theorem Indep.sum {ℓ₁ : Lens α V} {ℓ₂ : Lens α W} {ℓ₁' : Lens β V} {ℓ₂' : Lens β W}
    (h : ℓ₁.Indep ℓ₂) (h' : ℓ₁'.Indep ℓ₂') : (ℓ₁.sum ℓ₁').Indep (ℓ₂.sum ℓ₂') where
  get_left_set_right x w := by
    cases x with
    | inl a => exact h.get_left_set_right a w
    | inr b => exact h'.get_left_set_right b w
  get_right_set_left x v := by
    cases x with
    | inl a => exact h.get_right_set_left a v
    | inr b => exact h'.get_right_set_left b v
  set_comm x v w := by
    cases x with
    | inl a => exact congrArg Sum.inl (h.set_comm a v w)
    | inr b => exact congrArg Sum.inr (h'.set_comm b v w)

theorem Indep.option {ℓ : Lens α V} {ℓ' : Lens α W} (h : ℓ.Indep ℓ') :
    ℓ.option.Indep ℓ'.option where
  get_left_set_right o w := by
    cases o with
    | none => rfl
    | some a => exact h.get_left_set_right a w
  get_right_set_left o v := by
    cases o with
    | none => rfl
    | some a => exact h.get_right_set_left a v
  set_comm o v w := by
    cases o with
    | none => rfl
    | some a => exact congrArg some (h.set_comm a v w)

/-- Two independent fields of the same coordinate. -/
theorem Indep.pi [DecidableEq ι] {ℓ : Lens γ V} {ℓ' : Lens γ W} (h : ℓ.Indep ℓ') (i : ι) :
    (Lens.pi i ℓ).Indep (Lens.pi i ℓ') where
  get_left_set_right f w := by simp [Lens.pi, h.get_left_set_right]
  get_right_set_left f v := by simp [Lens.pi, h.get_right_set_left]
  set_comm f v w := by simp [Lens.pi, h.set_comm]

/-- Fields of different coordinates are independent. -/
theorem indep_pi_of_ne [DecidableEq ι] {i j : ι} (hij : i ≠ j) (ℓ : Lens γ V) (ℓ' : Lens γ W) :
    (Lens.pi i ℓ).Indep (Lens.pi j ℓ') where
  get_left_set_right f w := by simp [Lens.pi, Function.update_of_ne hij]
  get_right_set_left f v := by simp [Lens.pi, Function.update_of_ne hij.symm]
  set_comm f v w := by
    simp only [Lens.pi, Function.update_of_ne hij, Function.update_of_ne hij.symm]
    exact Function.update_comm hij.symm _ _ f

/-- A joint field is independent of every field independent of both parts. -/
theorem Indep.pair_left {ℓ₁ : Lens α V} {ℓ₂ : Lens α W} {ℓ₃ : Lens α Y} (h₁ : ℓ₁.Indep ℓ₃)
    (h₂ : ℓ₂.Indep ℓ₃) : (ℓ₁.pair ℓ₂).Indep ℓ₃ := by
  refine ⟨fun a y => ?_, fun a p => ?_, fun a p y => ?_⟩
  · -- `get_left_set_right`
    rw [pair_get_apply, pair_get_apply, h₁.get_left_set_right, h₂.get_left_set_right]
  · -- `get_right_set_left`
    obtain ⟨v, w⟩ := p
    cases h1 : ℓ₁.get a with
    | none => rw [pair_set_of_not (ℓ' := ℓ₂) (Or.inl h1)]
    | some v₀ =>
      cases h2 : ℓ₂.get a with
      | none => rw [pair_set_of_not (ℓ := ℓ₁) (Or.inr h2)]
      | some w₀ =>
        rw [pair_set_of_get h1 h2, h₁.get_right_set_left, h₂.get_right_set_left]
  · -- `set_comm`
    obtain ⟨v, w⟩ := p
    have e1 : ℓ₁.get (ℓ₃.set a y) = ℓ₁.get a := h₁.get_left_set_right a y
    have e2 : ℓ₂.get (ℓ₃.set a y) = ℓ₂.get a := h₂.get_left_set_right a y
    cases h1 : ℓ₁.get a with
    | none =>
      rw [pair_set_of_not (ℓ' := ℓ₂) (Or.inl (e1.trans h1)),
        pair_set_of_not (ℓ' := ℓ₂) (Or.inl h1)]
    | some v₀ =>
      cases h2 : ℓ₂.get a with
      | none =>
        rw [pair_set_of_not (ℓ := ℓ₁) (Or.inr (e2.trans h2)),
          pair_set_of_not (ℓ := ℓ₁) (Or.inr h2)]
      | some w₀ =>
        rw [pair_set_of_get (e1.trans h1) (e2.trans h2), pair_set_of_get h1 h2, h₂.set_comm,
          h₁.set_comm]

theorem Indep.pair_right {ℓ₁ : Lens α V} {ℓ₂ : Lens α W} {ℓ₃ : Lens α Y} (h₁ : ℓ₁.Indep ℓ₂)
    (h₂ : ℓ₁.Indep ℓ₃) : ℓ₁.Indep (ℓ₂.pair ℓ₃) :=
  (h₁.symm.pair_left h₂.symm).symm

/-- `pair` commutes with `snd`. -/
theorem pair_snd (ℓ : Lens β V) (ℓ' : Lens β W) :
    (ℓ.snd (α := α)).pair (ℓ'.snd (α := α)) = (ℓ.pair ℓ').snd := by
  refine lens_ext (fun _ => rfl) (fun p q => ?_)
  obtain ⟨x, b⟩ := p
  obtain ⟨v, w⟩ := q
  show ((ℓ.snd (α := α)).pair (ℓ'.snd (α := α))).set (x, b) (v, w) =
    (x, (ℓ.pair ℓ').set b (v, w))
  cases h1 : ℓ.get b with
  | none =>
    rw [pair_set_of_not (ℓ := ℓ.snd) (ℓ' := ℓ'.snd) (a := (x, b)) (Or.inl h1),
      pair_set_of_not (ℓ' := ℓ') (Or.inl h1)]
  | some v₀ =>
    cases h2 : ℓ'.get b with
    | none =>
      rw [pair_set_of_not (ℓ := ℓ.snd) (ℓ' := ℓ'.snd) (a := (x, b)) (Or.inr h2),
        pair_set_of_not (ℓ := ℓ) (Or.inr h2)]
    | some w₀ =>
      rw [pair_set_of_get (ℓ := ℓ.snd) (ℓ' := ℓ'.snd) (a := (x, b)) h1 h2,
        pair_set_of_get h1 h2]
      rfl

/-! ### The operator carried by a field -/

section Op

variable [DecidableEq α]

/-- `ℓ.link a a' = some (v, v')` when `a` and `a'` carry the field, with values `v` and `v'`, and
`a'` is `a` with its field rewritten to `v'` (so `a, a'` agree off the field); otherwise
`none`. -/
def link (ℓ : Lens α V) (a a' : α) : Option (V × V) :=
  match ℓ.get a, ℓ.get a' with
  | some v, some v' => if ℓ.set a v' = a' then some (v, v') else none
  | _, _ => none

/-- The operator `A` on the field `ℓ`: the entry at `(a, a')` is `A v v'` when
`ℓ.link a a' = some (v, v')`, and `0` otherwise.  It is `A` on the field and `0` on the
configurations without the field (the zero convention of the module docstring). -/
def op (ℓ : Lens α V) (A : Matrix V V ℂ) : Matrix α α ℂ :=
  Matrix.of fun a a' => (ℓ.link a a').elim 0 fun p => A p.1 p.2

theorem op_apply (ℓ : Lens α V) (A : Matrix V V ℂ) (a a' : α) :
    ℓ.op A a a' = (ℓ.link a a').elim 0 fun p => A p.1 p.2 := rfl

theorem link_of_get {ℓ : Lens α V} {a a' : α} {v v' : V} (ha : ℓ.get a = some v)
    (ha' : ℓ.get a' = some v') :
    ℓ.link a a' = if ℓ.set a v' = a' then some (v, v') else none := by
  simp only [link, ha, ha']

theorem link_of_get_left_eq_none {ℓ : Lens α V} {a : α} (ha : ℓ.get a = none) (a' : α) :
    ℓ.link a a' = none := by
  cases h' : ℓ.get a' <;> simp [link, ha, h']

theorem link_of_get_right_eq_none {ℓ : Lens α V} {a' : α} (ha' : ℓ.get a' = none) (a : α) :
    ℓ.link a a' = none := by
  cases h : ℓ.get a <;> simp [link, h, ha']

/-- For a lawful field, `link a a' = some (v, v')` iff `a` carries the value `v` and `a'` is `a`
with the value `v'` written into the field. -/
theorem link_eq_some_iff {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a a' : α} {v v' : V} :
    ℓ.link a a' = some (v, v') ↔ ℓ.get a = some v ∧ ℓ.set a v' = a' := by
  constructor
  · intro hl
    cases ha : ℓ.get a with
    | none =>
      rw [link_of_get_left_eq_none ha] at hl
      simp at hl
    | some w =>
      cases ha' : ℓ.get a' with
      | none =>
        rw [link_of_get_right_eq_none ha'] at hl
        simp at hl
      | some w' =>
        rw [link_of_get ha ha'] at hl
        by_cases hs : ℓ.set a w' = a'
        · rw [if_pos hs] at hl
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨rfl, hs⟩
        · rw [if_neg hs] at hl
          simp at hl
  · rintro ⟨ha, rfl⟩
    have ha' : ℓ.get (ℓ.set a v') = some v' := by rw [hℓ.get_set, ha, Option.map_some]
    rw [link_of_get ha ha', if_pos rfl]

/-- For a lawful field, `link` is symmetric up to swapping the two values. -/
theorem link_swap {ℓ : Lens α V} (hℓ : ℓ.Lawful) (a a' : α) :
    ℓ.link a' a = (ℓ.link a a').map Prod.swap := by
  cases ha : ℓ.get a with
  | none => rw [link_of_get_left_eq_none ha, link_of_get_right_eq_none ha, Option.map_none]
  | some v =>
    cases ha' : ℓ.get a' with
    | none => rw [link_of_get_left_eq_none ha', link_of_get_right_eq_none ha', Option.map_none]
    | some v' =>
      rw [link_of_get ha ha', link_of_get ha' ha]
      have key : ℓ.set a' v = a ↔ ℓ.set a v' = a' := by
        constructor
        · intro h
          rw [← h, hℓ.set_set, hℓ.set_get a' v' ha']
        · intro h
          rw [← h, hℓ.set_set, hℓ.set_get a v ha]
      by_cases h : ℓ.set a v' = a'
      · rw [if_pos h, if_pos (key.2 h), Option.map_some, Prod.swap_prod_mk]
      · rw [if_neg h, if_neg (mt key.1 h), Option.map_none]

theorem op_apply_set {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a : α} {v : V} (ha : ℓ.get a = some v)
    (A : Matrix V V ℂ) (v' : V) : ℓ.op A a (ℓ.set a v') = A v v' := by
  rw [op_apply, (link_eq_some_iff hℓ).2 ⟨ha, rfl⟩]
  rfl

/-- The column version of `op_apply_set`. -/
private theorem op_apply_set_left {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a : α} {v : V}
    (ha : ℓ.get a = some v) (A : Matrix V V ℂ) (w : V) : ℓ.op A (ℓ.set a w) a = A w v := by
  have hl : ℓ.link (ℓ.set a w) a = some (w, v) := by
    rw [link_swap hℓ a (ℓ.set a w), (link_eq_some_iff hℓ (a' := ℓ.set a w) (v' := w)).2 ⟨ha, rfl⟩,
      Option.map_some, Prod.swap_prod_mk]
  rw [op_apply, hl]
  rfl

/-- The entry `(b, b')` vanishes unless `b'` is `b` with its field rewritten. -/
private theorem op_apply_eq_zero_of_forall {ℓ : Lens α V} (hℓ : ℓ.Lawful) {b b' : α}
    (h : ∀ w, ℓ.set b w ≠ b') (A : Matrix V V ℂ) : ℓ.op A b b' = 0 := by
  rw [op_apply]
  cases hl : ℓ.link b b' with
  | none => rfl
  | some p =>
    obtain ⟨p1, p2⟩ := p
    exact absurd ((link_eq_some_iff hℓ).1 hl).2 (h p2)

/-- The entry `(b, b')` vanishes unless `b` is `b'` with its field rewritten. -/
private theorem op_apply_eq_zero_of_forall' {ℓ : Lens α V} (hℓ : ℓ.Lawful) {b b' : α}
    (h : ∀ w, ℓ.set b' w ≠ b) (A : Matrix V V ℂ) : ℓ.op A b b' = 0 := by
  rw [op_apply]
  cases hl : ℓ.link b b' with
  | none => rfl
  | some p =>
    obtain ⟨p1, p2⟩ := p
    have h2 : ℓ.link b' b = some (p2, p1) := by
      rw [link_swap hℓ b b', hl, Option.map_some, Prod.swap_prod_mk]
    exact absurd ((link_eq_some_iff hℓ).1 h2).2 (h p1)

/-! #### Linearity (no hypothesis) -/

@[simp] theorem op_zero (ℓ : Lens α V) : ℓ.op (0 : Matrix V V ℂ) = 0 := by
  ext a a'
  simp only [op_apply, zero_apply]
  cases ℓ.link a a' <;> rfl

theorem op_add (ℓ : Lens α V) (A B : Matrix V V ℂ) : ℓ.op (A + B) = ℓ.op A + ℓ.op B := by
  ext a a'
  simp only [op_apply, add_apply]
  cases ℓ.link a a' <;> simp

theorem op_smul (ℓ : Lens α V) (c : ℂ) (A : Matrix V V ℂ) : ℓ.op (c • A) = c • ℓ.op A := by
  ext a a'
  simp only [op_apply, smul_apply]
  cases ℓ.link a a' <;> simp

theorem op_neg (ℓ : Lens α V) (A : Matrix V V ℂ) : ℓ.op (-A) = -ℓ.op A := by
  ext a a'
  simp only [op_apply, neg_apply]
  cases ℓ.link a a' <;> simp

theorem op_sub (ℓ : Lens α V) (A B : Matrix V V ℂ) : ℓ.op (A - B) = ℓ.op A - ℓ.op B := by
  ext a a'
  simp only [op_apply, sub_apply]
  cases ℓ.link a a' <;> simp

theorem op_sum {κ : Type*} (ℓ : Lens α V) (s : Finset κ) (A : κ → Matrix V V ℂ) :
    ℓ.op (∑ i ∈ s, A i) = ∑ i ∈ s, ℓ.op (A i) := by
  ext a a'
  simp only [op_apply, Matrix.sum_apply]
  cases ℓ.link a a' <;> simp

/-! #### Products and adjoints (lawful fields) -/

/-- Row expansion: on a configuration `a` with the field (value `v`),
`(ℓ.op A * M) a a'' = ∑ v', A v v' * M (ℓ.set a v') a''`. -/
theorem op_mul_apply_of_get [Fintype α] [Fintype V] {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a : α}
    {v : V} (ha : ℓ.get a = some v) (A : Matrix V V ℂ) (M : Matrix α α ℂ) (a'' : α) :
    (ℓ.op A * M) a a'' = ∑ v', A v v' * M (ℓ.set a v') a'' := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (ℓ.set a) (set_injective hℓ ha) _ _ ?_ ?_).symm
  · intro a' ha'
    have hz : ∀ w, ℓ.set a w ≠ a' := fun w hw => ha' ⟨w, hw⟩
    rw [op_apply_eq_zero_of_forall hℓ hz, zero_mul]
  · intro v'
    rw [op_apply_set hℓ ha]

theorem op_mul_apply_of_get_eq_none [Fintype α] {ℓ : Lens α V} {a : α} (ha : ℓ.get a = none)
    (A : Matrix V V ℂ) (M : Matrix α α ℂ) (a'' : α) : (ℓ.op A * M) a a'' = 0 := by
  simp [Matrix.mul_apply, op_apply, link_of_get_left_eq_none ha]

/-- Column expansion: on a configuration `a''` with the field (value `v''`),
`(M * ℓ.op A) a a'' = ∑ v', M a (ℓ.set a'' v') * A v' v''`. -/
theorem mul_op_apply_of_get [Fintype α] [Fintype V] {ℓ : Lens α V} (hℓ : ℓ.Lawful) {a'' : α}
    {v'' : V} (ha'' : ℓ.get a'' = some v'') (A : Matrix V V ℂ) (M : Matrix α α ℂ) (a : α) :
    (M * ℓ.op A) a a'' = ∑ v', M a (ℓ.set a'' v') * A v' v'' := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (ℓ.set a'') (set_injective hℓ ha'') _ _ ?_ ?_).symm
  · intro a' ha'
    have hz : ∀ w, ℓ.set a'' w ≠ a' := fun w hw => ha' ⟨w, hw⟩
    rw [op_apply_eq_zero_of_forall' hℓ hz, mul_zero]
  · intro v'
    rw [op_apply_set_left hℓ ha'']

theorem mul_op_apply_of_get_eq_none [Fintype α] {ℓ : Lens α V} {a'' : α}
    (ha'' : ℓ.get a'' = none) (A : Matrix V V ℂ) (M : Matrix α α ℂ) (a : α) :
    (M * ℓ.op A) a a'' = 0 := by
  simp [Matrix.mul_apply, op_apply, link_of_get_right_eq_none ha'']

/-- `ℓ.op` is multiplicative. -/
theorem op_mul [Fintype α] [Fintype V] {ℓ : Lens α V} (hℓ : ℓ.Lawful) (A B : Matrix V V ℂ) :
    ℓ.op (A * B) = ℓ.op A * ℓ.op B := by
  ext a a''
  cases ha : ℓ.get a with
  | none =>
    rw [op_mul_apply_of_get_eq_none ha, op_apply, link_of_get_left_eq_none ha, Option.elim_none]
  | some v =>
    rw [op_mul_apply_of_get hℓ ha]
    by_cases hw : ∃ w, ℓ.set a w = a''
    · obtain ⟨w, rfl⟩ := hw
      rw [op_apply_set hℓ ha, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [← hℓ.set_set a v' w, op_apply_set hℓ (get_set_of_get hℓ ha v')]
    · push Not at hw
      rw [op_apply_eq_zero_of_forall hℓ hw]
      refine (Finset.sum_eq_zero fun v' _ => ?_).symm
      have hz : ∀ w, ℓ.set (ℓ.set a v') w ≠ a'' := by
        intro w
        rw [hℓ.set_set]
        exact hw w
      rw [op_apply_eq_zero_of_forall hℓ hz, mul_zero]

/-- `ℓ.op` preserves adjoints. -/
theorem op_conjTranspose {ℓ : Lens α V} (hℓ : ℓ.Lawful) (A : Matrix V V ℂ) :
    (ℓ.op A)ᴴ = ℓ.op Aᴴ := by
  ext a a'
  rw [conjTranspose_apply, op_apply, op_apply, link_swap hℓ a a']
  cases ℓ.link a a' with
  | none => simp
  | some p => simp [conjTranspose_apply]

/-- `ℓ.op` preserves transposes. -/
theorem op_transpose {ℓ : Lens α V} (hℓ : ℓ.Lawful) (A : Matrix V V ℂ) :
    (ℓ.op A)ᵀ = ℓ.op Aᵀ := by
  ext a a'
  rw [transpose_apply, op_apply, op_apply, link_swap hℓ a a']
  cases ℓ.link a a' with
  | none => rfl
  | some p => rfl

theorem op_isHermitian {ℓ : Lens α V} (hℓ : ℓ.Lawful) {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    (ℓ.op A).IsHermitian := by
  show (ℓ.op A)ᴴ = ℓ.op A
  rw [op_conjTranspose hℓ, hA.eq]

/-! #### Independent fields -/

/-- Two fields that read and write the same data up to an equivalence of the value types carry
the same operators (up to that equivalence). -/
private theorem op_eq_op_submatrix {V₁ V₂ : Type*} {ℓ₁ : Lens α V₁} {ℓ₂ : Lens α V₂}
    (e : V₁ ≃ V₂) (hget : ∀ a, ℓ₂.get a = (ℓ₁.get a).map e)
    (hset : ∀ a x, ℓ₂.set a (e x) = ℓ₁.set a x) (B : Matrix V₂ V₂ ℂ) :
    ℓ₂.op B = ℓ₁.op (B.submatrix e e) := by
  have hl : ∀ a a', ℓ₂.link a a' = (ℓ₁.link a a').map (Prod.map e e) := by
    intro a a'
    cases h1 : ℓ₁.get a with
    | none =>
      have h1' : ℓ₂.get a = none := by rw [hget, h1, Option.map_none]
      rw [link_of_get_left_eq_none h1, link_of_get_left_eq_none h1', Option.map_none]
    | some x =>
      cases h2 : ℓ₁.get a' with
      | none =>
        have h2' : ℓ₂.get a' = none := by rw [hget, h2, Option.map_none]
        rw [link_of_get_right_eq_none h2, link_of_get_right_eq_none h2', Option.map_none]
      | some x' =>
        have h1' : ℓ₂.get a = some (e x) := by rw [hget, h1, Option.map_some]
        have h2' : ℓ₂.get a' = some (e x') := by rw [hget, h2, Option.map_some]
        rw [link_of_get h1 h2, link_of_get h1' h2', hset]
        by_cases hs : ℓ₁.set a x' = a'
        · rw [if_pos hs, if_pos hs, Option.map_some, Prod.map_apply]
        · rw [if_neg hs, if_neg hs, Option.map_none]
  ext a a'
  rw [op_apply, op_apply, hl]
  cases ℓ₁.link a a' with
  | none => rfl
  | some p => rfl

/-- `op_pair_kronecker` (stated here so that `op_commute` can use it). -/
private theorem op_pair_kronecker_aux [Fintype α] [Fintype V] [Fintype W] {ℓ : Lens α V}
    {ℓ' : Lens α W} (hℓ : ℓ.Lawful) (hℓ' : ℓ'.Lawful) (hi : ℓ.Indep ℓ') (A : Matrix V V ℂ)
    (B : Matrix W W ℂ) : (ℓ.pair ℓ').op (A ⊗ₖ B) = ℓ.op A * ℓ'.op B := by
  have hp : (ℓ.pair ℓ').Lawful := Lawful.pair hℓ hℓ' hi
  ext a a''
  cases ha : ℓ.get a with
  | none =>
    have hpa : (ℓ.pair ℓ').get a = none := pair_get_eq_none_iff.2 (Or.inl ha)
    rw [op_mul_apply_of_get_eq_none ha, op_apply, link_of_get_left_eq_none hpa, Option.elim_none]
  | some v =>
    rw [op_mul_apply_of_get hℓ ha]
    cases ha' : ℓ'.get a with
    | none =>
      have hpa : (ℓ.pair ℓ').get a = none := pair_get_eq_none_iff.2 (Or.inr ha')
      rw [op_apply, link_of_get_left_eq_none hpa, Option.elim_none]
      refine (Finset.sum_eq_zero fun v' _ => ?_).symm
      have hv' : ℓ'.get (ℓ.set a v') = none := by rw [hi.get_right_set_left, ha']
      rw [op_apply, link_of_get_left_eq_none hv', Option.elim_none, mul_zero]
    | some w =>
      have hpa : (ℓ.pair ℓ').get a = some (v, w) := pair_get_eq_some_iff.2 ⟨ha, ha'⟩
      by_cases hex : ∃ p, (ℓ.pair ℓ').set a p = a''
      · obtain ⟨⟨v'', w''⟩, rfl⟩ := hex
        rw [op_apply_set hp hpa, kronecker_apply, pair_set_of_get ha ha', hi.set_comm,
          Finset.sum_eq_single v'']
        · have hw'' : ℓ'.get (ℓ.set a v'') = some w := by rw [hi.get_right_set_left, ha']
          rw [op_apply_set hℓ' hw'']
        · intro v' _ hne
          have hz : ∀ w', ℓ'.set (ℓ.set a v') w' ≠ ℓ'.set (ℓ.set a v'') w'' := by
            intro w' hw'
            apply hne
            have h' := congrArg ℓ.get hw'
            rw [hi.get_left_set_right, hi.get_left_set_right, get_set_of_get hℓ ha,
              get_set_of_get hℓ ha] at h'
            exact Option.some.inj h'
          rw [op_apply_eq_zero_of_forall hℓ' hz, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ v'') h
      · push Not at hex
        rw [op_apply_eq_zero_of_forall hp hex]
        refine (Finset.sum_eq_zero fun v' _ => ?_).symm
        have hz : ∀ w', ℓ'.set (ℓ.set a v') w' ≠ a'' := by
          intro w' hw'
          apply hex (v', w')
          rw [pair_set_of_get ha ha', hi.set_comm]
          exact hw'
        rw [op_apply_eq_zero_of_forall hℓ' hz, mul_zero]

/-- `op_pair_swap` (stated here so that `op_commute` can use it). -/
private theorem op_pair_swap_aux {ℓ : Lens α V} {ℓ' : Lens α W} (hi : ℓ.Indep ℓ')
    (B : Matrix (W × V) (W × V) ℂ) :
    (ℓ'.pair ℓ).op B = (ℓ.pair ℓ').op (B.submatrix Prod.swap Prod.swap) := by
  refine op_eq_op_submatrix (Equiv.prodComm V W) (fun a => ?_) (fun a x => ?_) B
  · rw [pair_get_apply, pair_get_apply]
    cases ℓ.get a <;> cases ℓ'.get a <;> rfl
  · obtain ⟨v, w⟩ := x
    show (ℓ'.pair ℓ).set a (w, v) = (ℓ.pair ℓ').set a (v, w)
    cases h1 : ℓ.get a with
    | none =>
      rw [pair_set_of_not (ℓ := ℓ') (ℓ' := ℓ) (Or.inr h1),
        pair_set_of_not (ℓ := ℓ) (ℓ' := ℓ') (Or.inl h1)]
    | some v₀ =>
      cases h2 : ℓ'.get a with
      | none =>
        rw [pair_set_of_not (ℓ := ℓ') (ℓ' := ℓ) (Or.inl h2),
          pair_set_of_not (ℓ := ℓ) (ℓ' := ℓ') (Or.inr h2)]
      | some w₀ =>
        rw [pair_set_of_get h2 h1, pair_set_of_get h1 h2, hi.set_comm]

/-- Operators on independent fields commute. -/
theorem op_commute [Fintype α] [Fintype V] [Fintype W] {ℓ : Lens α V} {ℓ' : Lens α W}
    (hℓ : ℓ.Lawful) (hℓ' : ℓ'.Lawful) (hi : ℓ.Indep ℓ') (A : Matrix V V ℂ)
    (B : Matrix W W ℂ) : Commute (ℓ.op A) (ℓ'.op B) := by
  show ℓ.op A * ℓ'.op B = ℓ'.op B * ℓ.op A
  rw [← op_pair_kronecker_aux hℓ hℓ' hi, ← op_pair_kronecker_aux hℓ' hℓ hi.symm,
    op_pair_swap_aux hi]
  congr 1
  ext ⟨v, w⟩ ⟨v', w'⟩
  simp only [kronecker_apply, submatrix_apply, Prod.swap_prod_mk]
  exact mul_comm _ _

/-- Products over independent fields multiply out: `(A ⊗ B)` on the joint field is `A` on the
first times `B` on the second.  (No hypothesis on where the fields are present: both sides
vanish unless both fields are.) -/
theorem op_pair_kronecker [Fintype α] [Fintype V] [Fintype W] {ℓ : Lens α V} {ℓ' : Lens α W}
    (hℓ : ℓ.Lawful) (hℓ' : ℓ'.Lawful) (hi : ℓ.Indep ℓ') (A : Matrix V V ℂ) (B : Matrix W W ℂ) :
    (ℓ.pair ℓ').op (A ⊗ₖ B) = ℓ.op A * ℓ'.op B := by
  exact op_pair_kronecker_aux hℓ hℓ' hi A B

/-- Exchanging the two parts of a joint field exchanges the two tensor factors. -/
theorem op_pair_swap {ℓ : Lens α V} {ℓ' : Lens α W} (hi : ℓ.Indep ℓ')
    (B : Matrix (W × V) (W × V) ℂ) :
    (ℓ'.pair ℓ).op B = (ℓ.pair ℓ').op (B.submatrix Prod.swap Prod.swap) := by
  exact op_pair_swap_aux hi B

/-- Re-associating a joint field of three fields (for operators on three registers: combine with
`op_pair_kronecker`, `Lawful.pair` and `Indep.pair_left`). -/
theorem op_pair_assoc {ℓ₁ : Lens α V} {ℓ₂ : Lens α W} {ℓ₃ : Lens α Y} (h₁₃ : ℓ₁.Indep ℓ₃)
    (h₂₃ : ℓ₂.Indep ℓ₃) (M : Matrix (V × W × Y) (V × W × Y) ℂ) :
    (ℓ₁.pair (ℓ₂.pair ℓ₃)).op M =
      ((ℓ₁.pair ℓ₂).pair ℓ₃).op (M.submatrix (Equiv.prodAssoc V W Y) (Equiv.prodAssoc V W Y)) := by
  refine op_eq_op_submatrix (Equiv.prodAssoc V W Y) (fun a => ?_) (fun a x => ?_) M
  · simp only [pair_get_apply]
    cases ℓ₁.get a <;> cases ℓ₂.get a <;> cases ℓ₃.get a <;> rfl
  · obtain ⟨⟨v, w⟩, y⟩ := x
    show (ℓ₁.pair (ℓ₂.pair ℓ₃)).set a (v, w, y) = ((ℓ₁.pair ℓ₂).pair ℓ₃).set a ((v, w), y)
    cases h1 : ℓ₁.get a with
    | none =>
      rw [pair_set_of_not (ℓ := ℓ₁) (ℓ' := ℓ₂.pair ℓ₃) (Or.inl h1),
        pair_set_of_not (ℓ := ℓ₁.pair ℓ₂) (ℓ' := ℓ₃)
          (Or.inl (pair_get_eq_none_iff.2 (Or.inl h1)))]
    | some v₀ =>
      cases h2 : ℓ₂.get a with
      | none =>
        rw [pair_set_of_not (ℓ := ℓ₁) (ℓ' := ℓ₂.pair ℓ₃)
            (Or.inr (pair_get_eq_none_iff.2 (Or.inl h2))),
          pair_set_of_not (ℓ := ℓ₁.pair ℓ₂) (ℓ' := ℓ₃)
            (Or.inl (pair_get_eq_none_iff.2 (Or.inr h2)))]
      | some w₀ =>
        cases h3 : ℓ₃.get a with
        | none =>
          rw [pair_set_of_not (ℓ := ℓ₁) (ℓ' := ℓ₂.pair ℓ₃)
              (Or.inr (pair_get_eq_none_iff.2 (Or.inr h3))),
            pair_set_of_not (ℓ := ℓ₁.pair ℓ₂) (ℓ' := ℓ₃) (Or.inr h3)]
        | some y₀ =>
          have h1' : ℓ₁.get (ℓ₃.set a y) = some v₀ := by rw [h₁₃.get_left_set_right, h1]
          have h2' : ℓ₂.get (ℓ₃.set a y) = some w₀ := by rw [h₂₃.get_left_set_right, h2]
          rw [pair_set_of_get h1 (pair_get_eq_some_iff.2 ⟨h2, h3⟩), pair_set_of_get h2 h3,
            pair_set_of_get (pair_get_eq_some_iff.2 ⟨h1, h2⟩) h3, pair_set_of_get h1' h2']

/-! #### Products of configuration types -/

/-- A field of the first factor: `ℓ.op A ⊗ 1`. -/
theorem op_fst [DecidableEq β] (ℓ : Lens α V) (A : Matrix V V ℂ) :
    (ℓ.fst (β := β)).op A = ℓ.op A ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [kronecker_apply, op_apply, op_apply, one_apply]
  cases h1 : ℓ.get a with
  | none =>
    rw [link_of_get_left_eq_none (ℓ := ℓ.fst (β := β)) (a := (a, b)) h1,
      link_of_get_left_eq_none h1]
    simp
  | some v =>
    cases h2 : ℓ.get a' with
    | none =>
      rw [link_of_get_right_eq_none (ℓ := ℓ.fst (β := β)) (a' := (a', b')) h2,
        link_of_get_right_eq_none h2]
      simp
    | some v' =>
      rw [link_of_get (ℓ := ℓ.fst (β := β)) (a := (a, b)) (a' := (a', b')) h1 h2,
        link_of_get h1 h2]
      by_cases hs : ℓ.set a v' = a' <;> by_cases hb : b = b' <;> simp [Lens.fst, hs, hb]

/-- A field of the second factor: `1 ⊗ ℓ.op A`. -/
theorem op_snd [DecidableEq β] (ℓ : Lens β V) (A : Matrix V V ℂ) :
    (ℓ.snd (α := α)).op A = (1 : Matrix α α ℂ) ⊗ₖ ℓ.op A := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [kronecker_apply, op_apply, op_apply, one_apply]
  cases h1 : ℓ.get b with
  | none =>
    rw [link_of_get_left_eq_none (ℓ := ℓ.snd (α := α)) (a := (a, b)) h1,
      link_of_get_left_eq_none h1]
    simp
  | some v =>
    cases h2 : ℓ.get b' with
    | none =>
      rw [link_of_get_right_eq_none (ℓ := ℓ.snd (α := α)) (a' := (a', b')) h2,
        link_of_get_right_eq_none h2]
      simp
    | some v' =>
      rw [link_of_get (ℓ := ℓ.snd (α := α)) (a := (a, b)) (a' := (a', b')) h1 h2,
        link_of_get h1 h2]
      by_cases hs : ℓ.set b v' = b' <;> by_cases ha : a = a' <;> simp [Lens.snd, hs, ha]

theorem op_pair_snd [DecidableEq β] (ℓ : Lens β V) (ℓ' : Lens β W)
    (B : Matrix (V × W) (V × W) ℂ) :
    ((ℓ.snd (α := α)).pair (ℓ'.snd (α := α))).op B = (1 : Matrix α α ℂ) ⊗ₖ (ℓ.pair ℓ').op B := by
  rw [pair_snd, op_snd]

@[simp] theorem op_empty (A : Matrix V V ℂ) : (Lens.empty : Lens α V).op A = 0 := by
  ext a a'
  simp [op_apply, link, Lens.empty]

@[simp] theorem op_whole [DecidableEq V] (A : Matrix V V ℂ) : (Lens.whole : Lens V V).op A = A := by
  ext v v'
  simp [op_apply, link, Lens.whole]

end Op

end Lens

end

end Indefinite.TC
