import Indefinite.TCSectors
import Indefinite.TCRegistersA

/-!
# Tier C shared layer: the data registers of the purified model (`TCRegisters`)

**Paper.** Section 3.  `sec:paths`, eq. `(private)`: a box called on an outward trip stores its
input in a register `u` and creates a fresh register `v` in a Bell pair with its output; on the
return trip the two registers exchange roles.  The reference `R` is Bell-paired with the input
data, and `F` denotes the final data.  `sec:causal` tests the three Bell pairs
`Φ_{F u_s} Φ_{v_s v_t} Φ_{R u_t}` and expands `Φ_{F u} - I/N = N⁻¹ ∑_{H ≠ I} H_F H_uᵀ`
(eq. `(paulis)`).  Appendices B (`app:force`), D (`app:weights`) and E (`app:sampling`) use
the same registers (`J_s(R)`, `E_{st} = R_s Φ_{v_s v_t} R_s`, `x_s H_{u_s} Y_{v_s}ᵀ`, …).

**Plan.** Tier C outline 3.3 ("Registers": `Env`, `HasData`, `Addr`, `op1`, `op2`, on
LC's environment type), 5.1 (row `TCRegisters`), resolution R6 and Part 9 item 3 ("`TCRegisters`
is the single data-register API" of the lower bounds).  Source sections:
lower-bound appendix outline 5.1 (`LAppRegisters`) and lower-bound outline D3 (input and fresh
registers of a slot), D5 (the purified model `Ω = (Fin D × Mem) × Ref × (Fin L → Option E)`) and
5.2 (`LCPurified`).  The generic layer (partial fields `Lens` and the operator `Lens.op`) is in
`TCRegistersA`, which this file re-exports; consumers (`TCRegisterOps`, `LCPurified`) import
this file only.

## Contents

* `Env L Lab = Fin L → Option Lab` (LC's environment component of `Omega`: slot `j` is blank,
  `none`, until its call has happened, then holds the call's label) and `Env.blank`;
  `Cfg X R L Lab = X × R × Env L Lab` (LC's `Omega` is `Cfg (Fin D × Mem) R L (LA ⊕ LB)`, its
  `OmegaOut` is `Cfg (Out × Junk) R L (LA ⊕ LB)`).
* `HasData Lab k`: the input and output data fields of a label (lawful and independent); the
  instance on `LA ⊕ LB`.
* `Addr L = out | ref | slotIn s | slotOut s`.
* `Regs Ω L k`: a register layout on a configuration type `Ω`: a lawful partial field of type
  `Dat k` for every address, distinct addresses independent.  The operators `ℛ.op1 a A` (`A` on
  register `a`) and `ℛ.op2 a b B` (`B` on the pair of registers `(a, b)`), with linearity,
  multiplication, adjoint, swap and commutation lemmas, the product rule
  `op1 a A * op1 b B = op2 a b (A ⊗ₖ B)` (`op1_mul_op1`) and the mixed products
  `op2_mul_op1_left/right`, `op1_mul_op2_left/right` (for example
  `B_{ab} A_a = (B (A ⊗ 1))_{ab}`).  Operators on three registers: `Lens.op_pair_assoc`,
  `Lens.op_pair_kronecker` on `ℛ.lens`.
* The layouts of the purified model: `Regs.refEnv` on `R × Env L Lab` (LC's coefficient space
  `Ref k × Labels`; there is no output register there) and `Regs.cfg` on `Cfg X R L Lab`; the
  output register is a lawful field of `X` (for `X = Fin D × Mem`, `S.lens.fst`, where
  `Sectors.lens` is the data of the target), the reference register a lawful field of `R`.
  Lemmas: the fields at every address (`cfg_get_*`, `cfg_set_*`), and the locality of the
  operators (`cfg_op1_out`, `cfg_op1_of_ne_out`, `cfg_op2_of_ne_out`, `refEnv_op1_*`).
* `Sectors.lens`, `Sectors.lens_op : S.lens.op A = S.coreOp 1 1 A` and
  `Sectors.dataOp_eq_lens_op : S.dataOp A = S.lens.op A + S.unusedProj`.

## Conventions

* **Zero convention** (`TCRegistersA`): `op1 a A` is `A` on the data of register `a` and `0` on
  the configurations where register `a` holds no data (a blank slot, a label without data, an
  unused level of the target).  `op1 a` and `op2 a b` (`a ≠ b`) are linear, multiplicative and
  `*`-preserving; `op1 a 1` is the projector onto the configurations where `a` is present, and
  `op2 a b 1 = op1 a 1 * op1 b 1` (`op2_one`).  The source plan's `op1_eq_op2_left`
  (`op1 a A = op2 a b (A ⊗ₖ 1)`) holds only where `b` is present whenever `a` is, so it carries
  that hypothesis.  Likewise an identity whose left side involves a register `c` that its right
  side does not (for example `Φ_{ab} Φ_{bc} Φ_{ab} = N⁻¹ Φ_{ab}` in `TCRegisterOps`) holds with
  the presence projector `op1 c 1` on the right, or under a presence hypothesis.
* **Roles of the slot registers** (LC D3): `slotIn s` is the register `I_s` in which the box
  called at slot `s` stored its input (`u_s` on an outward trip, `v_s` on a return), and
  `slotOut s` is the fresh register `O_s` that the box Bell-paired with its output (`v_s` on an
  outward trip, `u_s` on a return).  For LC's labels `tagP j v` (outward) the input field is `j`
  and the output field `v`; for `tagC u a` (return) they are `u` and `a`.  LApp's `Ireg s` and
  `Oreg s` are `slotIn s` and `slotOut s`.
* `op2 a a B` is not meaningful; every statement about `op2 a b` assumes `a ≠ b` where needed.

## Proof route

Everything about `op1`, `op2` is a one-line consequence of `TCRegistersA` (`Lens.op_*`, with
`ℛ.lawful`, `ℛ.indep` and `Regs.pair_lawful`).  The open lemmas here:
* `op1_eq_op2_left`/`_right`: by `op1_mul_op1` the right side is `op1 a A * op1 b 1`; compare
  entries with `Lens.mul_op_apply_of_get` and `Lens.mul_op_apply_of_get_eq_none`, using the
  hypothesis on the configurations where `b` is absent.
* the mixed products: `op2 a b B = op2 a b B * (op1 a 1 * op1 b 1)` (`op2_one`, `op2_mul`), then
  `op1_commute`, `op1_mul` and `op1_mul_op1` give
  `op2 a b B * op1 a A = op2 a b B * op2 a b (A ⊗ₖ 1)`, and `op2_mul` closes; the `op1 * op2`
  versions follow by taking adjoints (`op1_conjTranspose`, `op2_conjTranspose`,
  `conjTranspose_kronecker`).
* `Sectors.lens_op`: entrywise over `S.lvl_or_unusedLvl` (`Lens.link_of_get`, `setData_lvl`,
  `lvl_inj`, `coreOp_apply_lvl_lvl`, `one_apply`, and `coreOp_apply_unusedLvl_left/right`).
-/

open scoped Kronecker
open Matrix

namespace Indefinite.TC

noncomputable section

/-! ### Environments and configurations -/

/-- The environment of a run with `L` slots: slot `j` holds `none` (blank: the call at slot `j`
has not happened yet) or `some l`, the label (Kraus index) of that call.  This is LC's
environment component of `Omega` (master plan 3.3). -/
abbrev Env (L : ℕ) (Lab : Type*) := Fin L → Option Lab

/-- The blank environment: no call has happened yet. -/
def Env.blank {L : ℕ} {Lab : Type*} : Env L Lab := fun _ => none

/-- Configurations of the purified model: a system `X` (`Fin D × Mem` during the run,
`Out × Junk` at the end), a reference `R` and the environment.  LC's `Omega` is
`Cfg (Fin D × Mem) R L (LA ⊕ LB)`. -/
abbrev Cfg (X R : Type*) (L : ℕ) (Lab : Type*) := X × R × Env L Lab

/-! ### Labels that carry data -/

/-- The data fields of a label (Kraus index) of a box: the *input* field (the register in which
the box stored its input) and the *output* field (the fresh register Bell-paired with the box's
output).  Labels without data (for example `bot`, `unused`, flags) have neither field.  Both
fields are lawful and they are independent. -/
class HasData (Lab : Type*) (k : ℕ) where
  /-- The input field `I` of a label. -/
  inField : Lens Lab (Dat k)
  /-- The output field `O` of a label. -/
  outField : Lens Lab (Dat k)
  inField_lawful : inField.Lawful
  outField_lawful : outField.Lawful
  indep : inField.Indep outField

/-- The labels of two boxes, `LA ⊕ LB` (LC's `Lab LA LB`). -/
instance instHasDataSum {LA LB : Type*} {k : ℕ} [HasData LA k] [HasData LB k] :
    HasData (LA ⊕ LB) k where
  inField := (HasData.inField (Lab := LA) (k := k)).sum (HasData.inField (Lab := LB) (k := k))
  outField := (HasData.outField (Lab := LA) (k := k)).sum (HasData.outField (Lab := LB) (k := k))
  inField_lawful := Lens.Lawful.sum (HasData.inField_lawful (Lab := LA) (k := k))
    (HasData.inField_lawful (Lab := LB) (k := k))
  outField_lawful := Lens.Lawful.sum (HasData.outField_lawful (Lab := LA) (k := k))
    (HasData.outField_lawful (Lab := LB) (k := k))
  indep := Lens.Indep.sum (HasData.indep (Lab := LA) (k := k)) (HasData.indep (Lab := LB) (k := k))

/-! ### Addresses -/

/-- The addresses of the `n`-level data registers of a run with `L` slots. -/
inductive Addr (L : ℕ)
  /-- The output data `F`: the data of the target (through the sector decomposition). -/
  | out
  /-- The reference data `R`, Bell-paired with the input data. -/
  | ref
  /-- The input register `I_s` of slot `s` (where the box stored its input). -/
  | slotIn (s : Fin L)
  /-- The fresh register `O_s` of slot `s` (Bell-paired with the box's output). -/
  | slotOut (s : Fin L)
  deriving DecidableEq, Fintype

/-! ### A helper on presence projectors -/

namespace TCRegistersAux

/-- If the field `ℓb` is present wherever `ℓa` is, then the presence projector of `ℓb` does
not change the operators of `ℓa` (multiplying on the right). -/
theorem op_mul_op_one_of_presence {Ω V : Type*} [DecidableEq Ω] [Fintype Ω] [Fintype V]
    [DecidableEq V] {ℓa ℓb : Lens Ω V} (hb : ℓb.Lawful)
    (h : ∀ ω, ℓa.get ω ≠ none → ℓb.get ω ≠ none) (A : Matrix V V ℂ) :
    ℓa.op A * ℓb.op 1 = ℓa.op A := by
  ext ω ω''
  cases hω : ℓb.get ω'' with
  | none =>
    have ha : ℓa.get ω'' = none := by
      by_contra hne
      exact h ω'' hne hω
    rw [Lens.mul_op_apply_of_get_eq_none hω, Lens.op_apply, Lens.link_of_get_right_eq_none ha,
      Option.elim_none]
  | some w =>
    rw [Lens.mul_op_apply_of_get hb hω, Finset.sum_eq_single w]
    · rw [Matrix.one_apply_eq, mul_one, hb.set_get ω'' w hω]
    · intro v' _ hv'
      rw [Matrix.one_apply_ne hv', mul_zero]
    · intro hw
      exact absurd (Finset.mem_univ w) hw

end TCRegistersAux

/-! ### Register layouts -/

/-- A register layout on the configurations `Ω` of a run with `L` slots and `n = 2^k`-level
data: a lawful partial field of type `Dat k` for every address, distinct addresses being
independent. -/
structure Regs (Ω : Type*) (L k : ℕ) where
  /-- The field of each address. -/
  lens : Addr L → Lens Ω (Dat k)
  lawful : ∀ a, (lens a).Lawful
  indep : ∀ a b, a ≠ b → (lens a).Indep (lens b)

namespace Regs

variable {Ω : Type*} [DecidableEq Ω] {L k : ℕ} (ℛ : Regs Ω L k)

/-- `A` on register `a` (`A_a` in the paper); `0` where `a` holds no data. -/
def op1 (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) : Matrix Ω Ω ℂ :=
  (ℛ.lens a).op A

/-- `B` on the pair of registers `(a, b)` (for example `Φ_{ab}`); `0` where `a` or `b` holds no
data.  Meaningful for `a ≠ b`. -/
def op2 (a b : Addr L) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) : Matrix Ω Ω ℂ :=
  ((ℛ.lens a).pair (ℛ.lens b)).op B

theorem op1_apply (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) (ω ω' : Ω) :
    ℛ.op1 a A ω ω' = ((ℛ.lens a).link ω ω').elim 0 fun p => A p.1 p.2 := rfl

theorem op2_apply (a b : Addr L) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) (ω ω' : Ω) :
    ℛ.op2 a b B ω ω' = (((ℛ.lens a).pair (ℛ.lens b)).link ω ω').elim 0 fun p => B p.1 p.2 :=
  rfl

omit [DecidableEq Ω] in
/-- The joint field of two distinct registers is lawful. -/
theorem pair_lawful {a b : Addr L} (hab : a ≠ b) : ((ℛ.lens a).pair (ℛ.lens b)).Lawful :=
  (ℛ.lawful a).pair (ℛ.lawful b) (ℛ.indep a b hab)

/-! #### `op1` -/

@[simp] theorem op1_zero (a : Addr L) : ℛ.op1 a 0 = 0 :=
  Lens.op_zero _

theorem op1_add (a : Addr L) (A B : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a (A + B) = ℛ.op1 a A + ℛ.op1 a B :=
  Lens.op_add _ A B

theorem op1_smul (a : Addr L) (c : ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a (c • A) = c • ℛ.op1 a A :=
  Lens.op_smul _ c A

theorem op1_neg (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) : ℛ.op1 a (-A) = -ℛ.op1 a A :=
  Lens.op_neg _ A

theorem op1_sub (a : Addr L) (A B : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a (A - B) = ℛ.op1 a A - ℛ.op1 a B :=
  Lens.op_sub _ A B

theorem op1_sum {κ : Type*} (a : Addr L) (s : Finset κ) (A : κ → Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a (∑ i ∈ s, A i) = ∑ i ∈ s, ℛ.op1 a (A i) :=
  Lens.op_sum _ s A

theorem op1_mul [Fintype Ω] (a : Addr L) (A B : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a (A * B) = ℛ.op1 a A * ℛ.op1 a B :=
  Lens.op_mul (ℛ.lawful a) A B

theorem op1_conjTranspose (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    (ℛ.op1 a A)ᴴ = ℛ.op1 a Aᴴ :=
  Lens.op_conjTranspose (ℛ.lawful a) A

theorem op1_transpose (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    (ℛ.op1 a A)ᵀ = ℛ.op1 a Aᵀ :=
  Lens.op_transpose (ℛ.lawful a) A

theorem op1_isHermitian (a : Addr L) {A : Matrix (Dat k) (Dat k) ℂ} (hA : A.IsHermitian) :
    (ℛ.op1 a A).IsHermitian :=
  Lens.op_isHermitian (ℛ.lawful a) hA

/-- Operators on different registers commute. -/
theorem op1_commute [Fintype Ω] {a b : Addr L} (hab : a ≠ b) (A B : Matrix (Dat k) (Dat k) ℂ) :
    Commute (ℛ.op1 a A) (ℛ.op1 b B) :=
  Lens.op_commute (ℛ.lawful a) (ℛ.lawful b) (ℛ.indep a b hab) A B

/-- The product rule: `A_a B_b = (A ⊗ B)_{ab}` for distinct registers (no hypothesis on where
the registers are present). -/
theorem op1_mul_op1 [Fintype Ω] {a b : Addr L} (hab : a ≠ b) (A B : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a A * ℛ.op1 b B = ℛ.op2 a b (A ⊗ₖ B) :=
  (Lens.op_pair_kronecker (ℛ.lawful a) (ℛ.lawful b) (ℛ.indep a b hab) A B).symm

/-- `op2 a b 1` is the projector onto the configurations where both registers are present. -/
theorem op2_one [Fintype Ω] {a b : Addr L} (hab : a ≠ b) :
    ℛ.op2 a b 1 = ℛ.op1 a 1 * ℛ.op1 b 1 := by
  rw [op1_mul_op1 ℛ hab, one_kronecker_one]

/-- `op1 a A = op2 a b (A ⊗ 1)` where register `b` is present whenever register `a` is (the
source plan's `op1_eq_op2_left`, with the hypothesis that the zero convention needs). -/
theorem op1_eq_op2_left [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (h : ∀ ω, (ℛ.lens a).get ω ≠ none → (ℛ.lens b).get ω ≠ none)
    (A : Matrix (Dat k) (Dat k) ℂ) : ℛ.op1 a A = ℛ.op2 a b (A ⊗ₖ 1) := by
  rw [← op1_mul_op1 ℛ hab]
  exact (TCRegistersAux.op_mul_op_one_of_presence (ℛ.lawful b) h A).symm

/-- `op1 b A = op2 a b (1 ⊗ A)` where register `a` is present whenever register `b` is. -/
theorem op1_eq_op2_right [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (h : ∀ ω, (ℛ.lens b).get ω ≠ none → (ℛ.lens a).get ω ≠ none)
    (A : Matrix (Dat k) (Dat k) ℂ) : ℛ.op1 b A = ℛ.op2 a b (1 ⊗ₖ A) := by
  rw [← op1_mul_op1 ℛ hab, (ℛ.op1_commute hab 1 A).eq]
  exact (TCRegistersAux.op_mul_op_one_of_presence (ℛ.lawful a) h A).symm

/-! #### `op2` -/

@[simp] theorem op2_zero (a b : Addr L) : ℛ.op2 a b 0 = 0 :=
  Lens.op_zero _

theorem op2_add (a b : Addr L) (B B' : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 a b (B + B') = ℛ.op2 a b B + ℛ.op2 a b B' :=
  Lens.op_add _ B B'

theorem op2_smul (a b : Addr L) (c : ℂ) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 a b (c • B) = c • ℛ.op2 a b B :=
  Lens.op_smul _ c B

theorem op2_neg (a b : Addr L) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 a b (-B) = -ℛ.op2 a b B :=
  Lens.op_neg _ B

theorem op2_sub (a b : Addr L) (B B' : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 a b (B - B') = ℛ.op2 a b B - ℛ.op2 a b B' :=
  Lens.op_sub _ B B'

theorem op2_sum {κ : Type*} (a b : Addr L) (s : Finset κ)
    (B : κ → Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 a b (∑ i ∈ s, B i) = ∑ i ∈ s, ℛ.op2 a b (B i) :=
  Lens.op_sum _ s B

theorem op2_mul [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (B B' : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 a b (B * B') = ℛ.op2 a b B * ℛ.op2 a b B' :=
  Lens.op_mul (ℛ.pair_lawful hab) B B'

theorem op2_conjTranspose {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) : (ℛ.op2 a b B)ᴴ = ℛ.op2 a b Bᴴ :=
  Lens.op_conjTranspose (ℛ.pair_lawful hab) B

theorem op2_transpose {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) : (ℛ.op2 a b B)ᵀ = ℛ.op2 a b Bᵀ :=
  Lens.op_transpose (ℛ.pair_lawful hab) B

theorem op2_isHermitian {a b : Addr L} (hab : a ≠ b)
    {B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ} (hB : B.IsHermitian) :
    (ℛ.op2 a b B).IsHermitian :=
  Lens.op_isHermitian (ℛ.pair_lawful hab) hB

/-- Exchanging the two registers exchanges the two tensor factors. -/
theorem op2_swap {a b : Addr L} (hab : a ≠ b) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op2 b a B = ℛ.op2 a b (B.submatrix Prod.swap Prod.swap) :=
  Lens.op_pair_swap (ℛ.indep a b hab) B

/-! #### Mixed products (no hypothesis on where the registers are present) -/

/-- `B_{ab} A_a = (B (A ⊗ 1))_{ab}`. -/
theorem op2_mul_op1_left [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op2 a b B * ℛ.op1 a A = ℛ.op2 a b (B * (A ⊗ₖ 1)) := by
  have hB : ℛ.op2 a b B = ℛ.op2 a b B * (ℛ.op1 a 1 * ℛ.op1 b 1) := by
    rw [← op2_one ℛ hab, ← op2_mul ℛ hab, mul_one]
  calc ℛ.op2 a b B * ℛ.op1 a A
      = ℛ.op2 a b B * (ℛ.op1 a 1 * ℛ.op1 b 1) * ℛ.op1 a A := by rw [← hB]
    _ = ℛ.op2 a b B * ((ℛ.op1 a 1 * ℛ.op1 a A) * ℛ.op1 b 1) := by
        simp only [mul_assoc]
        rw [(ℛ.op1_commute hab.symm 1 A).eq]
    _ = ℛ.op2 a b B * ℛ.op2 a b (A ⊗ₖ 1) := by
        rw [← op1_mul, one_mul, op1_mul_op1 ℛ hab]
    _ = ℛ.op2 a b (B * (A ⊗ₖ 1)) := (op2_mul ℛ hab B _).symm

/-- `B_{ab} A_b = (B (1 ⊗ A))_{ab}`. -/
theorem op2_mul_op1_right [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op2 a b B * ℛ.op1 b A = ℛ.op2 a b (B * (1 ⊗ₖ A)) := by
  have hB : ℛ.op2 a b B = ℛ.op2 a b B * (ℛ.op1 a 1 * ℛ.op1 b 1) := by
    rw [← op2_one ℛ hab, ← op2_mul ℛ hab, mul_one]
  calc ℛ.op2 a b B * ℛ.op1 b A
      = ℛ.op2 a b B * (ℛ.op1 a 1 * ℛ.op1 b 1) * ℛ.op1 b A := by rw [← hB]
    _ = ℛ.op2 a b B * (ℛ.op1 a 1 * (ℛ.op1 b 1 * ℛ.op1 b A)) := by
        simp only [mul_assoc]
    _ = ℛ.op2 a b B * ℛ.op2 a b (1 ⊗ₖ A) := by
        rw [← op1_mul, one_mul, op1_mul_op1 ℛ hab]
    _ = ℛ.op2 a b (B * (1 ⊗ₖ A)) := (op2_mul ℛ hab B _).symm

/-- `A_a B_{ab} = ((A ⊗ 1) B)_{ab}`. -/
theorem op1_mul_op2_left [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (A : Matrix (Dat k) (Dat k) ℂ) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op1 a A * ℛ.op2 a b B = ℛ.op2 a b ((A ⊗ₖ 1) * B) := by
  have hB : ℛ.op2 a b B = (ℛ.op1 a 1 * ℛ.op1 b 1) * ℛ.op2 a b B := by
    rw [← op2_one ℛ hab, ← op2_mul ℛ hab, one_mul]
  calc ℛ.op1 a A * ℛ.op2 a b B
      = ℛ.op1 a A * ((ℛ.op1 a 1 * ℛ.op1 b 1) * ℛ.op2 a b B) := by rw [← hB]
    _ = ((ℛ.op1 a A * ℛ.op1 a 1) * ℛ.op1 b 1) * ℛ.op2 a b B := by
        simp only [mul_assoc]
    _ = ℛ.op2 a b (A ⊗ₖ 1) * ℛ.op2 a b B := by
        rw [← op1_mul, mul_one, op1_mul_op1 ℛ hab]
    _ = ℛ.op2 a b ((A ⊗ₖ 1) * B) := (op2_mul ℛ hab _ B).symm

/-- `A_b B_{ab} = ((1 ⊗ A) B)_{ab}`. -/
theorem op1_mul_op2_right [Fintype Ω] {a b : Addr L} (hab : a ≠ b)
    (A : Matrix (Dat k) (Dat k) ℂ) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.op1 b A * ℛ.op2 a b B = ℛ.op2 a b ((1 ⊗ₖ A) * B) := by
  have hB : ℛ.op2 a b B = (ℛ.op1 a 1 * ℛ.op1 b 1) * ℛ.op2 a b B := by
    rw [← op2_one ℛ hab, ← op2_mul ℛ hab, one_mul]
  calc ℛ.op1 b A * ℛ.op2 a b B
      = ℛ.op1 b A * ((ℛ.op1 a 1 * ℛ.op1 b 1) * ℛ.op2 a b B) := by rw [← hB]
    _ = (ℛ.op1 a 1 * (ℛ.op1 b A * ℛ.op1 b 1)) * ℛ.op2 a b B := by
        simp only [mul_assoc]
        exact (ℛ.op1_commute hab.symm A 1).left_comm _
    _ = ℛ.op2 a b (1 ⊗ₖ A) * ℛ.op2 a b B := by
        rw [← op1_mul, mul_one, op1_mul_op1 ℛ hab]
    _ = ℛ.op2 a b ((1 ⊗ₖ A) * B) := (op2_mul ℛ hab _ B).symm

/-- An operator on register `c` commutes with an operator on a pair of other registers. -/
theorem op1_op2_commute [Fintype Ω] {a b c : Addr L} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (A : Matrix (Dat k) (Dat k) ℂ) (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    Commute (ℛ.op1 c A) (ℛ.op2 a b B) :=
  Lens.op_commute (ℛ.lawful c) (ℛ.pair_lawful hab)
    ((ℛ.indep c a hca).pair_right (ℛ.indep c b hcb)) A B

/-- Operators on disjoint pairs of registers commute. -/
theorem op2_commute_of_disjoint [Fintype Ω] {a b c e : Addr L} (hab : a ≠ b) (hce : c ≠ e)
    (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e)
    (B B' : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    Commute (ℛ.op2 a b B) (ℛ.op2 c e B') :=
  Lens.op_commute (ℛ.pair_lawful hab) (ℛ.pair_lawful hce)
    (((ℛ.indep a c hac).pair_right (ℛ.indep a e hae)).pair_left
      ((ℛ.indep b c hbc).pair_right (ℛ.indep b e hbe))) B B'

end Regs

/-! ### The data of the target -/

namespace Sectors

variable {k D : ℕ} (S : Sectors k D)

/-- The data of the target as a partial field (absent on the unused levels). -/
def lens : Lens (Fin D) (Dat k) where
  get := S.data
  set := S.setData

@[simp] theorem lens_get : S.lens.get = S.data := rfl

@[simp] theorem lens_set : S.lens.set = S.setData := rfl

theorem lens_lawful : S.lens.Lawful where
  get_set := S.data_setData
  set_set := S.setData_setData
  set_get _ _ h := S.setData_eq_self h
  set_of_get_eq_none _ _ h := S.setData_of_data_eq_none h _

/-- `A` on the data of the target is `1 ⊗ 1 ⊗ A` on the core levels and `0` on the unused
levels. -/
theorem lens_op (A : Matrix (Dat k) (Dat k) ℂ) : S.lens.op A = S.coreOp 1 1 A := by
  ext i j
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
    · have g1 : S.lens.get (S.lvl x h u) = some u := S.data_lvl x h u
      have g2 : S.lens.get (S.lvl x' h' u') = some u' := S.data_lvl x' h' u'
      rw [Lens.op_apply, Lens.link_of_get g1 g2, coreOp_apply_lvl_lvl]
      by_cases hx : x = x' <;> by_cases hh : h = h' <;> simp [hx, hh, one_apply]
    · have g2 : S.lens.get (S.unusedLvl b) = none := S.data_unusedLvl b
      rw [Lens.op_apply, Lens.link_of_get_right_eq_none g2, coreOp_apply_unusedLvl_right,
        Option.elim_none]
  · have g1 : S.lens.get (S.unusedLvl a) = none := S.data_unusedLvl a
    rw [Lens.op_apply, Lens.link_of_get_left_eq_none g1, coreOp_apply_unusedLvl_left,
      Option.elim_none]

/-- `TCSectors.dataOp` is the unital extension of `S.lens.op`. -/
theorem dataOp_eq_lens_op (A : Matrix (Dat k) (Dat k) ℂ) :
    S.dataOp A = S.lens.op A + S.unusedProj := by
  rw [lens_op, dataOp_eq]

end Sectors

/-! ### The standard layouts of the purified model -/

section Layouts

variable {L k : ℕ} {Lab : Type*} [HasData Lab k]

/-- The input register of slot `s`, as a field of the environment. -/
def slotInLens (s : Fin L) : Lens (Env L Lab) (Dat k) :=
  Lens.pi s (HasData.inField (Lab := Lab) (k := k)).option

/-- The fresh (output) register of slot `s`, as a field of the environment. -/
def slotOutLens (s : Fin L) : Lens (Env L Lab) (Dat k) :=
  Lens.pi s (HasData.outField (Lab := Lab) (k := k)).option

theorem slotInLens_lawful (s : Fin L) : (slotInLens (Lab := Lab) (k := k) s).Lawful :=
  (HasData.inField_lawful (Lab := Lab) (k := k)).option.pi s

theorem slotOutLens_lawful (s : Fin L) : (slotOutLens (Lab := Lab) (k := k) s).Lawful :=
  (HasData.outField_lawful (Lab := Lab) (k := k)).option.pi s

@[simp] theorem slotInLens_get (s : Fin L) (κ : Env L Lab) :
    (slotInLens (k := k) s).get κ = (κ s).bind (HasData.inField (Lab := Lab) (k := k)).get :=
  rfl

@[simp] theorem slotOutLens_get (s : Fin L) (κ : Env L Lab) :
    (slotOutLens (k := k) s).get κ = (κ s).bind (HasData.outField (Lab := Lab) (k := k)).get :=
  rfl

variable {X R : Type*}

/-- The register fields on `R × Env L Lab` (no output register: `out` is the empty field). -/
def refEnvLens (rL : Lens R (Dat k)) : Addr L → Lens (R × Env L Lab) (Dat k)
  | .out => Lens.empty
  | .ref => rL.fst
  | .slotIn s => (slotInLens s).snd
  | .slotOut s => (slotOutLens s).snd

/-- The register fields on `Cfg X R L Lab = X × R × Env L Lab`. -/
def cfgLens (oL : Lens X (Dat k)) (rL : Lens R (Dat k)) : Addr L → Lens (Cfg X R L Lab) (Dat k)
  | .out => oL.fst
  | a => (refEnvLens rL a).snd

theorem cfgLens_of_ne_out (oL : Lens X (Dat k)) (rL : Lens R (Dat k)) {a : Addr L}
    (ha : a ≠ .out) : cfgLens (Lab := Lab) oL rL a = (refEnvLens rL a).snd := by
  cases a with
  | out => exact absurd rfl ha
  | ref => rfl
  | slotIn s => rfl
  | slotOut s => rfl

theorem refEnvLens_lawful {rL : Lens R (Dat k)} (hrL : rL.Lawful) (a : Addr L) :
    (refEnvLens (Lab := Lab) rL a).Lawful := by
  cases a with
  | out => exact Lens.Lawful.empty
  | ref => exact hrL.fst
  | slotIn s => exact (slotInLens_lawful s).snd
  | slotOut s => exact (slotOutLens_lawful s).snd

theorem refEnvLens_indep (rL : Lens R (Dat k)) (a b : Addr L) (hab : a ≠ b) :
    (refEnvLens (Lab := Lab) rL a).Indep (refEnvLens rL b) := by
  cases a with
  | out => exact Lens.indep_empty _
  | ref =>
    cases b with
    | out => exact (Lens.indep_empty _).symm
    | ref => exact absurd rfl hab
    | slotIn t => exact Lens.indep_fst_snd _ _
    | slotOut t => exact Lens.indep_fst_snd _ _
  | slotIn s =>
    cases b with
    | out => exact (Lens.indep_empty _).symm
    | ref => exact (Lens.indep_fst_snd _ _).symm
    | slotIn t =>
      exact (Lens.indep_pi_of_ne (fun h => hab (congrArg Addr.slotIn h)) _ _).snd
    | slotOut t =>
      by_cases hst : s = t
      · subst hst
        exact ((HasData.indep (Lab := Lab) (k := k)).option.pi s).snd
      · exact (Lens.indep_pi_of_ne hst _ _).snd
  | slotOut s =>
    cases b with
    | out => exact (Lens.indep_empty _).symm
    | ref => exact (Lens.indep_fst_snd _ _).symm
    | slotIn t =>
      by_cases hst : s = t
      · subst hst
        exact ((HasData.indep (Lab := Lab) (k := k)).option.pi s).snd.symm
      · exact (Lens.indep_pi_of_ne hst _ _).snd
    | slotOut t =>
      exact (Lens.indep_pi_of_ne (fun h => hab (congrArg Addr.slotOut h)) _ _).snd

theorem cfgLens_lawful {oL : Lens X (Dat k)} {rL : Lens R (Dat k)} (hoL : oL.Lawful)
    (hrL : rL.Lawful) (a : Addr L) : (cfgLens (Lab := Lab) oL rL a).Lawful := by
  by_cases ha : a = .out
  · subst ha
    exact hoL.fst
  · rw [cfgLens_of_ne_out oL rL ha]
    exact (refEnvLens_lawful hrL a).snd

theorem cfgLens_indep (oL : Lens X (Dat k)) (rL : Lens R (Dat k)) (a b : Addr L) (hab : a ≠ b) :
    (cfgLens (Lab := Lab) oL rL a).Indep (cfgLens oL rL b) := by
  by_cases ha : a = .out
  · subst ha
    rw [cfgLens_of_ne_out oL rL (Ne.symm hab)]
    exact Lens.indep_fst_snd _ _
  · by_cases hb : b = .out
    · subst hb
      rw [cfgLens_of_ne_out oL rL ha]
      exact (Lens.indep_fst_snd _ _).symm
    · rw [cfgLens_of_ne_out oL rL ha, cfgLens_of_ne_out oL rL hb]
      exact (refEnvLens_indep rL a b hab).snd

/-- The register layout on `R × Env L Lab` (LC's coefficient space `Ref k × Labels`): the
reference register is the lawful field `rL` of `R`, the slot registers are the data fields of
the labels, and there is no output register. -/
def Regs.refEnv (rL : Lens R (Dat k)) (hrL : rL.Lawful) : Regs (R × Env L Lab) L k where
  lens := refEnvLens rL
  lawful := refEnvLens_lawful hrL
  indep := refEnvLens_indep rL

/-- The register layout on the configurations `Cfg X R L Lab = X × R × Env L Lab`: the output
register is the lawful field `oL` of the system `X` (for `X = Fin D × Mem`, `S.lens.fst`), the
reference register the lawful field `rL` of `R`, and the slot registers are the data fields of
the labels. -/
def Regs.cfg (oL : Lens X (Dat k)) (rL : Lens R (Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful) :
    Regs (Cfg X R L Lab) L k where
  lens := cfgLens oL rL
  lawful := cfgLens_lawful hoL hrL
  indep := cfgLens_indep oL rL

namespace Regs

variable (oL : Lens X (Dat k)) (rL : Lens R (Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)

@[simp] theorem cfg_get_out (ω : Cfg X R L Lab) :
    ((Regs.cfg oL rL hoL hrL).lens .out).get ω = oL.get ω.1 := rfl

@[simp] theorem cfg_get_ref (ω : Cfg X R L Lab) :
    ((Regs.cfg oL rL hoL hrL).lens .ref).get ω = rL.get ω.2.1 := rfl

@[simp] theorem cfg_get_slotIn (s : Fin L) (ω : Cfg X R L Lab) :
    ((Regs.cfg oL rL hoL hrL).lens (.slotIn s)).get ω =
      (ω.2.2 s).bind (HasData.inField (Lab := Lab) (k := k)).get := rfl

@[simp] theorem cfg_get_slotOut (s : Fin L) (ω : Cfg X R L Lab) :
    ((Regs.cfg oL rL hoL hrL).lens (.slotOut s)).get ω =
      (ω.2.2 s).bind (HasData.outField (Lab := Lab) (k := k)).get := rfl

@[simp] theorem cfg_set_out (ω : Cfg X R L Lab) (u : Dat k) :
    ((Regs.cfg oL rL hoL hrL).lens .out).set ω u = (oL.set ω.1 u, ω.2) := rfl

@[simp] theorem cfg_set_ref (ω : Cfg X R L Lab) (u : Dat k) :
    ((Regs.cfg oL rL hoL hrL).lens .ref).set ω u = (ω.1, rL.set ω.2.1 u, ω.2.2) := rfl

@[simp] theorem cfg_set_slotIn (s : Fin L) (ω : Cfg X R L Lab) (u : Dat k) :
    ((Regs.cfg oL rL hoL hrL).lens (.slotIn s)).set ω u =
      (ω.1, ω.2.1, Function.update ω.2.2 s
        ((ω.2.2 s).map fun l => (HasData.inField (Lab := Lab) (k := k)).set l u)) := rfl

@[simp] theorem cfg_set_slotOut (s : Fin L) (ω : Cfg X R L Lab) (u : Dat k) :
    ((Regs.cfg oL rL hoL hrL).lens (.slotOut s)).set ω u =
      (ω.1, ω.2.1, Function.update ω.2.2 s
        ((ω.2.2 s).map fun l => (HasData.outField (Lab := Lab) (k := k)).set l u)) := rfl

variable [DecidableEq X] [DecidableEq R] [DecidableEq Lab]

/-- The output register acts on the system only. -/
theorem cfg_op1_out (A : Matrix (Dat k) (Dat k) ℂ) :
    (Regs.cfg (L := L) (Lab := Lab) oL rL hoL hrL).op1 .out A =
      oL.op A ⊗ₖ (1 : Matrix (R × Env L Lab) (R × Env L Lab) ℂ) :=
  Lens.op_fst oL A

/-- The other registers act on `R × Env L Lab` only. -/
theorem cfg_op1_of_ne_out {a : Addr L} (ha : a ≠ .out) (A : Matrix (Dat k) (Dat k) ℂ) :
    (Regs.cfg (Lab := Lab) oL rL hoL hrL).op1 a A =
      (1 : Matrix X X ℂ) ⊗ₖ (Regs.refEnv (L := L) (Lab := Lab) rL hrL).op1 a A := by
  show (cfgLens oL rL a).op A = _
  rw [cfgLens_of_ne_out oL rL ha]
  exact Lens.op_snd _ A

theorem cfg_op2_of_ne_out {a b : Addr L} (ha : a ≠ .out) (hb : b ≠ .out)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    (Regs.cfg (Lab := Lab) oL rL hoL hrL).op2 a b B =
      (1 : Matrix X X ℂ) ⊗ₖ (Regs.refEnv (L := L) (Lab := Lab) rL hrL).op2 a b B := by
  show ((cfgLens oL rL a).pair (cfgLens oL rL b)).op B = _
  rw [cfgLens_of_ne_out oL rL ha, cfgLens_of_ne_out oL rL hb]
  exact Lens.op_pair_snd _ _ B

@[simp] theorem refEnv_op1_out (A : Matrix (Dat k) (Dat k) ℂ) :
    (Regs.refEnv (L := L) (Lab := Lab) rL hrL).op1 .out A = 0 :=
  Lens.op_empty A

theorem refEnv_op1_ref (A : Matrix (Dat k) (Dat k) ℂ) :
    (Regs.refEnv (L := L) (Lab := Lab) rL hrL).op1 .ref A =
      rL.op A ⊗ₖ (1 : Matrix (Env L Lab) (Env L Lab) ℂ) :=
  Lens.op_fst rL A

theorem refEnv_op1_slotIn (s : Fin L) (A : Matrix (Dat k) (Dat k) ℂ) :
    (Regs.refEnv (Lab := Lab) rL hrL).op1 (.slotIn s) A =
      (1 : Matrix R R ℂ) ⊗ₖ (slotInLens (Lab := Lab) s).op A :=
  Lens.op_snd _ A

theorem refEnv_op1_slotOut (s : Fin L) (A : Matrix (Dat k) (Dat k) ℂ) :
    (Regs.refEnv (Lab := Lab) rL hrL).op1 (.slotOut s) A =
      (1 : Matrix R R ℂ) ⊗ₖ (slotOutLens (Lab := Lab) s).op A :=
  Lens.op_snd _ A

end Regs

end Layouts

end

end Indefinite.TC
