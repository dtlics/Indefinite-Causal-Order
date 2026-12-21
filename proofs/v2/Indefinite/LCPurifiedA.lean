import Indefinite.TCProtocol
import Indefinite.TCRegisters

/-!
# Lower core: operators of the purified model (`LCPurifiedA`)

First half of `LCPurified`, split off for length (consumers import `LCPurified`, which imports
this file): the configuration spaces of the purified model and its operators.  The runs
(`history`, `final`), the isometry (H1) and the purification theorem (H0) are in `LCPurified`.

**Paper.**  Section 1 (`intro.tex`, `sec:model`): for lower bounds a circuit is a fixed sequence
of isometries between calls to the boxes (`TC.Protocol`), and the circuit is purified by saving
all measurement outcomes; it has no access to the boxes' environments.  Here every call keeps
the environment of its box (the Kraus label) in a register of its own.  Section 3 (`lower.tex`,
`sec:causal`) and Appendix B (`force.tex`, `app:variation`) cancel operations in this model: an
insertion `E` replacing an isometry `T` is centered if `T†E = 0`, and `T†T` is the projector
`blankProj` (`slotOp_adj_mul`).

**Plan.**  Tier C outline Part 5.2 (row `LCPurified`: `Omega` uses `TC.Env`), 3.3
(LC's `Omega` is `(Fin D × Mem) × R × Env L Lab`; `slotOp` and `blankProj` stay in LC) and R11
(the purified model is LC's).  Source: lower-bound outline D5 (purified model) and §5.3 entry
`LCPurified`.

## Contents

* `Omega P R LA LB = TC.Cfg (Fin D × P.Mem) R P.L (LA ⊕ LB)` (configurations during the run) and
  `OmegaOut P R LA LB = TC.Cfg (Out × P.Junk) R P.L (LA ⊕ LB)` (after `post`).
* `prefixEnv e t`: register `j` holds `some (e j)` for `j < t` and is blank for `j ≥ t`.
* `slotOp P R VA VB j`, D5's `S_j`: `slotOp_apply`, `slotOp_mulVec_apply`, `slotOp_adj_mul`
  (`S_jᴴ S_j = blankProj j` for isometric boxes), `slotOp_mul_blankProj`,
  `blankProj_mul_slotOp`, and linearity in the boxes `slotOp_add`, `slotOp_smul`.
* `blankProj P R LA LB j`, the projector onto the configurations whose register `j` is blank
  (`blankProj_conjTranspose`, `blankProj_mul_self`, `blankProj_mulVec_apply`).
* `midOp P R LA LB j = mid j ⊗ₖ 1` (unitary), `postOp P R LA LB = post ⊗ₖ 1` (isometry),
  `initVec P LA LB ψ = (pre ⊗ 1_R) ψ ⊗ |blank⟩`.
* `traceOutEnvJunk P X`: the partial trace over `Junk` and the environment registers;
  `outRefOp P LA LB O`: the operator `O` on `Out × R`, identity on `Junk` and the environment;
  `expect_outRefOp : ⟨v, (O ⊗ 1) v⟩ = Tr (O · Tr_{env,Junk} |v⟩⟨v|)`.

## Conventions

* Vectors are functions `Ω → ℂ`, inner products are `star v ⬝ᵥ w` (as in `TCKraus`).
* A box is given by its Stinespring isometry `VA : Matrix (Fin D × LA) (Fin D) ℂ` (environment
  second); its Kraus operators are `TC.krausOf VA l` (`krausOf VA l x y = VA (x, l) y`).  Slot
  `j` calls box `P.pattern j` through the padded family
  `P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j : LA ⊕ LB → CMatrix (Fin D)`, so a label of the
  other box has the zero operator (`TC.Protocol.boxKraus`).
* Environment register `j` holds `none` (blank: slot `j` has not been called yet) or `some l`
  (the label of the call).  The slot operator is
  `S_j |(x, m), r, κ⟩ = Σ_l Σ_{x'} K_l x' x |(x', m), r, κ[j ↦ some l]⟩` if `κ j = none`, and
  `S_j |(x, m), r, κ⟩ = 0` if register `j` is already filled; thus `S_jᴴ S_j = blankProj j` when
  `Σ_l K_lᴴ K_l = 1` (D5: `S_jᴴ S_j = 1 ⊗ |none⟩⟨none|_j`).
* `midOp`, `postOp` act on the system factor only: `Omega = (Fin D × Mem) × (R × Env)` and
  `midOp = mid j ⊗ₖ 1_{R × Env}`.

## Deviations from the plans

* `Lab LA LB` is written `LA ⊕ LB`; `Vec Ω` is `Ω → ℂ`.
* Added: `prefixEnv` (the environment of the first `t` calls along a label string), `midOp`,
  `postOp`, `initVec`, `traceOutEnvJunk` (named by the plan's `purification`), `outRefOp` and
  `expect_outRefOp` (LC C21 step 4: `Tr(O ρ_circ) = ⟨v|O ⊗ 1|v⟩`), `slotOp_add`/`slotOp_smul`
  (for derivatives in the boxes, `LCBackward`), `slotOp_mul_blankProj`, `blankProj_mul_slotOp`.
* The register layouts on `Omega` and `OmegaOut` are `TC.Regs.cfg` of `TCRegisters` (output
  register a lawful field of `Fin D × P.Mem`, for example `S.lens.fst`); they are not redefined.

## Proof route

* `slotOp_mulVec_apply`: `Matrix.mulVec`, `dotProduct`, `Fintype.sum_prod_type`; the conditions
  of `slotOp_apply` fix `m`, `r` and the environment `Function.update κ j none`
  (`Finset.sum_ite_eq`), and `(κ j).elim` commutes with the remaining sum over `x`.
* `slotOp_adj_mul`: entrywise.  `(Sᴴ S) ω₁ ω₂ = Σ_{ω'} star (S ω' ω₁) * S ω' ω₂`; the nonzero
  terms have `ω'.2.2 = Function.update ω₁.2.2 j (some l)` with `ω₁.2.2 j = none`, so the sum runs
  over `l` and the data `x'`, and equals `[m₁ = m₂, r₁ = r₂, κ₁ = κ₂, κ₁ j = none] ·
  (Σ_l K_lᴴ K_l) x₁ x₂`; conclude with `TC.Protocol.boxKraus_complete` and
  `TC.krausOf_complete hA`, `TC.krausOf_complete hB`.
* `slotOp_add`, `slotOp_smul`: entrywise, `cases P.pattern j` and `cases l` (`boxKraus_*` simp
  lemmas, `TC.krausOf_apply`).
* `midOp_mulVec_apply`, `postOp_mulVec_apply`: `kronecker_apply`, `one_apply`,
  `Fintype.sum_prod_type`, `Finset.sum_ite_eq`.
* `outRefOp_mul`, `outRefOp_conjTranspose`, `expect_outRefOp`: entrywise; `Matrix.trace`,
  `Fintype.sum_prod_type`, `Finset.sum_comm`, `Finset.sum_ite_eq`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Configurations -/

section Spaces

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- The configurations of the purified model during the run (LC D5): data and memory
`Fin D × P.Mem`, the reference `R`, and one environment register `Option (LA ⊕ LB)` per slot
(`TC.Env`). -/
abbrev Omega (P : TC.Protocol D In Out) (R LA LB : Type) : Type :=
  TC.Cfg (Fin D × P.Mem) R P.L (LA ⊕ LB)

/-- The configurations after the decoding isometry `post`: output and junk `Out × P.Junk`, the
reference `R` and the environment registers. -/
abbrev OmegaOut (P : TC.Protocol D In Out) (R LA LB : Type) : Type :=
  TC.Cfg (Out × P.Junk) R P.L (LA ⊕ LB)

end Spaces

/-! ### Prefix environments -/

section PrefixEnv

variable {L : ℕ} {Lab : Type}

/-- The environment after the first `t` calls along the label string `e`: register `j` holds
`some (e j)` for `j < t` and is blank for `j ≥ t`. -/
def prefixEnv (e : Fin L → Lab) (t : ℕ) : TC.Env L Lab :=
  fun j => if (j : ℕ) < t then some (e j) else none

@[simp] theorem prefixEnv_zero (e : Fin L → Lab) : prefixEnv e 0 = TC.Env.blank := by
  funext j
  simp [prefixEnv, TC.Env.blank]

theorem prefixEnv_of_le (e : Fin L → Lab) {t : ℕ} (ht : L ≤ t) :
    prefixEnv e t = fun j => some (e j) := by
  funext j
  simp [prefixEnv, lt_of_lt_of_le j.isLt ht]

theorem prefixEnv_succ_self (e : Fin L → Lab) {t : ℕ} (ht : t < L) :
    prefixEnv e (t + 1) ⟨t, ht⟩ = some (e ⟨t, ht⟩) := by
  simp [prefixEnv]

/-- Blanking register `t` of the environment after `t + 1` calls gives the environment after
`t` calls. -/
theorem update_prefixEnv_succ (e : Fin L → Lab) {t : ℕ} (ht : t < L) :
    Function.update (prefixEnv e (t + 1)) ⟨t, ht⟩ none = prefixEnv e t := by
  funext j
  by_cases h : j = ⟨t, ht⟩
  · subst h
    simp [prefixEnv]
  · rw [Function.update_of_ne h]
    have hne : (j : ℕ) ≠ t := fun h' => h (Fin.ext h')
    simp only [prefixEnv]
    by_cases hlt : (j : ℕ) < t
    · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
    · rw [if_neg (by omega), if_neg hlt]

end PrefixEnv

/-! ### Operators -/

section Operators

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
  (LA LB : Type) [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

variable {LA LB} in
/-- **The slot operator** `S_j` of the purified model (LC D5): the box of slot `j` (Stinespring
isometries `VA`, `VB`, environment second) acts on the data and writes its label into the blank
register `j`:
`S_j |(x, m), r, κ⟩ = Σ_l Σ_{x'} K_l x' x |(x', m), r, κ[j ↦ some l]⟩` for `κ j = none`, where
`K = P.slotKraus (krausOf VA) (krausOf VB) j`, and `S_j` vanishes on configurations whose
register `j` is filled. -/
def slotOp (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (j : Fin P.L) : CMatrix (Omega P R LA LB) :=
  Matrix.of fun (ω' ω : Omega P R LA LB) =>
    if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2 then
      (ω'.2.2 j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l ω'.1.1 ω.1.1
    else 0

/-- The projector onto the configurations whose environment register `j` is blank. -/
def blankProj (j : Fin P.L) : CMatrix (Omega P R LA LB) :=
  Matrix.diagonal fun ω : Omega P R LA LB => if ω.2.2 j = none then 1 else 0

/-- The unitary `mid j ⊗ 1_{R × Env}` applied after the call of slot `j`. -/
def midOp (j : Fin P.L) : CMatrix (Omega P R LA LB) :=
  P.mid j ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))

/-- The decoding isometry `post ⊗ 1_{R × Env} : Omega → OmegaOut`. -/
def postOp : Matrix (OmegaOut P R LA LB) (Omega P R LA LB) ℂ :=
  P.post ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))

variable {R} in
/-- The initial vector `(pre ⊗ 1_R) ψ ⊗ |blank⟩` of the run on the input `ψ ∈ ℂ^{In × R}`. -/
def initVec (ψ : In × R → ℂ) : Omega P R LA LB → ℂ :=
  fun ω => if ω.2.2 = TC.Env.blank then ∑ i, P.pre ω.1 i * ψ (i, ω.2.1) else 0

variable {R LA LB} in
/-- The partial trace over the junk register and all environment registers:
`(Tr_{env,Junk} X) (o, r) (o', r') = Σ_z Σ_κ X ((o, z), r, κ) ((o', z), r', κ)`. -/
def traceOutEnvJunk (X : CMatrix (OmegaOut P R LA LB)) : CMatrix (Out × R) :=
  Matrix.of fun (p q : Out × R) =>
    ∑ z : P.Junk, ∑ κ : TC.Env P.L (LA ⊕ LB), X ((p.1, z), p.2, κ) ((q.1, z), q.2, κ)

variable {R} in
/-- The operator `O` on the output and the reference, `O ⊗ 1` on `OmegaOut` (identity on the
junk and the environment registers). -/
def outRefOp (O : CMatrix (Out × R)) : CMatrix (OmegaOut P R LA LB) :=
  Matrix.of fun (ω ω' : OmegaOut P R LA LB) =>
    if ω.1.2 = ω'.1.2 ∧ ω.2.2 = ω'.2.2 then O (ω.1.1, ω.2.1) (ω'.1.1, ω'.2.1) else 0

/-! #### Lemmas -/

variable {R LA LB}
variable (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

omit [Fintype R] [Fintype LA] [Fintype LB] in
theorem slotOp_apply (j : Fin P.L) (ω' ω : Omega P R LA LB) :
    slotOp P R VA VB j ω' ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2 then
        (ω'.2.2 j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l ω'.1.1 ω.1.1
      else 0 :=
  rfl

/-- The slot operator on a vector: the configuration `((x, m), r, κ)` receives the amplitude of
label `κ j` from the configurations with register `j` blank. -/
theorem slotOp_mulVec_apply (j : Fin P.L) (v : Omega P R LA LB → ℂ) (x : Fin D) (m : P.Mem)
    (r : R) (κ : TC.Env P.L (LA ⊕ LB)) :
    (slotOp P R VA VB j *ᵥ v) ((x, m), r, κ) =
      (κ j).elim 0 fun l => ∑ y, P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x y *
        v ((y, m), r, Function.update κ j none) := by
  simp only [Matrix.mulVec, dotProduct, slotOp_apply, Fintype.sum_prod_type]
  have hcollapse : ∀ y : Fin D,
      ∑ m' : P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LA ⊕ LB),
        (if m = m' ∧ r = r' ∧ Function.update κ j none = κ' then
            (κ j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x y
          else 0) * v ((y, m'), r', κ') =
        ((κ j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x y) *
          v ((y, m), r, Function.update κ j none) := by
    intro y
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single (Function.update κ j none)]
        · simp
        · intro κ' _ hκ'; simp [Ne.symm hκ']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro m' _ hm'; simp [Ne.symm hm']
    · intro h; exact absurd (Finset.mem_univ m) h
  simp_rw [hcollapse]
  cases κ j with
  | none => simp
  | some l => rfl

/-- **`S_jᴴ S_j` is the blank projector** (LC D5) for isometric boxes. -/
theorem slotOp_adj_mul (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (j : Fin P.L) :
    (slotOp P R VA VB j)ᴴ * slotOp P R VA VB j = blankProj P R LA LB j := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slotOp_apply, blankProj,
    Matrix.diagonal_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hrest : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂
  · obtain ⟨rfl, rfl, rfl⟩ := hrest
    by_cases hκ : κ₁ j = none
    · have hcollapse : ∀ x' : Fin D,
          ∑ m' : P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LA ⊕ LB),
            star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
                (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁
              else 0) *
            (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
                (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂
              else 0) =
          ∑ κ' : TC.Env P.L (LA ⊕ LB),
            (if Function.update κ' j none = κ₁ then
              star ((κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁) *
              ((κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂)
            else 0) := by
        intro x'
        rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₁]
          · refine Finset.sum_congr rfl fun κ' _ => ?_
            by_cases hupd : Function.update κ' j none = κ₁ <;> simp [hupd]
          · intro r' _ hr'; simp [hr']
          · intro h; exact absurd (Finset.mem_univ r₁) h
        · intro m' _ hm'; simp [hm']
        · intro h; exact absurd (Finset.mem_univ m₁) h
      simp_rw [hcollapse]
      have hsum_env : ∀ (g : TC.Env P.L (LA ⊕ LB) → ℂ),
          (∀ κ', Function.update κ' j none = κ₁ → κ' j = none → g κ' = 0) →
          ∑ κ' : TC.Env P.L (LA ⊕ LB), (if Function.update κ' j none = κ₁ then g κ' else 0) =
            ∑ l : LA ⊕ LB, g (Function.update κ₁ j (some l)) := by
        intro g hg
        have hinj : Function.Injective (fun l : LA ⊕ LB => Function.update κ₁ j (some l)) := by
          intro l₁ l₂ h
          have := congrFun h j
          simpa using this
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun l : LA ⊕ LB => Function.update κ₁ j (some l)))]
        · rw [Finset.sum_image fun a _ b _ h => hinj h]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hupd : Function.update (Function.update κ₁ j (some l)) j none = κ₁ := by
            rw [Function.update_idem]
            funext i
            by_cases hi : i = j
            · subst hi; simp [hκ]
            · rw [Function.update_of_ne hi]
          rw [if_pos hupd]
        · intro κ' _ hnot
          split_ifs with hupd
          · cases hkj : κ' j with
            | none => exact hg κ' hupd hkj
            | some l =>
              exfalso
              apply hnot
              refine Finset.mem_image.mpr ⟨l, Finset.mem_univ l, ?_⟩
              funext i
              by_cases hi : i = j
              · subst hi; simp [hkj]
              · rw [Function.update_of_ne hi, ← hupd, Function.update_of_ne hi]
          · rfl
      have hcomp := TC.Protocol.boxKraus_complete (TC.krausOf VA) (TC.krausOf VB)
        (TC.krausOf_complete hA) (TC.krausOf_complete hB) (P.pattern j)
      have hcomp_entry := congrFun (congrFun hcomp x₁) x₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hcomp_entry
      calc ∑ x' : Fin D, ∑ κ' : TC.Env P.L (LA ⊕ LB),
            (if Function.update κ' j none = κ₁ then
              star ((κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁) *
              ((κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂)
            else 0)
          = ∑ x' : Fin D, ∑ l : LA ⊕ LB,
              star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁) *
              P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂ := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [hsum_env _ fun κ' _ hkj => by simp [hkj]]
            refine Finset.sum_congr rfl fun l _ => by simp
        _ = ∑ l : LA ⊕ LB, ∑ x' : Fin D,
              star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁) *
              P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂ := Finset.sum_comm
        _ = if x₁ = x₂ then 1 else 0 := hcomp_entry
        _ = if (x₁ = x₂ ∧ True) ∧ True ∧ True then if κ₁ j = none then 1 else 0 else 0 := by
            simp [hκ]
    · have hzero : ∀ (x' : Fin D) (m' : P.Mem) (r' : R) (κ' : TC.Env P.L (LA ⊕ LB)),
          star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
              (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁
            else 0) *
          (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
              (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂
            else 0) = 0 := by
        intro x' m' r' κ'
        have hne : Function.update κ' j none ≠ κ₁ := by
          intro h
          have := congrFun h j
          simp at this
          exact hκ this.symm
        simp [hne]
      simp only [hzero, Finset.sum_const_zero, hκ, ↓reduceIte, ite_self]
  · have hzero : ∀ (x' : Fin D) (m' : P.Mem) (r' : R) (κ' : TC.Env P.L (LA ⊕ LB)),
        star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
            (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₁
          else 0) *
        (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' j none = κ₂ then
            (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂
          else 0) = 0 := by
      intro x' m' r' κ'
      by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁
      · have h2 : ¬ (m' = m₂ ∧ r' = r₂ ∧ Function.update κ' j none = κ₂) := by
          intro h2
          exact hrest ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
        simp [h2]
      · simp [h1]
    have hnot : ¬ ((x₁ = x₂ ∧ m₁ = m₂) ∧ r₁ = r₂ ∧ κ₁ = κ₂) := fun h =>
      hrest ⟨h.1.2, h.2.1, h.2.2⟩
    simp only [hzero, Finset.sum_const_zero, hnot, ↓reduceIte]

/-- `S_j` vanishes on configurations whose register `j` is filled. -/
theorem slotOp_mul_blankProj (j : Fin P.L) :
    slotOp P R VA VB j * blankProj P R LA LB j = slotOp P R VA VB j := by
  ext ω' ω
  rw [blankProj, Matrix.mul_diagonal, slotOp_apply]
  split_ifs with hcond hκ
  · exact mul_one _
  · exfalso
    have := congrFun hcond.2.2 j
    simp at this
    exact hκ this.symm
  · exact zero_mul _
  · exact zero_mul _

/-- `S_j` fills register `j`. -/
theorem blankProj_mul_slotOp (j : Fin P.L) :
    blankProj P R LA LB j * slotOp P R VA VB j = 0 := by
  ext ω' ω
  rw [blankProj, Matrix.diagonal_mul, slotOp_apply, Matrix.zero_apply]
  split_ifs <;> simp_all

/-- The slot operator is additive in the pair of boxes. -/
theorem slotOp_add (VA' : Matrix (Fin D × LA) (Fin D) ℂ) (VB' : Matrix (Fin D × LB) (Fin D) ℂ)
    (j : Fin P.L) :
    slotOp P R (VA + VA') (VB + VB') j = slotOp P R VA VB j + slotOp P R VA' VB' j := by
  ext ω' ω
  simp only [Matrix.add_apply, slotOp_apply]
  split_ifs
  · cases ω'.2.2 j with
    | none => simp
    | some l =>
      simp only [Option.elim_some, TC.Protocol.slotKraus]
      cases P.pattern j <;> cases l <;> simp [TC.krausOf_apply]
  · simp

/-- The slot operator is homogeneous in the pair of boxes. -/
theorem slotOp_smul (c : ℂ) (j : Fin P.L) :
    slotOp P R (c • VA) (c • VB) j = c • slotOp P R VA VB j := by
  ext ω' ω
  simp only [Matrix.smul_apply, smul_eq_mul, slotOp_apply]
  split_ifs
  · cases ω'.2.2 j with
    | none => simp
    | some l =>
      simp only [Option.elim_some, TC.Protocol.slotKraus]
      cases P.pattern j <;> cases l <;> simp [TC.krausOf_apply]
  · simp

theorem blankProj_conjTranspose (j : Fin P.L) :
    (blankProj P R LA LB j)ᴴ = blankProj P R LA LB j := by
  ext ω ω'
  simp only [blankProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : ω = ω'
  · subst h; split_ifs <;> simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem blankProj_mul_self (j : Fin P.L) :
    blankProj P R LA LB j * blankProj P R LA LB j = blankProj P R LA LB j := by
  rw [blankProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ω
  split_ifs <;> simp

theorem blankProj_mulVec_apply (j : Fin P.L) (v : Omega P R LA LB → ℂ) (ω : Omega P R LA LB) :
    (blankProj P R LA LB j *ᵥ v) ω = if ω.2.2 j = none then v ω else 0 := by
  rw [blankProj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem midOp_mulVec_apply (j : Fin P.L) (v : Omega P R LA LB → ℂ) (x : Fin D × P.Mem) (r : R)
    (κ : TC.Env P.L (LA ⊕ LB)) :
    (midOp P R LA LB j *ᵥ v) (x, r, κ) = ∑ y, P.mid j x y * v (y, r, κ) := by
  simp only [midOp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single κ]
    · simp
    · intro κ' _ hκ'; simp [Ne.symm hκ']
    · intro h; exact absurd (Finset.mem_univ κ) h
  · intro r' _ hr'; simp [Ne.symm hr']
  · intro h; exact absurd (Finset.mem_univ r) h

theorem midOp_isometry (j : Fin P.L) : (midOp P R LA LB j)ᴴ * midOp P R LA LB j = 1 :=
  TC.iso_kron_one (P.mid_isometry j)

theorem midOp_mul_conjTranspose (j : Fin P.L) : midOp P R LA LB j * (midOp P R LA LB j)ᴴ = 1 := by
  rw [midOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    P.mid_mul_conjTranspose j, Matrix.one_mul, Matrix.one_kronecker_one]

theorem postOp_mulVec_apply (v : Omega P R LA LB → ℂ) (o : Out × P.Junk) (r : R)
    (κ : TC.Env P.L (LA ⊕ LB)) :
    (postOp P R LA LB *ᵥ v) (o, r, κ) = ∑ y, P.post o y * v (y, r, κ) := by
  simp only [postOp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single κ]
    · simp
    · intro κ' _ hκ'; simp [Ne.symm hκ']
    · intro h; exact absurd (Finset.mem_univ κ) h
  · intro r' _ hr'; simp [Ne.symm hr']
  · intro h; exact absurd (Finset.mem_univ r) h

theorem postOp_isometry : (postOp P R LA LB)ᴴ * postOp P R LA LB = 1 :=
  TC.iso_kron_one P.post_iso

omit [Fintype R] [DecidableEq R] [DecidableEq LA] [DecidableEq LB] in
theorem traceOutEnvJunk_apply (X : CMatrix (OmegaOut P R LA LB)) (p q : Out × R) :
    traceOutEnvJunk P X p q =
      ∑ z : P.Junk, ∑ κ : TC.Env P.L (LA ⊕ LB), X ((p.1, z), p.2, κ) ((q.1, z), q.2, κ) :=
  rfl

omit [Fintype R] [DecidableEq R] [Fintype LA] [Fintype LB] in
theorem outRefOp_apply (O : CMatrix (Out × R)) (ω ω' : OmegaOut P R LA LB) :
    outRefOp P LA LB O ω ω' =
      if ω.1.2 = ω'.1.2 ∧ ω.2.2 = ω'.2.2 then O (ω.1.1, ω.2.1) (ω'.1.1, ω'.2.1) else 0 :=
  rfl

theorem outRefOp_conjTranspose (O : CMatrix (Out × R)) :
    (outRefOp P LA LB O)ᴴ = outRefOp P LA LB Oᴴ := by
  ext ω ω'
  simp only [Matrix.conjTranspose_apply, outRefOp_apply]
  by_cases h : ω.1.2 = ω'.1.2 ∧ ω.2.2 = ω'.2.2
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

theorem outRefOp_mul (O O' : CMatrix (Out × R)) :
    outRefOp P LA LB O * outRefOp P LA LB O' = outRefOp P LA LB (O * O') := by
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [Matrix.mul_apply, outRefOp_apply, Fintype.sum_prod_type]
  by_cases h : z = z' ∧ κ = κ'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    have hterm : ∀ (o'' : Out) (z'' : P.Junk) (r'' : R) (κ'' : TC.Env P.L (LA ⊕ LB)),
        (if z = z'' ∧ κ = κ'' then O (o, r) (o'', r'') else 0) *
        (if z'' = z ∧ κ'' = κ then O' (o'', r'') (o', r') else 0) =
        if z'' = z then if κ'' = κ then O (o, r) (o'', r'') * O' (o'', r'') (o', r')
        else 0 else 0 := by
      intro o'' z'' r'' κ''
      by_cases hz : z'' = z <;> by_cases hκ : κ'' = κ <;> simp [hz, hκ]
    simp_rw [hterm]
    refine Finset.sum_congr rfl fun o'' _ => ?_
    rw [Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun r'' _ => ?_
      rw [Finset.sum_eq_single κ]
      · simp
      · intro κ'' _ hκ''; simp [hκ'']
      · intro h; exact absurd (Finset.mem_univ κ) h
    · intro z'' _ hz''; simp [hz'']
    · intro h; exact absurd (Finset.mem_univ z) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun o'' _ => Finset.sum_eq_zero fun z'' _ =>
      Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
    by_cases h1 : z = z'' ∧ κ = κ''
    · have h2 : ¬ (z'' = z' ∧ κ'' = κ') := fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      simp [h2]
    · simp [h1]

/-- **Expectations of output observables** are computed from the reduced state:
`⟨v, (O ⊗ 1) v⟩ = Tr (O · Tr_{env,Junk} |v⟩⟨v|)`. -/
theorem expect_outRefOp (O : CMatrix (Out × R)) (v : OmegaOut P R LA LB → ℂ) :
    star v ⬝ᵥ (outRefOp P LA LB O *ᵥ v) =
      (O * traceOutEnvJunk P (vecMulVec v (star v))).trace := by
  have hmul : ∀ (o : Out) (z : P.Junk) (r : R) (κ : TC.Env P.L (LA ⊕ LB)),
      (outRefOp P LA LB O *ᵥ v) ((o, z), r, κ) =
        ∑ o' : Out, ∑ r' : R, O (o, r) (o', r') * v ((o', z), r', κ) := by
    intro o z r κ
    simp only [Matrix.mulVec, dotProduct, outRefOp_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_eq_single κ]
      · simp
      · intro κ' _ hκ'; simp [Ne.symm hκ']
      · intro h; exact absurd (Finset.mem_univ κ) h
    · intro z' _ hz'; simp [Ne.symm hz']
    · intro h; exact absurd (Finset.mem_univ z) h
  have hLHS : star v ⬝ᵥ (outRefOp P LA LB O *ᵥ v) =
      ∑ o : Out, ∑ z : P.Junk, ∑ r : R, ∑ κ : TC.Env P.L (LA ⊕ LB),
        ∑ o' : Out, ∑ r' : R,
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun r' _ => by ring
  have hRHS : (O * traceOutEnvJunk P (vecMulVec v (star v))).trace =
      ∑ o : Out, ∑ z : P.Junk, ∑ r : R, ∑ κ : TC.Env P.L (LA ⊕ LB),
        ∑ o' : Out, ∑ r' : R,
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, traceOutEnvJunk_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h1 : ∀ (r : R) (o' : Out),
        ∑ r' : R, ∑ z : P.Junk, ∑ κ : TC.Env P.L (LA ⊕ LB),
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) =
        ∑ z : P.Junk, ∑ r' : R, ∑ κ : TC.Env P.L (LA ⊕ LB),
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) :=
      fun _ _ => Finset.sum_comm
    simp_rw [h1]
    have h2 : ∀ r : R,
        ∑ o' : Out, ∑ z : P.Junk, ∑ r' : R, ∑ κ : TC.Env P.L (LA ⊕ LB),
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) =
        ∑ z : P.Junk, ∑ o' : Out, ∑ r' : R, ∑ κ : TC.Env P.L (LA ⊕ LB),
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) :=
      fun _ => Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => ?_
    have h3 : ∀ o' : Out,
        ∑ r' : R, ∑ κ : TC.Env P.L (LA ⊕ LB),
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) =
        ∑ κ : TC.Env P.L (LA ⊕ LB), ∑ r' : R,
          O (o, r) (o', r') * (v ((o', z), r', κ) * star (v ((o, z), r, κ))) :=
      fun _ => Finset.sum_comm
    simp_rw [h3]
    exact Finset.sum_comm
  rw [hLHS, hRHS]

end Operators

end

end Indefinite.LC
