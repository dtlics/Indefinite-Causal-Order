import Indefinite.LCFamily1
import Indefinite.LCPurified
import Indefinite.TCRegisterOps

/-!
# Low-range registers, tag lenses and box freshness (`LAppTestsLowA`)

First, self-contained part of `LAppTestsLow` (row `LAppTestsLow` of Tier C outline Part
5.7, Lemma 9 chain), split at a lemma boundary following Tier C outline 3.2.  Consumers
(`LAppExtract`, `LAppOrderedMass`, ...) import `LAppTestsLow`, which imports and re-exports this
file.

**Paper.**  Appendix C (`sections/locations.tex`), `app:locations`: "At each tagged call write `P`
for the outward path `0 → 1` and `C` for the successful return `1 → 0`.  In the environment let
`I_i` hold the input and `O_i` the fresh half.  Thus `(I_i, O_i)` is `(u_i, v_i)` on `P` and
`(v_i, u_i)` on `C`.  Each test specifying a tag is zero on all other sectors."  Subsection
`app:port`: "At each selected call there is a fresh half, regardless of the input ... the new half
in the environment is maximally mixed independent of earlier registers and the tag has effect at
most `zI` on the input", and for the joint list `(I_i, O_i)` on `P`: "any fixed rank-one test on
this pair has conditional probability at most `1/n` because one leg is fresh."  Appendix D
(`sections/weights.tex`): "The indices `i, s` select tagged returns at `A` and `j, t` select tagged
outward calls at `B`.  Each test includes the indicated tags."

**Plan.**  Tier C outline Part 3.3 (registers: `Ireg s = .slotIn s`, `Oreg s = .slotOut s`
on `TC.Regs`), Part 5.7 (row `LAppTestsLow`, imports `LCFamily1`, `LCPurified`, `TCRegisterOps`),
R6; lower-bound appendix outline Def B.3, `[L7]`, `[L9]`(2) and §5.3 entry `LAppTestsLow` (`Ireg`,
`Oreg`, `fresh_halves_mixed`).  Direct consumers: `LAppExtract`, `LAppOrderedMass` (and through them
`LAppSequences`, `LAppWeightsDef`, `LAppRetained`, `LAppMeanLow`, `LAppNormLow`, `LAppDerivLow`,
`LAppFixedWeights`).

## Contents

* **Addresses and slot subsets:** `Ireg s := .slotIn s`, `Oreg s := .slotOut s` (plan names);
  `slotSet P b`, `slotsA P`, `slotsB P`; `slotLab P s l` (injects `Lab1` into the summand of
  `P.pattern s`); `isTagPLab`, `isTagCLab`, `isSlotTagP`, `isSlotTagC`.
* **Tag-specific lenses on `LC.Lab1 k κ`:** `tagPInLens`, `tagPOutLens`, `tagCInLens`,
  `tagCOutLens`, `tagPJointLens`, `tagCJointLens` and `slotTagLens P f s`, with their lawfulness
  and independence proofs (plugging directly into `LAppExceptionalA.slotFamily`, `IsFresh` and
  `EffectLE`).
* **Box-level freshness identities** for `LC.box1 S p η r X Z T`:
  * `box1_kraus_tagP_adj_mul_tagC`, `box1_kraus_tagC_adj_mul_tagP` (cross-tag orthogonality);
  * `box1_tagPJoint_effect`, `box1_tagCJoint_effect` (joint effect on `(I, O)` equals
    `((1 - η) r / n) • coreOp |0⟩⟨0| 1 (Tr_B Y)` resp. `((1 - η) r p / n) • coreOp |1⟩⟨1| 1
    (Tr_B Y)`);
  * `box1_tagPOut_effect`, `box1_tagCOut_effect` (fresh half effect equals `Tr E • M`, feeding
    `LAppExceptionalA.IsFresh` and `fresh_halves_mixed`).
* **Configuration spaces and register layouts** for a protocol `P` on the regime-1 family:
  * `LowEnv P k κ`, `LowOmega P k κ`, `LowOmegaOut P k κ`;
  * `PsiCfg P k κ` (path-0 output with control dropped: `((F, h), z), Ref k, Env`),
    `MidCfg P k κ` (after contracting `(F, O_s)` at return slot `s`, retaining `I_s` as a center
    leg alongside `R`), and `RestCfg P k κ` (after contracting all three Bell pairs and dropping
    the two tags: `(h, z), (c, h'), Env`);
  * `refDataLens`, `psiOutLens`, `outDataLens` and the `TC.Regs` layouts `refEnvRegs`, `psiRegs`,
    `outRegs`;
  * the diagonal tag projectors `tagPProjEnv`, `tagCProjEnv` (on `Ref × Env`) and `tagPProj`,
    `tagCProj` (on `PsiCfg`), with their idempotence, Hermiticity, disjointness, presence
    absorption and commutation with every `psiRegs.op1` and `psiRegs.op2`.

## Conventions

* Everything is parametric in `k : ℕ` (`n = 2^k`, works including `k = 0`), the hidden-row index
  type `κ : Type` (`κ = TC.Dat k` in Lemma 9 / two-list regime 1; `κ = Fin ⌈ρn⌉` in the fixed-error
  track), and the box parameters `(pA, ηA, pB, ηB, r)`.
* As in `LCErrorTests`, `instDecidableEqPsiCfg`, `instDecidableEqMidCfg`, `instDecidableEqRestCfg`
  are supplied explicitly so typeclass search on nested product configurations stays fast.
* `Matrix.Norms.L2Operator` is not opened here, so `Continuous` statements use the default product
  topology on matrices (matching `LCFamily1` and `LCScore`).

## Proof routes

* `box1_kraus_tagP_adj_mul_tagC`, `box1_kraus_tagC_adj_mul_tagP`: `LC.kraus_box1_tagP`,
  `LC.kraus_box1_tagC`, `LC.box1`, `S.conjTranspose_coreOp`, `S.coreOp_mul_coreOp`,
  `Matrix.single_mul_single_of_ne` (output paths `.one ≠ .zero`).
* `box1_tagPJoint_effect`, `box1_tagCJoint_effect`: expand the double sum over `LC.Lab1.sum_univ`;
  only `tagP` (resp. `tagC`) terms survive in `tagPJointLens.op Y` (`TC.Lens.op_apply`,
  `TC.Lens.link_of_get`); use `LC.kraus_box1_tagP` / `LC.kraus_box1_tagC`, `Real.mul_self_sqrt`
  (using `0 ≤ 1 - η`, `0 ≤ r`, `0 ≤ p`), `S.conjTranspose_coreOp`, `S.coreOp_mul_coreOp`,
  `(T.get h)ᴴ * T.get h = 1` (`Matrix.mem_unitaryGroup_iff`), `Matrix.single_mul_single_same` /
  `Matrix.single_mul_single_of_ne`, `Fin.sum_univ_two` and `QIT.partialTraceB`.
* `box1_tagPOut_effect`, `box1_tagCOut_effect`: reduce to `box1_tagPJoint_effect` /
  `box1_tagCJoint_effect` via `tagPOutLens.op E = tagPJointLens.op (1 ⊗ₖ E)` (from
  `TC.Lens.op_pair_kronecker` and `tagPInLens.op 1 * tagPOutLens.op E = tagPOutLens.op E`),
  `QIT.partialTraceB (1 ⊗ₖ E) = E.trace • 1` and `S.pathProj`.
* `tagPProj_commute_op1`, `tagCProj_commute_op1`, `tagPProj_commute_op2`, `tagCProj_commute_op2`:
  entrywise (`Matrix.diagonal_mul`, `Matrix.mul_diagonal`); `psiRegs.op1 a A ω ω'` is nonzero only
  when `ω'` is obtained from `ω` by setting register `a`, and every lens setter of `psiRegs`
  preserves `isSlotTagP P s` and `isSlotTagC P s` (`cases l` on `Lab1.inLens.set` / `outLens.set`,
  `Function.update_apply`).  The `_op2` versions follow similarly from `pair.set`.
* `tagPProj_mul_op1_slotIn_one` (and `_slotOut_one`, `tagCProj_*`): entrywise (`Matrix.diagonal_mul`,
  `TC.Lens.op_apply`): whenever `isSlotTagP P s (ω.2.2 s) = true`, `(psiRegs.lens (Ireg s)).get ω`
  and `(psiRegs.lens (Oreg s)).get ω` are `some _`.

Private helpers go in the namespace `Indefinite.LApp.LAppTestsLowAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Register addresses `Ireg`, `Oreg` and protocol slot sets -/

section Addresses

/-- The input data register `I_s` of slot `s` (plan `Ireg`, `TCRegisters` convention): `u_s` on a
`P`-tagged outward call `tagP u v` and `v_s` on a `C`-tagged return `tagC v u`. -/
abbrev Ireg {L : ℕ} (s : Fin L) : TC.Addr L := .slotIn s

/-- The fresh output data register `O_s` of slot `s` (plan `Oreg`, `TCRegisters` convention):
`v_s` on a `P`-tagged outward call `tagP u v` and `u_s` on a `C`-tagged return `tagC v u`. -/
abbrev Oreg {L : ℕ} (s : Fin L) : TC.Addr L := .slotOut s

theorem Ireg_ne_Oreg {L : ℕ} (s t : Fin L) : Ireg s ≠ Oreg t := by
  intro h; cases h

theorem out_ne_Ireg {L : ℕ} (s : Fin L) : (TC.Addr.out : TC.Addr L) ≠ Ireg s := by
  intro h; cases h

theorem out_ne_Oreg {L : ℕ} (s : Fin L) : (TC.Addr.out : TC.Addr L) ≠ Oreg s := by
  intro h; cases h

theorem ref_ne_Ireg {L : ℕ} (s : Fin L) : (TC.Addr.ref : TC.Addr L) ≠ Ireg s := by
  intro h; cases h

theorem ref_ne_Oreg {L : ℕ} (s : Fin L) : (TC.Addr.ref : TC.Addr L) ≠ Oreg s := by
  intro h; cases h

theorem Ireg_injective {L : ℕ} : Function.Injective (Ireg (L := L)) := by
  intro s t h; cases h; rfl

theorem Oreg_injective {L : ℕ} : Function.Injective (Oreg (L := L)) := by
  intro s t h; cases h; rfl

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- The finset of slots calling box `b` (`false` = `A`, `true` = `B`). -/
def slotSet (P : TC.Protocol D In Out) (b : Bool) : Finset (Fin P.L) :=
  Finset.univ.filter fun j : Fin P.L => P.pattern j = b

/-- The slots calling box `A`. -/
abbrev slotsA (P : TC.Protocol D In Out) : Finset (Fin P.L) := slotSet P false

/-- The slots calling box `B`. -/
abbrev slotsB (P : TC.Protocol D In Out) : Finset (Fin P.L) := slotSet P true

@[simp] theorem mem_slotSet {P : TC.Protocol D In Out} {b : Bool} {s : Fin P.L} :
    s ∈ slotSet P b ↔ P.pattern s = b := by
  simp [slotSet]

@[simp] theorem card_slotSet (P : TC.Protocol D In Out) (b : Bool) :
    (slotSet P b).card = P.slots b :=
  rfl

theorem ne_of_mem_slotSet_ne {P : TC.Protocol D In Out} {b b' : Bool} (hbb : b ≠ b')
    {s t : Fin P.L} (hs : s ∈ slotSet P b) (ht : t ∈ slotSet P b') : s ≠ t := by
  intro hst
  subst hst
  exact hbb ((mem_slotSet.mp hs).symm.trans (mem_slotSet.mp ht))

/-- Inject a box label `l : LC.Lab1 k κ` into the summand of `LC.Lab1 k κ ⊕ LC.Lab1 k κ` matching
the box called at slot `s` (`Sum.inl` for box `A`, `Sum.inr` for box `B`). -/
def slotLab {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L) (l : LC.Lab1 k κ) :
    LC.Lab1 k κ ⊕ LC.Lab1 k κ :=
  if P.pattern s then Sum.inr l else Sum.inl l

theorem slotLab_of_false {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) {s : Fin P.L}
    (hs : P.pattern s = false) (l : LC.Lab1 k κ) : slotLab P s l = Sum.inl l := by
  simp [slotLab, hs]

theorem slotLab_of_true {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) {s : Fin P.L}
    (hs : P.pattern s = true) (l : LC.Lab1 k κ) : slotLab P s l = Sum.inr l := by
  simp [slotLab, hs]

theorem slotLab_injective {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L) :
    Function.Injective (slotLab (k := k) (κ := κ) P s) := by
  intro l₁ l₂ h
  cases hs : P.pattern s <;> simp [slotLab, hs] at h <;> exact h

/-- Whether a `Lab1` label is a tagged outward label `P:(j, v)`. -/
def isTagPLab {k : ℕ} {κ : Type} : LC.Lab1 k κ → Bool
  | .tagP _ _ => true
  | _ => false

/-- Whether a `Lab1` label is a tagged successful return label `C:(u, a)`. -/
def isTagCLab {k : ℕ} {κ : Type} : LC.Lab1 k κ → Bool
  | .tagC _ _ => true
  | _ => false

/-- Whether an environment entry at slot `s` is a `P`-tagged call of the box called at `s`. -/
def isSlotTagP {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : Bool :=
  match P.pattern s, o with
  | false, some (.inl l) => isTagPLab l
  | true, some (.inr l) => isTagPLab l
  | _, _ => false

/-- Whether an environment entry at slot `s` is a `C`-tagged return of the box called at `s`. -/
def isSlotTagC {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : Bool :=
  match P.pattern s, o with
  | false, some (.inl l) => isTagCLab l
  | true, some (.inr l) => isTagCLab l
  | _, _ => false

theorem isSlotTagP_eq_true_iff {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    isSlotTagP P s o = true ↔ ∃ j v : TC.Dat k, o = some (slotLab P s (.tagP j v)) := by
  cases hs : P.pattern s <;> cases o with
  | none => simp [isSlotTagP, hs]
  | some x =>
    cases x with
    | inl l =>
      cases l <;> simp [isSlotTagP, isTagPLab, slotLab, hs]
    | inr l =>
      cases l <;> simp [isSlotTagP, isTagPLab, slotLab, hs]

theorem isSlotTagC_eq_true_iff {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    isSlotTagC P s o = true ↔ ∃ u a : TC.Dat k, o = some (slotLab P s (.tagC u a)) := by
  cases hs : P.pattern s <;> cases o with
  | none => simp [isSlotTagC, hs]
  | some x =>
    cases x with
    | inl l =>
      cases l <;> simp [isSlotTagC, isTagCLab, slotLab, hs]
    | inr l =>
      cases l <;> simp [isSlotTagC, isTagCLab, slotLab, hs]

theorem not_isSlotTagP_and_isSlotTagC {k : ℕ} {κ : Type} (P : TC.Protocol D In Out) (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    ¬(isSlotTagP P s o = true ∧ isSlotTagC P s o = true) := by
  rintro ⟨hP, hC⟩
  rw [isSlotTagP_eq_true_iff] at hP
  rw [isSlotTagC_eq_true_iff] at hC
  obtain ⟨j, v, h1⟩ := hP
  obtain ⟨u, a, h2⟩ := hC
  have h3 := slotLab_injective P s (Option.some.inj (h1.symm.trans h2))
  cases h3

end Addresses

/-! ### Tag-specific lenses on `LC.Lab1 k κ` -/

section TagLenses

variable {k : ℕ} {κ : Type}

/-- The input field `I` restricted to `P`-tagged labels (`tagP j v ↦ some j`, all else `none`). -/
def tagPInLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k) where
  get
    | .tagP j _ => some j
    | _ => none
  set l j' := match l with
    | .tagP _ v => .tagP j' v
    | l' => l'

/-- The fresh output field `O` restricted to `P`-tagged labels (`tagP j v ↦ some v`). -/
def tagPOutLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k) where
  get
    | .tagP _ v => some v
    | _ => none
  set l v' := match l with
    | .tagP j _ => .tagP j v'
    | l' => l'

/-- The input field `I` restricted to `C`-tagged labels (`tagC u a ↦ some u`, all else `none`). -/
def tagCInLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k) where
  get
    | .tagC u _ => some u
    | _ => none
  set l u' := match l with
    | .tagC _ a => .tagC u' a
    | l' => l'

/-- The fresh output field `O` restricted to `C`-tagged labels (`tagC u a ↦ some a`). -/
def tagCOutLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k) where
  get
    | .tagC _ a => some a
    | _ => none
  set l a' := match l with
    | .tagC u _ => .tagC u a'
    | l' => l'

/-- The joint field `(I, O)` on `P`-tagged labels (`tagP j v ↦ some (j, v)`, used for the joint
outward list `[L9]` / `eq:jointrow`). -/
def tagPJointLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k × TC.Dat k) :=
  tagPInLens.pair tagPOutLens

/-- The joint field `(I, O)` on `C`-tagged labels (`tagC u a ↦ some (u, a)`). -/
def tagCJointLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k × TC.Dat k) :=
  tagCInLens.pair tagCOutLens

theorem tagPInLens_lawful : (tagPInLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w h := by cases l with | tagP _ _ => cases h; rfl | _ => cases h
  set_of_get_eq_none l w h := by cases l <;> first | rfl | cases h

theorem tagPOutLens_lawful : (tagPOutLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w h := by cases l with | tagP _ _ => cases h; rfl | _ => cases h
  set_of_get_eq_none l w h := by cases l <;> first | rfl | cases h

theorem tagCInLens_lawful : (tagCInLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w h := by cases l with | tagC _ _ => cases h; rfl | _ => cases h
  set_of_get_eq_none l w h := by cases l <;> first | rfl | cases h

theorem tagCOutLens_lawful : (tagCOutLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w h := by cases l with | tagC _ _ => cases h; rfl | _ => cases h
  set_of_get_eq_none l w h := by cases l <;> first | rfl | cases h

theorem tagPInLens_indep_tagPOutLens :
    (tagPInLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Indep tagPOutLens where
  get_left_set_right l w := by cases l <;> rfl
  get_right_set_left l w := by cases l <;> rfl
  set_comm l w w' := by cases l <;> rfl

theorem tagCInLens_indep_tagCOutLens :
    (tagCInLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Indep tagCOutLens where
  get_left_set_right l w := by cases l <;> rfl
  get_right_set_left l w := by cases l <;> rfl
  set_comm l w w' := by cases l <;> rfl

theorem tagPJointLens_lawful :
    (tagPJointLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k × TC.Dat k)).Lawful :=
  tagPInLens_lawful.pair tagPOutLens_lawful tagPInLens_indep_tagPOutLens

theorem tagCJointLens_lawful :
    (tagCJointLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k × TC.Dat k)).Lawful :=
  tagCInLens_lawful.pair tagCOutLens_lawful tagCInLens_indep_tagCOutLens

/-- Lift a single-box label lens `f` to `Lab1 ⊕ Lab1` on the summand called at slot `s` of `P`. -/
def slotTagLens {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {W : Type*} (f : TC.Lens (LC.Lab1 k κ) W)
    (s : Fin P.L) : TC.Lens (LC.Lab1 k κ ⊕ LC.Lab1 k κ) W :=
  if P.pattern s then TC.Lens.empty.sum f else f.sum TC.Lens.empty

theorem slotTagLens_lawful {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {W : Type*} {f : TC.Lens (LC.Lab1 k κ) W}
    (hf : f.Lawful) (s : Fin P.L) : (slotTagLens P f s).Lawful := by
  unfold slotTagLens
  split_ifs
  · exact TC.Lens.Lawful.empty.sum hf
  · exact hf.sum TC.Lens.Lawful.empty

end TagLenses

/-! ### Box-level freshness identities for `LC.box1` (`[L7]`, `[L9]`(2)) -/

section BoxFreshness

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem star_ofReal_sqrt_mul_a {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]

private theorem star_inv_sqrt_mul_a {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ)⁻¹ * (Real.sqrt s : ℂ)⁻¹ = (s : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hs]

private theorem single_mul_single_path_a (i j j' l : TC.Path) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

private theorem single_mul_single_fin2_a (i j j' l : Fin 2) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

private theorem coreOp_sum_right_a (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) {β : Type*} (s : Finset β) (f : β → CMatrix (TC.Dat k)) :
    S.coreOp P Q (∑ a ∈ s, f a) = ∑ a ∈ s, S.coreOp P Q (f a) :=
  map_sum (AddMonoidHom.mk' (S.coreOp P Q) (S.coreOp_add_right P Q)) f s

private theorem coreOp_sum_mid_a (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ)
    (A : CMatrix (TC.Dat k)) {β : Type*} (s : Finset β) (f : β → CMatrix (Fin 2)) :
    S.coreOp P (∑ a ∈ s, f a) A = ∑ a ∈ s, S.coreOp P (f a) A :=
  map_sum (AddMonoidHom.mk' (fun Q => S.coreOp P Q A) (fun Q Q' => S.coreOp_add_mid P Q Q' A)) f s

private theorem box1_kraus_tagP_adj_mul_tagP_aux (S : TC.Sectors k D) (p : ℝ) {η r : ℝ}
    (hη : η ≤ 1) (hr : 0 ≤ r) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (j v j' v' : TC.Dat k) :
    ((LC.box1 S p η r X Z T).kraus (.tagP j v))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagP j' v') =
      if v = v' then
        (((1 - η) * r / (2 ^ k : ℝ) : ℝ) : ℂ) •
          S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j j' 1)
      else 0 := by
  rw [LC.kraus_box1_tagP, LC.kraus_box1_tagP]
  simp only [LC.box1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_one, TC.Sectors.coreOp_mul_coreOp, mul_one,
    Matrix.single_mul_single_same]
  have hsc :
      (Real.sqrt (1 - η) : ℂ) * ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
        star ((Real.sqrt (1 - η) : ℂ) * ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)) =
      (((1 - η) * r / (2 ^ k : ℝ) : ℝ) : ℂ) := by
    have h1 := star_ofReal_sqrt_mul_a (sub_nonneg.mpr hη)
    have h2 := star_ofReal_sqrt_mul_a hr
    have h3 := star_inv_sqrt_mul_a (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k)
    simp only [star_mul']
    calc (Real.sqrt (1 - η) : ℂ) * ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
            (star (Real.sqrt (1 - η) : ℂ) *
              (star (Real.sqrt r : ℂ) * star (Real.sqrt (2 ^ k) : ℂ)⁻¹))
        = (star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ)) *
            (star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
            (star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹) := by ring
      _ = ((1 - η : ℝ) : ℂ) * (r : ℂ) * ((2 ^ k : ℝ) : ℂ)⁻¹ := by rw [h1, h2, h3]
      _ = (((1 - η) * r / (2 ^ k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hsc]
  by_cases hv : v = v'
  · subst hv
    rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
  · rw [if_neg hv, Matrix.single_mul_single_of_ne _ _ _ _ hv, TC.Sectors.coreOp_zero_right,
      smul_zero]

private theorem box1_kraus_tagC_adj_mul_tagC_aux (S : TC.Sectors k D) {p η r : ℝ}
    (hp : 0 ≤ p) (hη : η ≤ 1) (hr : 0 ≤ r) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (u a u' a' : TC.Dat k) :
    ((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagC u' a') =
      if a = a' then
        (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
          S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1)
      else 0 := by
  rw [LC.kraus_box1_tagC, LC.kraus_box1_tagC]
  simp only [LC.box1, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one, single_mul_single_fin2_a, ← Finset.smul_sum]
  have hsc :
      (Real.sqrt (1 - η) : ℂ) *
          ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
        star ((Real.sqrt (1 - η) : ℂ) *
          ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)) =
      (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) := by
    have h1 := star_ofReal_sqrt_mul_a (sub_nonneg.mpr hη)
    have h2 := star_ofReal_sqrt_mul_a hr
    have h3 := star_ofReal_sqrt_mul_a hp
    have h4 := star_inv_sqrt_mul_a (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k)
    simp only [star_mul']
    calc (Real.sqrt (1 - η) : ℂ) *
            ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
            (star (Real.sqrt (1 - η) : ℂ) *
              (star (Real.sqrt r : ℂ) * star (Real.sqrt p : ℂ) * star (Real.sqrt (2 ^ k) : ℂ)⁻¹))
        = (star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ)) *
            (star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
            (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
            (star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹) := by ring
      _ = ((1 - η : ℝ) : ℂ) * (r : ℂ) * (p : ℂ) * ((2 ^ k : ℝ) : ℂ)⁻¹ := by rw [h1, h2, h3, h4]
      _ = (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hmat : ∀ h : Fin 2,
      ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
          ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a' u' 1) =
        if a = a' then Matrix.single u u' 1 else 0 := by
    intro h
    have hu : (T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k)) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
    calc Matrix.single u a (1 : ℂ) * (T.get h : CMatrix (TC.Dat k))ᴴ *
            ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a' u' 1)
        = Matrix.single u a (1 : ℂ) *
            ((T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k))) *
            Matrix.single a' u' 1 := by simp only [Matrix.mul_assoc]
      _ = Matrix.single u a (1 : ℂ) * Matrix.single a' u' 1 := by rw [hu, Matrix.mul_one]
      _ = if a = a' then Matrix.single u u' 1 else 0 := by
          split_ifs with ha
          · subst ha; rw [Matrix.single_mul_single_same, mul_one]
          · exact Matrix.single_mul_single_of_ne _ _ _ _ ha _
  rw [hsc]
  have hsum :
      ∑ h' : Fin 2, ∑ h : Fin 2,
        S.coreOp (Matrix.single .one .one 1) (if h = h' then Matrix.single h h' 1 else 0)
          (((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
            ((T.get h' : CMatrix (TC.Dat k)) * Matrix.single a' u' 1)) =
      if a = a' then S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1) else 0 := by
    calc ∑ h' : Fin 2, ∑ h : Fin 2,
          S.coreOp (Matrix.single .one .one 1) (if h = h' then Matrix.single h h' 1 else 0)
            (((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
              ((T.get h' : CMatrix (TC.Dat k)) * Matrix.single a' u' 1))
        = ∑ h' : Fin 2,
            S.coreOp (Matrix.single .one .one 1) (Matrix.single h' h' 1)
              (if a = a' then Matrix.single u u' 1 else 0) := by
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.sum_eq_single h']
          · rw [if_pos rfl, hmat h']
          · intro h _ hh; rw [if_neg hh, TC.Sectors.coreOp_zero_mid]
          · intro h0; exact absurd (Finset.mem_univ h') h0
      _ = S.coreOp (Matrix.single .one .one 1) 1 (if a = a' then Matrix.single u u' 1 else 0) := by
          rw [← coreOp_sum_mid_a, Matrix.sum_single_one]
      _ = if a = a' then S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1) else 0 := by
          split_ifs <;> simp [TC.Sectors.coreOp_zero_right]
  rw [hsum]
  split_ifs <;> simp

omit [Fintype κ] in
private theorem tagPJointLens_op_apply (Y : CMatrix (TC.Dat k × TC.Dat k)) (l l' : LC.Lab1 k κ) :
    (tagPJointLens.op Y) l l' =
      match l, l' with
      | .tagP j v, .tagP j' v' => Y (j, v) (j', v')
      | _, _ => 0 := by
  have hnone : ∀ x : LC.Lab1 k κ, (∀ j v, x ≠ .tagP j v) → tagPJointLens.get x = none := by
    intro x hx
    cases x with
    | tagP j v => exact absurd rfl (hx j v)
    | tagC _ _ | core _ _ | fail _ | idle | bot | unused =>
      simp [tagPJointLens, tagPInLens, tagPOutLens, TC.Lens.pair]
  cases l with
  | tagP j v =>
    cases l' with
    | tagP j' v' =>
      have hl : (tagPJointLens (k := k) (κ := κ)).link (.tagP j v) (.tagP j' v') =
          some ((j, v), (j', v')) := by
        simp [TC.Lens.link, tagPJointLens, tagPInLens, tagPOutLens, TC.Lens.pair]
      rw [TC.Lens.op_apply, hl]; rfl
    | tagC _ _ | core _ _ | fail _ | idle | bot | unused =>
      rw [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none (hnone _ (by simp))]; rfl
  | tagC _ _ | core _ _ | fail _ | idle | bot | unused =>
    rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (hnone _ (by simp))]; rfl

omit [Fintype κ] in
private theorem tagCJointLens_op_apply (Y : CMatrix (TC.Dat k × TC.Dat k)) (l l' : LC.Lab1 k κ) :
    (tagCJointLens.op Y) l l' =
      match l, l' with
      | .tagC u a, .tagC u' a' => Y (u, a) (u', a')
      | _, _ => 0 := by
  have hnone : ∀ x : LC.Lab1 k κ, (∀ u a, x ≠ .tagC u a) → tagCJointLens.get x = none := by
    intro x hx
    cases x with
    | tagC u a => exact absurd rfl (hx u a)
    | tagP _ _ | core _ _ | fail _ | idle | bot | unused =>
      simp [tagCJointLens, tagCInLens, tagCOutLens, TC.Lens.pair]
  cases l with
  | tagC u a =>
    cases l' with
    | tagC u' a' =>
      have hl : (tagCJointLens (k := k) (κ := κ)).link (.tagC u a) (.tagC u' a') =
          some ((u, a), (u', a')) := by
        simp [TC.Lens.link, tagCJointLens, tagCInLens, tagCOutLens, TC.Lens.pair]
      rw [TC.Lens.op_apply, hl]; rfl
    | tagP _ _ | core _ _ | fail _ | idle | bot | unused =>
      rw [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none (hnone _ (by simp))]; rfl
  | tagP _ _ | core _ _ | fail _ | idle | bot | unused =>
    rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (hnone _ (by simp))]; rfl

omit [Fintype κ] in
private theorem tagPOutLens_op_eq (E : CMatrix (TC.Dat k)) :
    (tagPOutLens (k := k) (κ := κ)).op E = tagPJointLens.op ((1 : CMatrix (TC.Dat k)) ⊗ₖ E) := by
  ext l l'
  rw [tagPJointLens_op_apply]
  cases l with
  | tagP j v =>
    cases l' with
    | tagP j' v' =>
      have hl : (tagPOutLens (k := k) (κ := κ)).link (.tagP j v) (.tagP j' v') =
          if j = j' then some (v, v') else none := by
        simp only [TC.Lens.link, tagPOutLens]
        by_cases hj : j = j' <;> simp [hj]
      rw [TC.Lens.op_apply, hl]
      dsimp only
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hj : j = j' <;> simp [hj]
    | tagC _ _ | core _ _ | fail _ | idle | bot | unused =>
      rw [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none rfl]; rfl
  | tagC _ _ | core _ _ | fail _ | idle | bot | unused =>
    rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none rfl]; rfl

omit [Fintype κ] in
private theorem tagCOutLens_op_eq (E : CMatrix (TC.Dat k)) :
    (tagCOutLens (k := k) (κ := κ)).op E = tagCJointLens.op ((1 : CMatrix (TC.Dat k)) ⊗ₖ E) := by
  ext l l'
  rw [tagCJointLens_op_apply]
  cases l with
  | tagC u a =>
    cases l' with
    | tagC u' a' =>
      have hl : (tagCOutLens (k := k) (κ := κ)).link (.tagC u a) (.tagC u' a') =
          if u = u' then some (a, a') else none := by
        simp only [TC.Lens.link, tagCOutLens]
        by_cases hu : u = u' <;> simp [hu]
      rw [TC.Lens.op_apply, hl]
      dsimp only
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hu : u = u' <;> simp [hu]
    | tagP _ _ | core _ _ | fail _ | idle | bot | unused =>
      rw [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none rfl]; rfl
  | tagP _ _ | core _ _ | fail _ | idle | bot | unused =>
    rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none rfl]; rfl

/-- `P`-tagged and `C`-tagged Kraus operators of `box1` have orthogonal ranges (paths `1` vs `0`). -/
theorem box1_kraus_tagP_adj_mul_tagC (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (j v u a : TC.Dat k) :
    ((LC.box1 S p η r X Z T).kraus (.tagP j v))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagC u a) =
      0 := by
  rw [LC.kraus_box1_tagP, LC.kraus_box1_tagC]
  simp only [LC.box1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Finset.mul_sum, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_one, TC.Sectors.coreOp_mul_coreOp,
    single_mul_single_path_a, reduceCtorEq, if_false,
    TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, smul_zero]

/-- `C`-tagged and `P`-tagged Kraus operators of `box1` have orthogonal ranges. -/
theorem box1_kraus_tagC_adj_mul_tagP (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (u a j v : TC.Dat k) :
    ((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagP j v) =
      0 := by
  have h := congrArg Matrix.conjTranspose (box1_kraus_tagP_adj_mul_tagC S p η r X Z T j v u a)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using h

/-- **Joint `P`-tag effect** (`[L9]`(2)): testing `Y` on `(I, O)` of a `P`-tagged call of `box1`
traces out the fresh leg `O` and applies `((1 - η) r / n) • Π_0 ⊗ 1_h ⊗ Tr_B Y` to the input.
This gives `LAppExceptionalA.EffectLE` with weight `1 / n` when `η, r ∈ [0, 1]`. -/
theorem box1_tagPJoint_effect (S : TC.Sectors k D) (p : ℝ) {η r : ℝ} (hη : η ≤ 1) (hr : 0 ≤ r)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (Y : CMatrix (TC.Dat k × TC.Dat k)) :
    ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
        (tagPJointLens.op Y) l l' •
          (((LC.box1 S p η r X Z T).kraus l)ᴴ * (LC.box1 S p η r X Z T).kraus l') =
      (((1 - η) * r / (2 ^ k : ℝ) : ℝ) : ℂ) •
        S.coreOp (Matrix.single .zero .zero 1) 1 (QIT.partialTraceB Y) := by
  have hinner : ∀ j v : TC.Dat k,
      ∑ l' : LC.Lab1 k κ,
        (tagPJointLens.op Y) (.tagP j v) l' •
          (((LC.box1 S p η r X Z T).kraus (.tagP j v))ᴴ *
            (LC.box1 S p η r X Z T).kraus l') =
      (((1 - η) * r / (2 ^ k : ℝ) : ℝ) : ℂ) •
        ∑ j' : TC.Dat k,
          Y (j, v) (j', v) •
            S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j j' 1) := by
    intro j v
    rw [LC.Lab1.sum_univ]
    simp only [tagPJointLens_op_apply, zero_smul, Finset.sum_const_zero, add_zero,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [box1_kraus_tagP_adj_mul_tagP_aux S p hη hr X Z T j v j' v, if_pos rfl, smul_comm]
    · intro v' _ hv'
      rw [box1_kraus_tagP_adj_mul_tagP_aux S p hη hr X Z T j v j' v', if_neg hv'.symm, smul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have houter :
      ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
        (tagPJointLens.op Y) l l' •
          (((LC.box1 S p η r X Z T).kraus l)ᴴ * (LC.box1 S p η r X Z T).kraus l') =
      ∑ j : TC.Dat k, ∑ v : TC.Dat k, ∑ l' : LC.Lab1 k κ,
        (tagPJointLens.op Y) (.tagP j v) l' •
          (((LC.box1 S p η r X Z T).kraus (.tagP j v))ᴴ *
            (LC.box1 S p η r X Z T).kraus l') := by
    rw [LC.Lab1.sum_univ]
    simp only [tagPJointLens_op_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [houter]
  simp_rw [hinner, ← Finset.smul_sum]
  congr 1
  calc ∑ j : TC.Dat k, ∑ v : TC.Dat k, ∑ j' : TC.Dat k,
          Y (j, v) (j', v) • S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j j' 1)
      = ∑ j : TC.Dat k, ∑ j' : TC.Dat k,
          (∑ v : TC.Dat k, Y (j, v) (j', v)) •
            S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j j' 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j' _ => (Finset.sum_smul).symm
    _ = S.coreOp (Matrix.single .zero .zero 1) 1
          (∑ j : TC.Dat k, ∑ j' : TC.Dat k,
            Matrix.single j j' (QIT.partialTraceB Y j j')) := by
        simp_rw [coreOp_sum_right_a]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [← TC.Sectors.coreOp_smul_right, Matrix.smul_single, smul_eq_mul, mul_one]
        rfl
    _ = S.coreOp (Matrix.single .zero .zero 1) 1 (QIT.partialTraceB Y) := by
        congr 1
        ext j j'
        simp only [Matrix.sum_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j']
          · simp
          · intro x' _ hx'; simp [hx']
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro x _ hx
          exact Finset.sum_eq_zero fun x' _ => by simp [hx]
        · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **Joint `C`-tag effect**: testing `Y` on `(I, O)` of a `C`-tagged return of `box1` traces out
the fresh leg `O` and applies `((1 - η) r p / n) • Π_1 ⊗ 1_h ⊗ Tr_B Y` to the input. -/
theorem box1_tagCJoint_effect (S : TC.Sectors k D) {p η r : ℝ} (hp : 0 ≤ p) (hη : η ≤ 1)
    (hr : 0 ≤ r) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (Y : CMatrix (TC.Dat k × TC.Dat k)) :
    ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
        (tagCJointLens.op Y) l l' •
          (((LC.box1 S p η r X Z T).kraus l)ᴴ * (LC.box1 S p η r X Z T).kraus l') =
      (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
        S.coreOp (Matrix.single .one .one 1) 1 (QIT.partialTraceB Y) := by
  have hcollapse : ∀ u a : TC.Dat k,
      ∑ l' : LC.Lab1 k κ,
        (tagCJointLens.op Y) (.tagC u a) l' •
          (((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ *
            (LC.box1 S p η r X Z T).kraus l') =
      (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
        ∑ u' : TC.Dat k,
          Y (u, a) (u', a) •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1) := by
    intro u a
    rw [LC.Lab1.sum_univ]
    simp only [tagCJointLens_op_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [box1_kraus_tagC_adj_mul_tagC_aux S hp hη hr X Z T u a u' a, if_pos rfl, smul_comm]
    · intro a' _ ha'
      rw [box1_kraus_tagC_adj_mul_tagC_aux S hp hη hr X Z T u a u' a', if_neg ha'.symm, smul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have houter :
      ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
        (tagCJointLens.op Y) l l' •
          (((LC.box1 S p η r X Z T).kraus l)ᴴ * (LC.box1 S p η r X Z T).kraus l') =
      ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ l' : LC.Lab1 k κ,
        (tagCJointLens.op Y) (.tagC u a) l' •
          (((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ *
            (LC.box1 S p η r X Z T).kraus l') := by
    rw [LC.Lab1.sum_univ]
    simp only [tagCJointLens_op_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
  rw [houter]
  simp_rw [hcollapse, ← Finset.smul_sum]
  congr 1
  calc ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ u' : TC.Dat k,
          Y (u, a) (u', a) • S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1)
      = ∑ u : TC.Dat k, ∑ u' : TC.Dat k,
          (∑ a : TC.Dat k, Y (u, a) (u', a)) •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u' _ => (Finset.sum_smul).symm
    _ = S.coreOp (Matrix.single .one .one 1) 1
          (∑ u : TC.Dat k, ∑ u' : TC.Dat k,
            Matrix.single u u' (QIT.partialTraceB Y u u')) := by
        simp_rw [coreOp_sum_right_a]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [← TC.Sectors.coreOp_smul_right, Matrix.smul_single, smul_eq_mul, mul_one]
        rfl
    _ = S.coreOp (Matrix.single .one .one 1) 1 (QIT.partialTraceB Y) := by
        congr 1
        ext u u'
        simp only [Matrix.sum_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single u']
          · simp
          · intro x' _ hx'; simp [hx']
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro x _ hx
          exact Finset.sum_eq_zero fun x' _ => by simp [hx]
        · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **Fresh `P`-tag effect** (`[L7]`): testing `E` on the fresh half `O` of a `P`-tagged call of
`box1` gives `Tr E • (((1 - η) r / n) • Π_0)` (giving `LAppExceptionalA.IsFresh` with weight
`1 / n` when `η, r ∈ [0, 1]`). -/
theorem box1_tagPOut_effect (S : TC.Sectors k D) (p : ℝ) {η r : ℝ} (hη : η ≤ 1) (hr : 0 ≤ r)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (E : CMatrix (TC.Dat k)) :
    ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
        (tagPOutLens.op E) l l' •
          (((LC.box1 S p η r X Z T).kraus l)ᴴ * (LC.box1 S p η r X Z T).kraus l') =
      E.trace • ((((1 - η) * r / (2 ^ k : ℝ) : ℝ) : ℂ) • S.pathProj .zero) := by
  have hpt : QIT.partialTraceB ((1 : CMatrix (TC.Dat k)) ⊗ₖ E) = E.trace • (1 : CMatrix (TC.Dat k)) := by
    ext j j'
    simp [QIT.partialTraceB, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, mul_comm]
  rw [tagPOutLens_op_eq, box1_tagPJoint_effect S p hη hr X Z T, hpt,
    TC.Sectors.coreOp_smul_right, smul_comm]
  rfl

/-- **Fresh `C`-tag effect** (`[L7]`): testing `E` on the fresh half `O` of a `C`-tagged return of
`box1` gives `Tr E • (((1 - η) r p / n) • Π_1)` (giving `LAppExceptionalA.IsFresh` with weight
`r p / n` when `p, η, r ∈ [0, 1]`). -/
theorem box1_tagCOut_effect (S : TC.Sectors k D) {p η r : ℝ} (hp : 0 ≤ p) (hη : η ≤ 1)
    (hr : 0 ≤ r) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (E : CMatrix (TC.Dat k)) :
    ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
        (tagCOutLens.op E) l l' •
          (((LC.box1 S p η r X Z T).kraus l)ᴴ * (LC.box1 S p η r X Z T).kraus l') =
      E.trace • ((((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) • S.pathProj .one) := by
  have hpt : QIT.partialTraceB ((1 : CMatrix (TC.Dat k)) ⊗ₖ E) = E.trace • (1 : CMatrix (TC.Dat k)) := by
    ext u u'
    simp [QIT.partialTraceB, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, mul_comm]
  rw [tagCOutLens_op_eq, box1_tagCJoint_effect S hp hη hr X Z T, hpt,
    TC.Sectors.coreOp_smul_right, smul_comm]
  rfl

end BoxFreshness

/-! ### Configuration spaces, register layouts and tag projectors -/

section Configs

variable {D : ℕ}

/-- The environment of a protocol on the regime-1 family `LCFamily1`. -/
abbrev LowEnv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  TC.Env P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)

/-- The run-space configurations `Omega` of the regime-1 family. -/
abbrev LowOmega (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  LC.Omega P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ)

/-- The output configurations `OmegaOut` of the regime-1 family. -/
abbrev LowOmegaOut (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  LC.OmegaOut P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ)

/-- The configurations of the path-0, dropped-control vector `ψ_π` (Def B.3, `force.tex`
`sec:both`): `(((F, h), z), (c, R, h'), env)` with final data `F`, target qubit `h`, junk `z`,
reference `Ref k = (c, R, h')` and environment `env`. -/
abbrev PsiCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  TC.Cfg ((TC.Dat k × Fin 2) × P.Junk) (LC.Ref k) P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)

/-- Intermediate configurations after applying the first Bell bra `⟨Φ|_{F, O_s}` at return slot `s`
and dropping tag `s`, retaining `I_s` as a center leg alongside `R`:
`((I_s, h, z), (c, R, h'), env)` (with `env s = none`). -/
abbrev MidCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  (TC.Dat k × Fin 2 × P.Junk) × LC.Ref k × LowEnv P k κ

/-- The remaining registers after `Γ_{st}` contracts `(F, O_s)`, `(I_s, O_t)`, `(R, I_t)` and drops
both tags (Def B.3: "Both maps leave the same registers, so we can take inner products of the
resulting vectors"): `((h, z), (c, h'), env)` (with `env s = none` and `env t = none`). -/
abbrev RestCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  (Fin 2 × P.Junk) × (Fin 2 × Fin 2) × LowEnv P k κ

instance instDecidableEqLowEnv (L k : ℕ) (κ : Type) [DecidableEq κ] :
    DecidableEq (TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :=
  letI : DecidableEq (Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) := inferInstance
  Fintype.decidablePiFintype

instance instDecidableEqRefLowEnv (L k : ℕ) (κ : Type) [DecidableEq κ] :
    DecidableEq (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqLowEnv L k κ)

instance instDecidableEqPsiCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) [DecidableEq κ] : DecidableEq (PsiCfg P k κ) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqRefLowEnv P.L k κ)

instance instDecidableEqMidCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) [DecidableEq κ] : DecidableEq (MidCfg P k κ) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqRefLowEnv P.L k κ)

instance instDecidableEqRestCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) [DecidableEq κ] : DecidableEq (RestCfg P k κ) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (instDecidableEqLowEnv P.L k κ))

/-- The data reference field `R` on `LC.Ref k = Fin 2 × Dat k × Fin 2`. -/
def refDataLens (k : ℕ) : TC.Lens (LC.Ref k) (TC.Dat k) :=
  (TC.Lens.whole (V := TC.Dat k)).fst.snd

theorem refDataLens_lawful (k : ℕ) : (refDataLens k).Lawful :=
  TC.Lens.Lawful.whole.fst.snd

@[simp] theorem refDataLens_get (k : ℕ) (r : LC.Ref k) : (refDataLens k).get r = some r.2.1 := rfl

@[simp] theorem refDataLens_set (k : ℕ) (c : Fin 2) (r : TC.Dat k) (h' : Fin 2) (r' : TC.Dat k) :
    (refDataLens k).set (c, r, h') r' = (c, r', h') := rfl

/-- The output data field `F` on `((Dat k × Fin 2) × P.Junk)` (always present on `PsiCfg`). -/
def psiOutLens (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) :
    TC.Lens ((TC.Dat k × Fin 2) × P.Junk) (TC.Dat k) :=
  (TC.Lens.whole (V := TC.Dat k)).fst.fst

theorem psiOutLens_lawful (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) :
    (psiOutLens P k).Lawful :=
  TC.Lens.Lawful.whole.fst.fst

/-- The output data field `F` on `((Fin 2 × Fin D) × P.Junk)` via the sector decomposition `S`. -/
def outDataLens {k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) :
    TC.Lens ((Fin 2 × Fin D) × P.Junk) (TC.Dat k) :=
  S.lens.snd.fst

theorem outDataLens_lawful {k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) : (outDataLens P S).Lawful :=
  S.lens_lawful.snd.fst

/-- The register layout on `Ref k × Env` (for tests on the reference and environment registers). -/
def refEnvRegs (L k : ℕ) (κ : Type) :
    TC.Regs (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) L k :=
  TC.Regs.refEnv (refDataLens k) (refDataLens_lawful k)

/-- The register layout on `PsiCfg P k κ`: `out` is `F`, `ref` is `R`, `Ireg s = slotIn s`,
`Oreg s = slotOut s`. -/
def psiRegs (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) :
    TC.Regs (PsiCfg P k κ) P.L k :=
  TC.Regs.cfg (psiOutLens P k) (refDataLens k) (psiOutLens_lawful P k) (refDataLens_lawful k)

/-- The register layout on `LowOmegaOut P k κ`. -/
def outRegs {k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (κ : Type) : TC.Regs (LowOmegaOut P k κ) P.L k :=
  TC.Regs.cfg (outDataLens P S) (refDataLens k) (outDataLens_lawful P S) (refDataLens_lawful k)

/-! ### Tag projectors on `Ref × Env` and on `PsiCfg` -/

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- The projector onto `P`-tagged calls at slot `s`, on `Ref k × LowEnv P k κ`. -/
def tagPProjEnv (s : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  Matrix.diagonal fun q => if isSlotTagP P s (q.2 s) then 1 else 0

variable (k κ) in
/-- The projector onto `C`-tagged returns at slot `s`, on `Ref k × LowEnv P k κ`. -/
def tagCProjEnv (s : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  Matrix.diagonal fun q => if isSlotTagC P s (q.2 s) then 1 else 0

variable (k κ) in
/-- The projector onto `P`-tagged calls at slot `s`, on `PsiCfg P k κ`. -/
def tagPProj (s : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  Matrix.diagonal fun ω => if isSlotTagP P s (ω.2.2 s) then 1 else 0

variable (k κ) in
/-- The projector onto `C`-tagged returns at slot `s`, on `PsiCfg P k κ`. -/
def tagCProj (s : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  Matrix.diagonal fun ω => if isSlotTagC P s (ω.2.2 s) then 1 else 0

theorem tagPProj_eq_one_kron (s : Fin P.L) :
    tagPProj P k κ s =
      (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ tagPProjEnv P k κ s := by
  ext ω ω'
  by_cases h1 : ω.1 = ω'.1 <;> by_cases h2 : ω.2 = ω'.2
  · have h : ω = ω' := Prod.ext h1 h2
    subst h
    simp [tagPProj, tagPProjEnv]
  · have h : ω ≠ ω' := fun heq => h2 (congrArg Prod.snd heq)
    simp [tagPProj, tagPProjEnv, h, h2]
  · have h : ω ≠ ω' := fun heq => h1 (congrArg Prod.fst heq)
    simp [tagPProj, tagPProjEnv, h, h1]
  · have h : ω ≠ ω' := fun heq => h1 (congrArg Prod.fst heq)
    simp [tagPProj, tagPProjEnv, h, h1]

theorem tagCProj_eq_one_kron (s : Fin P.L) :
    tagCProj P k κ s =
      (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ tagCProjEnv P k κ s := by
  ext ω ω'
  by_cases h1 : ω.1 = ω'.1 <;> by_cases h2 : ω.2 = ω'.2
  · have h : ω = ω' := Prod.ext h1 h2
    subst h
    simp [tagCProj, tagCProjEnv]
  · have h : ω ≠ ω' := fun heq => h2 (congrArg Prod.snd heq)
    simp [tagCProj, tagCProjEnv, h, h2]
  · have h : ω ≠ ω' := fun heq => h1 (congrArg Prod.fst heq)
    simp [tagCProj, tagCProjEnv, h, h1]
  · have h : ω ≠ ω' := fun heq => h1 (congrArg Prod.fst heq)
    simp [tagCProj, tagCProjEnv, h, h1]

theorem tagPProjEnv_isHermitian (s : Fin P.L) : (tagPProjEnv P k κ s).IsHermitian := by
  rw [tagPProjEnv, Matrix.isHermitian_diagonal_iff]
  intro q; split_ifs <;> simp

theorem tagCProjEnv_isHermitian (s : Fin P.L) : (tagCProjEnv P k κ s).IsHermitian := by
  rw [tagCProjEnv, Matrix.isHermitian_diagonal_iff]
  intro q; split_ifs <;> simp

theorem tagPProj_isHermitian (s : Fin P.L) : (tagPProj P k κ s).IsHermitian := by
  rw [tagPProj, Matrix.isHermitian_diagonal_iff]
  intro ω; split_ifs <;> simp

theorem tagCProj_isHermitian (s : Fin P.L) : (tagCProj P k κ s).IsHermitian := by
  rw [tagCProj, Matrix.isHermitian_diagonal_iff]
  intro ω; split_ifs <;> simp

variable [Fintype κ]

theorem tagPProjEnv_mul_self (s : Fin P.L) :
    tagPProjEnv P k κ s * tagPProjEnv P k κ s = tagPProjEnv P k κ s := by
  rw [tagPProjEnv, Matrix.diagonal_mul_diagonal]
  congr 1; funext q; split_ifs <;> simp

theorem tagCProjEnv_mul_self (s : Fin P.L) :
    tagCProjEnv P k κ s * tagCProjEnv P k κ s = tagCProjEnv P k κ s := by
  rw [tagCProjEnv, Matrix.diagonal_mul_diagonal]
  congr 1; funext q; split_ifs <;> simp

private theorem commute_diag_op_of_pres {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (pred : Ω → Bool)
    (hpred : ∀ ω w, pred (ℓ.set ω w) = pred ω) (A : Matrix V V ℂ) :
    Commute (Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0) (ℓ.op A) := by
  change (Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0) * ℓ.op A =
    ℓ.op A * (Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0)
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases hl : ℓ.link ω ω' with
  | none => simp [TC.Lens.op_apply, hl]
  | some p =>
    obtain ⟨v, v'⟩ := p
    have hs : ℓ.set ω v' = ω' := ((TC.Lens.link_eq_some_iff hℓ).mp hl).2
    rw [← hs, hpred ω v']
    simp [TC.Lens.op_apply, mul_comm]

private theorem diag_mul_op_one_of_isSome {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (pred : Ω → Bool)
    (hpres : ∀ ω, pred ω = true → (ℓ.get ω).isSome = true) :
    (Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0) * ℓ.op 1 =
      Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0 := by
  ext ω ω'
  rw [Matrix.diagonal_mul]
  cases hω : ℓ.get ω with
  | none =>
    simp only [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none hω, Option.elim_none, mul_zero,
      Matrix.diagonal_apply]
    split_ifs with heq hp
    · have := hpres ω hp; simp [hω] at this
    · rfl
    · rfl
  | some v =>
    have h1 : ℓ.op 1 ω ω' = if ω = ω' then 1 else 0 := by
      rw [TC.Lens.op_apply]
      cases hl : ℓ.link ω ω' with
      | none =>
        simp only [Option.elim_none]
        rw [if_neg]
        intro heq; subst heq
        have := (TC.Lens.link_eq_some_iff hℓ).mpr ⟨hω, hℓ.set_get ω v hω⟩
        rw [hl] at this; cases this
      | some p =>
        obtain ⟨p1, p2⟩ := p
        obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
        have hp1 : p1 = v := Option.some.inj (hg.symm.trans hω)
        subst hp1
        simp only [Option.elim_some]
        by_cases hp : p1 = p2
        · subst hp; rw [if_pos ((hℓ.set_get ω p1 hω).symm.trans hs)]; simp
        · rw [if_neg]
          · simp [hp]
          · intro heq; subst heq
            have h' := congrArg ℓ.get hs
            rw [hℓ.get_set, hω, Option.map_some] at h'
            exact hp (Option.some.inj h').symm
    rw [h1, Matrix.diagonal_apply]
    by_cases heq : ω = ω' <;> simp [heq]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagP_map_inField (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (w : TC.Dat k) :
    isSlotTagP P s (o.map fun l => (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ)
      (k := k)).set l w) = isSlotTagP P s o := by
  cases o with
  | none => rfl
  | some x =>
    cases x with
    | inl l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagP, isTagPLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    | inr l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagP, isTagPLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagP_map_outField (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (w : TC.Dat k) :
    isSlotTagP P s (o.map fun l => (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ)
      (k := k)).set l w) = isSlotTagP P s o := by
  cases o with
  | none => rfl
  | some x =>
    cases x with
    | inl l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagP, isTagPLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    | inr l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagP, isTagPLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagC_map_inField (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (w : TC.Dat k) :
    isSlotTagC P s (o.map fun l => (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ)
      (k := k)).set l w) = isSlotTagC P s o := by
  cases o with
  | none => rfl
  | some x =>
    cases x with
    | inl l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagC, isTagCLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    | inr l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagC, isTagCLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagC_map_outField (s : Fin P.L)
    (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (w : TC.Dat k) :
    isSlotTagC P s (o.map fun l => (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ)
      (k := k)).set l w) = isSlotTagC P s o := by
  cases o with
  | none => rfl
  | some x =>
    cases x with
    | inl l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagC, isTagCLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    | inr l => cases l <;> cases hs : P.pattern s <;>
        simp [isSlotTagC, isTagCLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagP_refEnv_set (s : Fin P.L) (a : TC.Addr P.L)
    (q : LC.Ref k × LowEnv P k κ) (w : TC.Dat k) :
    isSlotTagP P s ((((refEnvRegs P.L k κ).lens a).set q w).2 s) = isSlotTagP P s (q.2 s) := by
  cases a with
  | out => rfl
  | ref => rfl
  | slotIn t =>
    by_cases h : s = t
    · subst h
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
        TC.Lens.pi, Function.update_self, TC.Lens.option]
      exact isSlotTagP_map_inField P s (q.2 s) w
    · simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
        TC.Lens.pi, Function.update_of_ne h]
  | slotOut t =>
    by_cases h : s = t
    · subst h
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotOutLens,
        TC.Lens.pi, Function.update_self, TC.Lens.option]
      exact isSlotTagP_map_outField P s (q.2 s) w
    · simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotOutLens,
        TC.Lens.pi, Function.update_of_ne h]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagC_refEnv_set (s : Fin P.L) (a : TC.Addr P.L)
    (q : LC.Ref k × LowEnv P k κ) (w : TC.Dat k) :
    isSlotTagC P s ((((refEnvRegs P.L k κ).lens a).set q w).2 s) = isSlotTagC P s (q.2 s) := by
  cases a with
  | out => rfl
  | ref => rfl
  | slotIn t =>
    by_cases h : s = t
    · subst h
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
        TC.Lens.pi, Function.update_self, TC.Lens.option]
      exact isSlotTagC_map_inField P s (q.2 s) w
    · simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
        TC.Lens.pi, Function.update_of_ne h]
  | slotOut t =>
    by_cases h : s = t
    · subst h
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotOutLens,
        TC.Lens.pi, Function.update_self, TC.Lens.option]
      exact isSlotTagC_map_outField P s (q.2 s) w
    · simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotOutLens,
        TC.Lens.pi, Function.update_of_ne h]

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagP_psi_set (s : Fin P.L) (a : TC.Addr P.L)
    (ω : PsiCfg P k κ) (w : TC.Dat k) :
    isSlotTagP P s ((((psiRegs P k κ).lens a).set ω w).2.2 s) = isSlotTagP P s (ω.2.2 s) := by
  by_cases ha : a = .out
  · subst ha; rfl
  · show isSlotTagP P s (((TC.cfgLens (psiOutLens P k) (refDataLens k) a).set ω w).2.2 s) = _
    rw [TC.cfgLens_of_ne_out _ _ ha]
    exact isSlotTagP_refEnv_set P s a ω.2 w

omit [Fintype κ] [DecidableEq κ] in
private theorem isSlotTagC_psi_set (s : Fin P.L) (a : TC.Addr P.L)
    (ω : PsiCfg P k κ) (w : TC.Dat k) :
    isSlotTagC P s ((((psiRegs P k κ).lens a).set ω w).2.2 s) = isSlotTagC P s (ω.2.2 s) := by
  by_cases ha : a = .out
  · subst ha; rfl
  · show isSlotTagC P s (((TC.cfgLens (psiOutLens P k) (refDataLens k) a).set ω w).2.2 s) = _
    rw [TC.cfgLens_of_ne_out _ _ ha]
    exact isSlotTagC_refEnv_set P s a ω.2 w

private theorem pres_pair_set {Ω V W : Type*} {ℓ₁ : TC.Lens Ω V} {ℓ₂ : TC.Lens Ω W}
    (pred : Ω → Bool) (h1 : ∀ ω v, pred (ℓ₁.set ω v) = pred ω)
    (h2 : ∀ ω w, pred (ℓ₂.set ω w) = pred ω) (ω : Ω) (p : V × W) :
    pred ((ℓ₁.pair ℓ₂).set ω p) = pred ω := by
  simp only [TC.Lens.pair]
  split_ifs
  · rw [h1, h2]
  · rfl

theorem tagPProjEnv_commute_op1 (s : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (tagPProjEnv P k κ s) ((refEnvRegs P.L k κ).op1 a A) :=
  commute_diag_op_of_pres ((refEnvRegs P.L k κ).lawful a)
    (fun q => isSlotTagP P s (q.2 s)) (isSlotTagP_refEnv_set P s a) A

theorem tagCProjEnv_commute_op1 (s : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (tagCProjEnv P k κ s) ((refEnvRegs P.L k κ).op1 a A) :=
  commute_diag_op_of_pres ((refEnvRegs P.L k κ).lawful a)
    (fun q => isSlotTagC P s (q.2 s)) (isSlotTagC_refEnv_set P s a) A

theorem tagPProj_mul_self (s : Fin P.L) : tagPProj P k κ s * tagPProj P k κ s = tagPProj P k κ s := by
  rw [tagPProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext ω; split_ifs <;> simp

theorem tagCProj_mul_self (s : Fin P.L) : tagCProj P k κ s * tagCProj P k κ s = tagCProj P k κ s := by
  rw [tagCProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext ω; split_ifs <;> simp

theorem tagPProj_mul_tagCProj (s : Fin P.L) : tagPProj P k κ s * tagCProj P k κ s = 0 := by
  rw [tagPProj, tagCProj, Matrix.diagonal_mul_diagonal]
  ext ω ω'
  by_cases h : ω = ω'
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
    split_ifs with hP hC
    · exact absurd ⟨hP, hC⟩ (not_isSlotTagP_and_isSlotTagC P s _)
    · simp
    · simp
    · simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem tagPProj_commute_tagCProj (s t : Fin P.L) :
    Commute (tagPProj P k κ s) (tagCProj P k κ t) := by
  change tagPProj P k κ s * tagCProj P k κ t = tagCProj P k κ t * tagPProj P k κ s
  simp only [tagPProj, tagCProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext ω; exact mul_comm _ _

theorem tagPProj_commute_op1 (s : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (tagPProj P k κ s) ((psiRegs P k κ).op1 a A) :=
  commute_diag_op_of_pres ((psiRegs P k κ).lawful a)
    (fun ω => isSlotTagP P s (ω.2.2 s)) (isSlotTagP_psi_set P s a) A

theorem tagCProj_commute_op1 (s : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (tagCProj P k κ s) ((psiRegs P k κ).op1 a A) :=
  commute_diag_op_of_pres ((psiRegs P k κ).lawful a)
    (fun ω => isSlotTagC P s (ω.2.2 s)) (isSlotTagC_psi_set P s a) A

theorem tagPProj_commute_op2 (s : Fin P.L) {a b : TC.Addr P.L} (hab : a ≠ b)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (tagPProj P k κ s) ((psiRegs P k κ).op2 a b B) :=
  commute_diag_op_of_pres ((psiRegs P k κ).pair_lawful hab)
    (fun ω => isSlotTagP P s (ω.2.2 s))
    (pres_pair_set (fun (ω : PsiCfg P k κ) => isSlotTagP P s (ω.2.2 s))
      (isSlotTagP_psi_set P s a) (isSlotTagP_psi_set P s b)) B

theorem tagCProj_commute_op2 (s : Fin P.L) {a b : TC.Addr P.L} (hab : a ≠ b)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (tagCProj P k κ s) ((psiRegs P k κ).op2 a b B) :=
  commute_diag_op_of_pres ((psiRegs P k κ).pair_lawful hab)
    (fun ω => isSlotTagC P s (ω.2.2 s))
    (pres_pair_set (fun (ω : PsiCfg P k κ) => isSlotTagC P s (ω.2.2 s))
      (isSlotTagC_psi_set P s a) (isSlotTagC_psi_set P s b)) B

theorem tagPProj_mul_op1_slotIn_one (s : Fin P.L) :
    tagPProj P k κ s * (psiRegs P k κ).op1 (Ireg s) 1 = tagPProj P k κ s :=
  diag_mul_op_one_of_isSome ((psiRegs P k κ).lawful (Ireg s))
    (fun ω => isSlotTagP P s (ω.2.2 s)) fun ω hP => by
      obtain ⟨j, v, hjv⟩ := (isSlotTagP_eq_true_iff P s _).mp hP
      rw [psiRegs, TC.Regs.cfg_get_slotIn, hjv]
      cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]

theorem tagPProj_mul_op1_slotOut_one (s : Fin P.L) :
    tagPProj P k κ s * (psiRegs P k κ).op1 (Oreg s) 1 = tagPProj P k κ s :=
  diag_mul_op_one_of_isSome ((psiRegs P k κ).lawful (Oreg s))
    (fun ω => isSlotTagP P s (ω.2.2 s)) fun ω hP => by
      obtain ⟨j, v, hjv⟩ := (isSlotTagP_eq_true_iff P s _).mp hP
      rw [psiRegs, TC.Regs.cfg_get_slotOut, hjv]
      cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]

theorem tagCProj_mul_op1_slotIn_one (s : Fin P.L) :
    tagCProj P k κ s * (psiRegs P k κ).op1 (Ireg s) 1 = tagCProj P k κ s :=
  diag_mul_op_one_of_isSome ((psiRegs P k κ).lawful (Ireg s))
    (fun ω => isSlotTagC P s (ω.2.2 s)) fun ω hC => by
      obtain ⟨u, a, hua⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
      rw [psiRegs, TC.Regs.cfg_get_slotIn, hua]
      cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]

theorem tagCProj_mul_op1_slotOut_one (s : Fin P.L) :
    tagCProj P k κ s * (psiRegs P k κ).op1 (Oreg s) 1 = tagCProj P k κ s :=
  diag_mul_op_one_of_isSome ((psiRegs P k κ).lawful (Oreg s))
    (fun ω => isSlotTagC P s (ω.2.2 s)) fun ω hC => by
      obtain ⟨u, a, hua⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
      rw [psiRegs, TC.Regs.cfg_get_slotOut, hua]
      cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]

theorem tagPProjEnv_mul_op1_slotOut_one (s : Fin P.L) :
    tagPProjEnv P k κ s * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = tagPProjEnv P k κ s :=
  diag_mul_op_one_of_isSome ((refEnvRegs P.L k κ).lawful (Oreg s))
    (fun q => isSlotTagP P s (q.2 s)) fun q hP => by
      obtain ⟨j, v, hjv⟩ := (isSlotTagP_eq_true_iff P s _).mp hP
      change ((q.2 s).bind (TC.HasData.outField (k := k)).get).isSome = true
      rw [hjv]
      cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]

theorem tagCProjEnv_mul_op1_slotOut_one (s : Fin P.L) :
    tagCProjEnv P k κ s * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = tagCProjEnv P k κ s :=
  diag_mul_op_one_of_isSome ((refEnvRegs P.L k κ).lawful (Oreg s))
    (fun q => isSlotTagC P s (q.2 s)) fun q hC => by
      obtain ⟨u, a, hua⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
      change ((q.2 s).bind (TC.HasData.outField (k := k)).get).isSome = true
      rw [hua]
      cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]

end Configs

end

end Indefinite.LApp
