import Indefinite.LAppTransfer
import Indefinite.LAppLoewner

/-!
# Low-range weights of Appendix D, part A: generic register layer (`LAppWeightsDefA`)

First, self-contained part of the Tier C module `LAppWeightsDef` (row `LAppWeightsDef` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppFirstTerm`, `LAppDyadic`, `LAppMeanLow`,
`LAppNormLow`, `LAppRetained`, `LAppFixedWeights`) import `Indefinite.LAppWeightsDef`, which
imports and re-exports this file.

**Paper.**  Appendix D (`sections/weights.tex`), opening (`eq:weightsB`, `eq:weightsE`),
subsection `app:symbols` (`eq:transfer`), subsection `app:derivlow` (lines 218–225, 252–258),
and Appendix C (`sections/locations.tex`), subsection `app:fixed` (lines 292–298):
* `L_t = Π^P_t Φ_{R I_t}`, `K_t = (1 + θ ∑_{j < t} L_j)⁻¹`, `B_t = D_Rᴴ K_t L_t K_t D_R`;
* `R_s = [(1 + λ ∑_{i < s} Π^C_i Φ_{Y I_i})⁻¹]^{T_Y}_{Y → I_s}`, `P_{st} = Π^C_s Π^P_t Φ_{I_s O_t}`,
  `E_{st} = E_{O_t}ᴴ R_s P_{st} R_s E_{O_t}`;
* `∑_t B_t ⪯ ((1 + θ) / θ) I`, `0 ⪯ B_t ⪯ I`, `∑_t B_t² ⪯ ((1 + θ) / θ) I`;
* `0 ⪯ R_s ⪯ (1 + λ) I`, `∑_{s < t} E_{st} ⪯ ((1 + λ) / λ) I`;
* `av_{O_t} E_{st} = N⁻¹ R_s ((E Eᴴ)ᵀ)_{I_s} R_s` (with the tag projectors `Π^C_s Π^P_t`), hence
  `av_{O_t} E_{st} ⪯ N⁻¹ Π^C_s Π^P_t R_s² ⪯ ((1 + λ)² / N) I`;
* `[X3]` (`app:fixed`): `L_t (1 - K_t)² L_t ⪯ (θ |{j ∈ outSlots | j < t}| / N) L_t`.

**Plan.**  Tier C outline Part 5.7 (row `LAppWeightsDef`: imports `LAppOrderedMass`,
`LAppTransfer`, `LAppLoewner`), Part 3.2 (split rule), R6, R9; lower-bound appendix outline Def B.4,
`[L13]`, `[L14]`, `[L21]`, `[L23]`, `[X3]`, and §5.3 entry `LAppWeightsDef` (`Kt`, `Bt`, `Rs`,
`Est`, `sum_Bt_le`, `Bt_le_one`, `sum_Est_le`, `avOut_Est`).

## Design

To avoid duplicating proofs across `PsiCfg` (`LAppRetained`, `LAppFixedWeights`), `Ref k × LowEnv`
(`LAppMeanLow`, `LAppNormLow`, `LAppDerivLow`), `MidCfg` (`LAppFirstTerm`, `LAppDyadic`), and the
auxiliary-`Y` space `(Ref k × LowEnv) × Dat k` (`LAppNormLow`: `D_s = E_Yᴴ R_s Φ_{I_s Y} R_s E_Y`),
every weight is defined here for an arbitrary register layout `ℛ : TC.Regs Ω L k` equipped with
`TagProjData ℛ` (commuting Hermitian idempotents `tagP, tagC` commuting with `ℛ.op1` and absorbing
the presence projectors of `slotIn s` and `slotOut s`).  Moreover, `weightRAt` accepts any center
address `cAddr` (`.slotIn s` on `PsiCfg`/`RefEnv`, `.out` on `MidCfg`), and `weightEAt` accepts
any outward address `outAddr` and projector `pTag` (`.slotOut t` and `tagP t` for `E_{st}`, `.out`
and `1` for `D_s` in `LAppNormLow`).

## Contents

* `TagProjData`, `commute_op2_of_commute_op1`, and the tag-slice projectors `tagBlockProj`
  (decomposing `Ω` by the subset `U ⊆ S` of tagged earlier slots, so `LAppTransfer` applies block
  by block).
* Outward-list weights `weightL`, `weightK`, `weightB` with positivity, bounds, contractions,
  `sum_weightK_weightL_weightK_le`, `sum_weightB_le`, `sum_weightB_sq_le`,
  `weightL_mul_one_sub_weightK_sq_mul_weightL_le`, and commutation/tag-absorption lemmas.
* Return-list transferred weights `retSumAt`, `bellResolventAt`, `weightRAt`, `weightPAt`,
  `weightEAt` with `tagBlockProj_mul_weightRAt`, `weightRAt_eq_sum_blocks`, `weightRAt_bounds`,
  `weightRAt_transfer`, `sum_weightRAt_bell_le(_univ)`, `weightEAt_le`, `sum_weightEAt_le(_univ)`,
  `avOut_weightEAt`, `avOut_weightEAt_le_sq`, `avOut_weightEAt_le`, `sum_avOut_weightEAt_le`, and
  commutation/tag-absorption lemmas.

## Proof routes

* `commute_op2_of_commute_op1`: write `B = ∑ p q, B p q • (Matrix.single p.1 q.1 1 ⊗ₖ
  Matrix.single p.2 q.2 1)` via `Matrix.matrix_eq_sum_single`, apply `ℛ.op2_sum`, `ℛ.op2_smul`,
  `(ℛ.op1_mul_op1 hab _ _).symm`, and `Commute.sum_right`/`smul_right`/`mul_right`.
* `tagBlockProj_*`: induction on `S` with `Finset.induction_on` and
  `Finset.noncommProd_insert_of_notMem` (or `noncommProd_comm`); for `mul_of_ne`, pick `i ∈ S`
  in the symmetric difference of `U₁` and `U₂`, giving `tag i * (1 - tag i) = 0`.
* `weightK_*`, `weightB_*`, `sum_weightK_weightL_weightK_le`, `sum_weightB_le`,
  `sum_weightB_sq_le`: rewrite `weightK` via `weightK_eq_resolventWeight`, apply
  `LC.resolventWeight_posDef`, `LC.resolventWeight_le_one`, `LC.mul_mul_le_one_of_le_one`,
  `LC.resolvent_sum_le`, `conjTranspose_mul_mul_le_smul_one`, and for `B_t² ≤ B_t` note
  `B_t - B_t² = √B_t (1 - B_t) √B_t ≥ 0` (or `TC.cfc_le_cfc_of_le` with `x² ≤ x` on `[0, 1]`).
* `weightL_mul_one_sub_weightK_sq_mul_weightL_le`: `0 ≤ 1 - K_t ≤ 1` gives `(1 - K_t)² ≤ 1 - K_t
  ≤ θ ∑_{j < t} L_j` (`LC.one_sub_resolventWeight_le`); apply `TC.conjTranspose_mul_mul_le` with
  `L_t`, then `ℛ.bell_contract` on distinct `.ref, .slotIn t, .slotIn j` (`j < t`).
* `tagBlockProj_mul_retSumAt` / `bellResolventAt` / `weightRAt`: for `U ∈ S.powerset`, `Π_U`
  commutes with `A = 1 + lam • retSumAt` and `B = 1 + lam • Ssum ℛ cAddr (U.image .slotIn)`, and
  `Π_U * A = Π_U * B`; since `A, B` are positive definite, `Π_U * A⁻¹ = Π_U * A⁻¹ * B * B⁻¹ =
  Π_U * B⁻¹`; push `Π_U` through `ℛ.ptAt cAddr` by `ℛ.ptAt_mul_left`.
* `weightRAt_bounds`, `weightRAt_transfer`: multiply by `∑ U, Π_U = 1`, commute `Π_U` through,
  and apply `transfer_bounds` / `bell_weight_transfer` on each block `U`.
* `sum_weightRAt_bell_le`: set `P' i = if i ∈ retSlots then tagC i * ℛ.bellAt yAddr (.slotIn i)
  else 0`, identify `bellResolventAt` with `LC.resolventWeight lam P' s`, apply
  `weightRAt_transfer`, and finish with `LC.resolvent_sum_le`.
* `sum_weightEAt_le`: commute `ℛ.op1 outAddr E₀` past `weightRAt`, apply
  `conjTranspose_mul_mul_le_smul_one` (from `‖E₀‖ ≤ 1`), commute `pTag` out, and apply
  `sum_weightRAt_bell_le`.
* `avOut_weightEAt`: push `tagC s`, `pTag`, `weightRAt` outside `ℛ.avAt outAddr` (`avAt_mul_left`,
  `avAt_mul_right`), move `E₀ᴴ` and `E₀` across `bellAt outAddr cAddr` (`bell_transfer_left`,
  `bell_transfer`) to `cAddr`, pull them outside `avAt outAddr`, apply `ℛ.avAt_bell`, simplify
  `pTag * op1 outAddr 1 = pTag`, and combine `(E₀ᴴ)ᵀ * E₀ᵀ = (E₀ * E₀ᴴ)ᵀ`.

Private helpers go in the namespace `Indefinite.LApp.LAppWeightsDefAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Tag-projector bundles and tag-subset block decompositions -/

section TagProjs

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

/-- Commuting Hermitian idempotent tag projectors attached to a register layout `ℛ : TC.Regs Ω L k`,
abstracting `tagPProj`/`tagCProj` on `PsiCfg`, `tagPProjEnv`/`tagCProjEnv` on `Ref × Env`, and
their counterparts on `MidCfg` and `(Ref × Env) × Dat k`. -/
structure TagProjData (ℛ : TC.Regs Ω L k) where
  tagP : Fin L → CMatrix Ω
  tagC : Fin L → CMatrix Ω
  tagP_isHermitian : ∀ s, (tagP s).IsHermitian
  tagC_isHermitian : ∀ s, (tagC s).IsHermitian
  tagP_mul_self : ∀ s, tagP s * tagP s = tagP s
  tagC_mul_self : ∀ s, tagC s * tagC s = tagC s
  tagP_commute_tagP : ∀ s t, Commute (tagP s) (tagP t)
  tagC_commute_tagC : ∀ s t, Commute (tagC s) (tagC t)
  tagP_commute_tagC : ∀ s t, Commute (tagP s) (tagC t)
  tagP_commute_op1 : ∀ s a A, Commute (tagP s) (ℛ.op1 a A)
  tagC_commute_op1 : ∀ s a A, Commute (tagC s) (ℛ.op1 a A)
  tagP_mul_slotIn_one : ∀ s, tagP s * ℛ.op1 (.slotIn s) 1 = tagP s
  tagP_mul_slotOut_one : ∀ s, tagP s * ℛ.op1 (.slotOut s) 1 = tagP s
  tagC_mul_slotIn_one : ∀ s, tagC s * ℛ.op1 (.slotIn s) 1 = tagC s
  tagC_mul_slotOut_one : ∀ s, tagC s * ℛ.op1 (.slotOut s) 1 = tagC s

/-- Any matrix commuting with every single-register operator `ℛ.op1 a A` commutes with every
pair operator `ℛ.op2 a b B` (`a ≠ b`). -/
theorem commute_op2_of_commute_op1 (ℛ : TC.Regs Ω L k) {X : CMatrix Ω}
    (hX : ∀ a A, Commute X (ℛ.op1 a A)) {a b : TC.Addr L} (hab : a ≠ b)
    (B : CMatrix (TC.Dat k × TC.Dat k)) : Commute X (ℛ.op2 a b B) := by
  have hB : B = ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
      B p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single (x₁, x₂)]
    · rw [Finset.sum_eq_single (y₁, y₂)]
      · simp
      · rintro ⟨q₁, q₂⟩ _ hq
        have : ¬ (q₁ = y₁ ∧ q₂ = y₂) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
        by_cases h1 : q₁ = y₁
        · have h2 : q₂ ≠ y₂ := fun h2 => this ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨p₁, p₂⟩ _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : p₁ = x₁
      · have h2 : p₂ ≠ x₂ := fun h2 => hp (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hB, ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  rw [ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun q _ => ?_
  rw [ℛ.op2_smul, ← ℛ.op1_mul_op1 hab]
  exact ((hX a _).mul_right (hX b _)).smul_right _

theorem commute_bellAt_of_commute_op1 (ℛ : TC.Regs Ω L k) {X : CMatrix Ω}
    (hX : ∀ a A, Commute X (ℛ.op1 a A)) {a b : TC.Addr L} (hab : a ≠ b) :
    Commute X (ℛ.bellAt a b) :=
  commute_op2_of_commute_op1 ℛ hX hab (LC.bellProj (TC.Dat k))

theorem commute_ptAt_of_commute_op1 (ℛ : TC.Regs Ω L k) {X : CMatrix Ω}
    (hX : ∀ a A, Commute X (ℛ.op1 a A)) (a : TC.Addr L) (Y : CMatrix Ω)
    (hXY : Commute X Y) : Commute X (ℛ.ptAt a Y) := by
  change X * ℛ.ptAt a Y = ℛ.ptAt a Y * X
  rw [← ℛ.ptAt_mul_left (hX a), ← ℛ.ptAt_mul_right (hX a), hXY.eq]

theorem commute_avAt_of_commute_op1 (ℛ : TC.Regs Ω L k) {X : CMatrix Ω}
    (hX : ∀ a A, Commute X (ℛ.op1 a A)) (a : TC.Addr L) (Y : CMatrix Ω)
    (hXY : Commute X Y) : Commute X (ℛ.avAt a Y) := by
  change X * ℛ.avAt a Y = ℛ.avAt a Y * X
  rw [← ℛ.avAt_mul_left (hX a), ← ℛ.avAt_mul_right (hX a), hXY.eq]

/-- Projector onto configurations whose tagged subset within `S` is `U` (for pairwise commuting
idempotents `tag i`). -/
def tagBlockProj (tag : Fin L → CMatrix Ω) (hcomm : ∀ i j, Commute (tag i) (tag j))
    (S U : Finset (Fin L)) : CMatrix Ω :=
  S.noncommProd (fun i => if i ∈ U then tag i else 1 - tag i) (by
    intro i _ j _ _
    change Commute (if i ∈ U then tag i else 1 - tag i) (if j ∈ U then tag j else 1 - tag j)
    split_ifs
    · exact hcomm i j
    · exact (Commute.one_right _).sub_right (hcomm i j)
    · exact (Commute.one_left _).sub_left (hcomm i j)
    · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm i j)))

theorem tagBlockProj_empty (tag : Fin L → CMatrix Ω) (hcomm : ∀ i j, Commute (tag i) (tag j))
    (U : Finset (Fin L)) : tagBlockProj tag hcomm ∅ U = 1 := by
  simp [tagBlockProj]

theorem tagBlockProj_insert (tag : Fin L → CMatrix Ω) (hcomm : ∀ i j, Commute (tag i) (tag j))
    {a : Fin L} {S : Finset (Fin L)} (ha : a ∉ S) (U : Finset (Fin L)) :
    tagBlockProj tag hcomm (insert a S) U =
      (if a ∈ U then tag a else 1 - tag a) * tagBlockProj tag hcomm S U := by
  simp only [tagBlockProj, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]

private theorem tagBlockProj_congr (tag : Fin L → CMatrix Ω)
    (hcomm : ∀ i j, Commute (tag i) (tag j)) (S : Finset (Fin L)) {U₁ U₂ : Finset (Fin L)}
    (h : ∀ i ∈ S, (i ∈ U₁ ↔ i ∈ U₂)) :
    tagBlockProj tag hcomm S U₁ = tagBlockProj tag hcomm S U₂ := by
  unfold tagBlockProj
  refine Finset.noncommProd_congr rfl (fun i hi => ?_) _
  by_cases hi1 : i ∈ U₁
  · rw [if_pos hi1, if_pos ((h i hi).mp hi1)]
  · rw [if_neg hi1, if_neg (mt (h i hi).mpr hi1)]

theorem tagBlockProj_commute (tag : Fin L → CMatrix Ω) (hcomm : ∀ i j, Commute (tag i) (tag j))
    (S U : Finset (Fin L)) {X : CMatrix Ω} (hX : ∀ i ∈ S, Commute X (tag i)) :
    Commute X (tagBlockProj tag hcomm S U) := by
  induction S using Finset.induction_on with
  | empty => rw [tagBlockProj_empty]; exact Commute.one_right _
  | insert a S ha ih =>
    rw [tagBlockProj_insert tag hcomm ha U]
    have hfa : Commute X (if a ∈ U then tag a else 1 - tag a) := by
      split_ifs
      · exact hX a (Finset.mem_insert_self a S)
      · exact (Commute.one_right X).sub_right (hX a (Finset.mem_insert_self a S))
    exact hfa.mul_right (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

theorem tagBlockProj_isHermitian (tag : Fin L → CMatrix Ω)
    (hherm : ∀ i, (tag i).IsHermitian) (hcomm : ∀ i j, Commute (tag i) (tag j))
    (S U : Finset (Fin L)) : (tagBlockProj tag hcomm S U).IsHermitian := by
  induction S using Finset.induction_on with
  | empty => rw [tagBlockProj_empty]; exact Matrix.isHermitian_one
  | insert a S ha ih =>
    rw [tagBlockProj_insert tag hcomm ha U, Matrix.IsHermitian, Matrix.conjTranspose_mul, ih.eq]
    have hfaH : (if a ∈ U then tag a else 1 - tag a).IsHermitian := by
      split_ifs
      · exact hherm a
      · exact Matrix.isHermitian_one.sub (hherm a)
    have hfc : Commute (if a ∈ U then tag a else 1 - tag a) (tagBlockProj tag hcomm S U) := by
      refine tagBlockProj_commute tag hcomm S U fun i _ => ?_
      split_ifs
      · exact hcomm a i
      · exact (Commute.one_left _).sub_left (hcomm a i)
    rw [hfaH.eq, hfc.symm.eq]

theorem tagBlockProj_mul_self (tag : Fin L → CMatrix Ω)
    (hidem : ∀ i, tag i * tag i = tag i) (hcomm : ∀ i j, Commute (tag i) (tag j))
    (S U : Finset (Fin L)) :
    tagBlockProj tag hcomm S U * tagBlockProj tag hcomm S U = tagBlockProj tag hcomm S U := by
  induction S using Finset.induction_on with
  | empty => rw [tagBlockProj_empty, Matrix.mul_one]
  | insert a S ha ih =>
    rw [tagBlockProj_insert tag hcomm ha U]
    set f := if a ∈ U then tag a else 1 - tag a
    set B := tagBlockProj tag hcomm S U
    have hff : f * f = f := by
      dsimp only [f]
      split_ifs
      · exact hidem a
      · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hidem a,
          sub_self, sub_zero]
    have hfc : Commute f B := by
      refine tagBlockProj_commute tag hcomm S U fun i _ => ?_
      dsimp only [f]
      split_ifs
      · exact hcomm a i
      · exact (Commute.one_left _).sub_left (hcomm a i)
    calc (f * B) * (f * B) = f * (B * f) * B := by simp only [Matrix.mul_assoc]
      _ = (f * f) * (B * B) := by rw [hfc.symm.eq]; simp only [Matrix.mul_assoc]
      _ = f * B := by rw [hff, ih]

theorem tagBlockProj_mul_tag_of_mem (tag : Fin L → CMatrix Ω)
    (hidem : ∀ i, tag i * tag i = tag i) (hcomm : ∀ i j, Commute (tag i) (tag j))
    {S U : Finset (Fin L)} {i : Fin L} (hiS : i ∈ S) (hiU : i ∈ U) :
    tagBlockProj tag hcomm S U * tag i = tagBlockProj tag hcomm S U := by
  induction S using Finset.induction_on with
  | empty => cases hiS
  | insert a S ha ih =>
    rw [tagBlockProj_insert tag hcomm ha U]
    rcases Finset.mem_insert.mp hiS with rfl | hi'
    · rw [if_pos hiU]
      have htc : Commute (tag i) (tagBlockProj tag hcomm S U) :=
        tagBlockProj_commute tag hcomm S U fun j _ => hcomm i j
      rw [Matrix.mul_assoc, htc.symm.eq, ← Matrix.mul_assoc, hidem i]
    · rw [Matrix.mul_assoc, ih hi']

theorem tagBlockProj_mul_tag_of_notMem (tag : Fin L → CMatrix Ω)
    (hidem : ∀ i, tag i * tag i = tag i) (hcomm : ∀ i j, Commute (tag i) (tag j))
    {S U : Finset (Fin L)} {i : Fin L} (hiS : i ∈ S) (hiU : i ∉ U) :
    tagBlockProj tag hcomm S U * tag i = 0 := by
  induction S using Finset.induction_on with
  | empty => cases hiS
  | insert a S ha ih =>
    rw [tagBlockProj_insert tag hcomm ha U]
    rcases Finset.mem_insert.mp hiS with rfl | hi'
    · rw [if_neg hiU]
      have htc : Commute (tag i) (tagBlockProj tag hcomm S U) :=
        tagBlockProj_commute tag hcomm S U fun j _ => hcomm i j
      rw [Matrix.mul_assoc, htc.symm.eq, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
        hidem i, sub_self, Matrix.zero_mul]
    · rw [Matrix.mul_assoc, ih hi', Matrix.mul_zero]

theorem tagBlockProj_mul_of_ne (tag : Fin L → CMatrix Ω)
    (hidem : ∀ i, tag i * tag i = tag i) (hcomm : ∀ i j, Commute (tag i) (tag j))
    {S U₁ U₂ : Finset (Fin L)} (h₁ : U₁ ⊆ S) (h₂ : U₂ ⊆ S) (hne : U₁ ≠ U₂) :
    tagBlockProj tag hcomm S U₁ * tagBlockProj tag hcomm S U₂ = 0 := by
  have hex : ∃ i ∈ S, (i ∈ U₁ ∧ i ∉ U₂) ∨ (i ∈ U₂ ∧ i ∉ U₁) := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    constructor
    · intro hi1; exact (hall i (h₁ hi1)).1 hi1
    · intro hi2; exact (hall i (h₂ hi2)).2 hi2
  obtain ⟨i, hiS, ⟨hi1, hi2⟩ | ⟨hi2, hi1⟩⟩ := hex
  · have hc : Commute (tag i) (tagBlockProj tag hcomm S U₂) :=
      tagBlockProj_commute tag hcomm S U₂ fun j _ => hcomm i j
    rw [← tagBlockProj_mul_tag_of_mem tag hidem hcomm hiS hi1, Matrix.mul_assoc, hc.eq,
      tagBlockProj_mul_tag_of_notMem tag hidem hcomm hiS hi2, Matrix.mul_zero]
  · have hc : Commute (tag i) (tagBlockProj tag hcomm S U₂) :=
      tagBlockProj_commute tag hcomm S U₂ fun j _ => hcomm i j
    rw [← tagBlockProj_mul_tag_of_mem tag hidem hcomm hiS hi2, hc.symm.eq, ← Matrix.mul_assoc,
      tagBlockProj_mul_tag_of_notMem tag hidem hcomm hiS hi1, Matrix.zero_mul]

theorem sum_tagBlockProj (tag : Fin L → CMatrix Ω) (hcomm : ∀ i j, Commute (tag i) (tag j))
    (S : Finset (Fin L)) :
    ∑ U ∈ S.powerset, tagBlockProj tag hcomm S U = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [tagBlockProj_empty]
  | insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ U ∈ S.powerset, tagBlockProj tag hcomm (insert a S) U =
          (1 - tag a) * ∑ U ∈ S.powerset, tagBlockProj tag hcomm S U := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        rw [tagBlockProj_insert tag hcomm ha U, if_neg haU]
      have h2 : ∑ U ∈ S.powerset.image (insert a), tagBlockProj tag hcomm (insert a S) U =
          tag a * ∑ U ∈ S.powerset, tagBlockProj tag hcomm S U := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU => ?_
          rw [tagBlockProj_insert tag hcomm ha (insert a U), if_pos (Finset.mem_insert_self a U)]
          congr 1
          exact tagBlockProj_congr tag hcomm S fun i hi => by
            simp [show i ≠ a from fun h => ha (h ▸ hi)]
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          ext i
          by_cases hia : i = a
          · subst hia; simp [ha1, ha2]
          · have := Finset.ext_iff.mp heq i
            simpa [hia] using this
      rw [h1, h2, ih, Matrix.mul_one, Matrix.mul_one, sub_add_cancel]
    · refine Finset.disjoint_left.mpr fun U hU₁ hU₂ => ?_
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU₂
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a V))

end TagProjs

/-! ### Outward-list weights `L_t`, `K_t`, `B_t` (Def B.4, `[L13]`, `[X3]`) -/

section OutwardWeights

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
  (ℛ : TC.Regs Ω L k) (tagP : Fin L → CMatrix Ω) (outSlots : Finset (Fin L))

/-- **Def B.4 (`L_t`)**: `L_t = Π^P_t Φ_{R I_t}` on outward slot `t`. -/
def weightL (t : Fin L) : CMatrix Ω :=
  tagP t * ℛ.bellAt .ref (.slotIn t)

/-- **Def B.4 (`K_t`)**: `K_t = (1 + θ ∑_{j ∈ outSlots, j < t} L_j)⁻¹`. -/
def weightK (θ : ℝ) (t : Fin L) : CMatrix Ω :=
  (1 + (θ : ℂ) • ∑ j ∈ outSlots.filter (· < t), weightL ℛ tagP j)⁻¹

/-- **Def B.4 (`B_t`)**: `B_t = D_Rᴴ K_t L_t K_t D_R`. -/
def weightB (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) : CMatrix Ω :=
  (ℛ.op1 .ref D₀)ᴴ * weightK ℛ tagP outSlots θ t * weightL ℛ tagP t *
    weightK ℛ tagP outSlots θ t * ℛ.op1 .ref D₀

theorem weightK_eq_resolventWeight (θ : ℝ) (t : Fin L) :
    weightK ℛ tagP outSlots θ t =
      LC.resolventWeight θ (fun j => if j ∈ outSlots then weightL ℛ tagP j else 0) t := by
  simp only [weightK, LC.resolventWeight, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 4
  ext j
  simp [and_comm]

theorem weightL_isHermitian (hP : ∀ t, (tagP t).IsHermitian)
    (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A)) (t : Fin L) :
    (weightL ℛ tagP t).IsHermitian := by
  have hc := commute_bellAt_of_commute_op1 ℛ (hcomm t) (a := .ref) (b := .slotIn t) (by intro h; cases h)
  rw [weightL, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    (ℛ.bellAt_isHermitian (by intro h; cases h)).eq, (hP t).eq, hc.eq]

theorem weightL_mul_self (hidem : ∀ t, tagP t * tagP t = tagP t)
    (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A)) (t : Fin L) :
    weightL ℛ tagP t * weightL ℛ tagP t = weightL ℛ tagP t := by
  have hc := commute_bellAt_of_commute_op1 ℛ (hcomm t) (a := .ref) (b := .slotIn t) (by intro h; cases h)
  calc weightL ℛ tagP t * weightL ℛ tagP t
      = (tagP t * tagP t) * (ℛ.bellAt .ref (.slotIn t) * ℛ.bellAt .ref (.slotIn t)) := by
        simp only [weightL, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (ℛ.bellAt _ _), hc.symm.eq,
          Matrix.mul_assoc]
    _ = weightL ℛ tagP t := by
        rw [hidem t, ℛ.bellAt_mul_self (by intro h; cases h), weightL]

theorem weightL_posSemidef (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    (t : Fin L) : (weightL ℛ tagP t).PosSemidef :=
  TC.posSemidef_of_isProj (weightL_isHermitian ℛ tagP hP hcomm t)
    (weightL_mul_self ℛ tagP hidem hcomm t)

theorem weightL_le_one (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    (t : Fin L) : weightL ℛ tagP t ≤ 1 :=
  TC.isProj_le_one (weightL_isHermitian ℛ tagP hP hcomm t) (weightL_mul_self ℛ tagP hidem hcomm t)

theorem weightK_posDef (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin L) : (weightK ℛ tagP outSlots θ t).PosDef := by
  rw [weightK_eq_resolventWeight]
  refine LC.resolventWeight_posDef (fun j => ?_) hθ t
  split_ifs
  · exact weightL_posSemidef ℛ tagP hP hidem hcomm j
  · exact Matrix.PosSemidef.zero

theorem weightK_isHermitian (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin L) : (weightK ℛ tagP outSlots θ t).IsHermitian :=
  (weightK_posDef ℛ tagP outSlots hP hidem hcomm hθ t).isHermitian

theorem weightK_le_one (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin L) : weightK ℛ tagP outSlots θ t ≤ 1 := by
  rw [weightK_eq_resolventWeight]
  refine LC.resolventWeight_le_one (fun j => ?_) hθ t
  split_ifs
  · exact weightL_posSemidef ℛ tagP hP hidem hcomm j
  · exact Matrix.PosSemidef.zero

theorem norm_weightK_le (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin L) : ‖weightK ℛ tagP outSlots θ t‖ ≤ 1 :=
  (TC.norm_le_norm_of_nonneg_of_le (weightK_posDef ℛ tagP outSlots hP hidem hcomm hθ t).posSemidef.nonneg
    (weightK_le_one ℛ tagP outSlots hP hidem hcomm hθ t)).trans TC.norm_one_le

theorem weightB_posSemidef (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) :
    (weightB ℛ tagP outSlots θ D₀ t).PosSemidef := by
  have h := (weightL_posSemidef ℛ tagP hP hidem hcomm t).conjTranspose_mul_mul_same
    (weightK ℛ tagP outSlots θ t * ℛ.op1 .ref D₀)
  rw [Matrix.conjTranspose_mul, (weightK_isHermitian ℛ tagP outSlots hP hidem hcomm hθ t).eq] at h
  simpa only [weightB, Matrix.mul_assoc] using h

theorem weightB_isHermitian (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) :
    (weightB ℛ tagP outSlots θ D₀ t).IsHermitian :=
  (weightB_posSemidef ℛ tagP outSlots hP hidem hcomm hθ D₀ t).isHermitian

private theorem lens_op_posSemidef {V : Type*} [Fintype V] [DecidableEq V] {ℓ : TC.Lens Ω V}
    (hℓ : ℓ.Lawful) {M : Matrix V V ℂ} (hM : M.PosSemidef) : (ℓ.op M).PosSemidef := by
  have hex : ∃ R : Matrix V V ℂ, Rᴴ * R = M :=
    ⟨cfc Real.sqrt M, by rw [TC.cfc_conjTranspose, TC.cfc_sqrt_mul_self hM]⟩
  obtain ⟨R, rfl⟩ := hex
  rw [TC.Lens.op_mul hℓ, ← TC.Lens.op_conjTranspose hℓ]
  exact Matrix.posSemidef_conjTranspose_mul_self (ℓ.op R)

private theorem op1_conjTranspose_mul_self_le_one (a : TC.Addr L)
    {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    (ℛ.op1 a D₀)ᴴ * ℛ.op1 a D₀ ≤ 1 := by
  have hsq : ‖D₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg D₀]
  have hD1 : D₀ᴴ * D₀ ≤ 1 := (TC.conjTranspose_mul_self_le D₀).trans <| by
    rw [Matrix.le_iff]
    have h1 : (1 : CMatrix (TC.Dat k)) - ((‖D₀‖ ^ 2 : ℝ) : ℂ) • 1 =
        ((1 - ‖D₀‖ ^ 2 : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h1]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hsq))
  have hop : (ℛ.op1 a D₀)ᴴ * ℛ.op1 a D₀ ≤ ℛ.op1 a 1 := by
    rw [Matrix.le_iff, ℛ.op1_conjTranspose, ← ℛ.op1_mul, ← ℛ.op1_sub]
    exact lens_op_posSemidef (ℛ.lawful a) (Matrix.le_iff.mp hD1)
  have h1le : ℛ.op1 a 1 ≤ 1 :=
    TC.isProj_le_one (ℛ.op1_isHermitian a Matrix.isHermitian_one)
      (by rw [← ℛ.op1_mul, Matrix.mul_one])
  exact hop.trans h1le

private theorem sq_le_self_of_nonneg_of_le_one {M : CMatrix Ω} (h0 : M.PosSemidef) (h1 : M ≤ 1) :
    M * M ≤ M := by
  have hH := h0.isHermitian
  have hspec1 : ∀ x ∈ spectrum ℝ M, x ≤ 1 := by
    refine (TC.le_smul_one_iff hH 1).1 ?_
    rw [Complex.ofReal_one, one_smul]
    exact h1
  have e1 : M * M = cfc (fun x : ℝ => x * x) M := by
    have h := TC.cfc_mul_cfc (fun x : ℝ => x) (fun x : ℝ => x) M
    rwa [TC.cfc_id_eq hH] at h
  calc M * M = cfc (fun x : ℝ => x * x) M := e1
    _ ≤ cfc (fun x : ℝ => x) M := TC.cfc_le_cfc_of_le fun x hx => by
        have hx0 := TC.spectrum_nonneg_of_posSemidef h0 x hx
        have hx1 := hspec1 x hx
        nlinarith
    _ = M := TC.cfc_id_eq hH

private theorem proj_mul_le_of_commute {P X : CMatrix Ω} (hPH : P.IsHermitian)
    (hPI : P * P = P) (hX : X.PosSemidef) (hcomm : Commute P X) :
    P * X ≤ X := by
  have hQ0 : (1 - P).PosSemidef := Matrix.le_iff.mp (TC.isProj_le_one hPH hPI)
  have hQc : Commute (1 - P) X := (Commute.one_left X).sub_left hcomm
  rw [← sub_nonneg, show X - P * X = (1 - P) * X by rw [Matrix.sub_mul, Matrix.one_mul]]
  exact Commute.mul_nonneg hQ0.nonneg hX.nonneg hQc

omit [DecidableEq Ω] in
private theorem proj_conj_le_of_commute {P X Y : CMatrix Ω} (hPH : P.IsHermitian)
    (hPI : P * P = P) (hXY : X ≤ Y) (hcX : Commute P X) (hcY : Commute P Y) :
    P * X ≤ P * Y := by
  have eX : P * X = Pᴴ * X * P := by
    rw [hPH.eq, Matrix.mul_assoc, hcX.symm.eq, ← Matrix.mul_assoc, hPI]
  have eY : P * Y = Pᴴ * Y * P := by
    rw [hPH.eq, Matrix.mul_assoc, hcY.symm.eq, ← Matrix.mul_assoc, hPI]
  rw [eX, eY]
  exact TC.conjTranspose_mul_mul_le hXY P

theorem weightB_le_one (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (t : Fin L) :
    weightB ℛ tagP outSlots θ D₀ t ≤ 1 := by
  have hmid : weightK ℛ tagP outSlots θ t * weightL ℛ tagP t * weightK ℛ tagP outSlots θ t ≤
      ((1 : ℝ) : ℂ) • (1 : CMatrix Ω) := by
    rw [Complex.ofReal_one, one_smul]
    exact LC.mul_mul_le_one_of_le_one
      (weightK_posDef ℛ tagP outSlots hP hidem hcomm hθ t).posSemidef
      (weightK_le_one ℛ tagP outSlots hP hidem hcomm hθ t)
      (weightL_le_one ℛ tagP hP hidem hcomm t)
  have h := conjTranspose_mul_mul_le_smul_one (X := weightK ℛ tagP outSlots θ t * weightL ℛ tagP t * weightK ℛ tagP outSlots θ t)
    (D := ℛ.op1 .ref D₀) (c := 1) zero_le_one hmid
    (op1_conjTranspose_mul_self_le_one ℛ .ref hD)
  rw [Complex.ofReal_one, one_smul] at h
  simpa only [weightB, Matrix.mul_assoc] using h

theorem norm_weightB_le (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (t : Fin L) :
    ‖weightB ℛ tagP outSlots θ D₀ t‖ ≤ 1 :=
  (TC.norm_le_norm_of_nonneg_of_le
    (weightB_posSemidef ℛ tagP outSlots hP hidem hcomm hθ D₀ t).nonneg
    (weightB_le_one ℛ tagP outSlots hP hidem hcomm hθ hD t)).trans TC.norm_one_le

theorem weightB_sq_le_weightB (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 ≤ θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (t : Fin L) :
    weightB ℛ tagP outSlots θ D₀ t * weightB ℛ tagP outSlots θ D₀ t ≤
      weightB ℛ tagP outSlots θ D₀ t :=
  sq_le_self_of_nonneg_of_le_one
    (weightB_posSemidef ℛ tagP outSlots hP hidem hcomm hθ D₀ t)
    (weightB_le_one ℛ tagP outSlots hP hidem hcomm hθ hD t)

theorem sum_weightK_weightL_weightK_le (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 < θ) :
    ∑ t ∈ outSlots, weightK ℛ tagP outSlots θ t * weightL ℛ tagP t *
        weightK ℛ tagP outSlots θ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  let P' : Fin L → CMatrix Ω := fun j => if j ∈ outSlots then weightL ℛ tagP j else 0
  have hP'H : ∀ j, (P' j).IsHermitian := fun j => by
    dsimp only [P']; split_ifs
    · exact weightL_isHermitian ℛ tagP hP hcomm j
    · exact Matrix.isHermitian_zero
  have hP'I : ∀ j, P' j * P' j = P' j := fun j => by
    dsimp only [P']; split_ifs
    · exact weightL_mul_self ℛ tagP hidem hcomm j
    · exact Matrix.zero_mul 0
  have heq : ∑ t ∈ outSlots, weightK ℛ tagP outSlots θ t * weightL ℛ tagP t *
        weightK ℛ tagP outSlots θ t =
      ∑ t ∈ outSlots, LC.resolventWeight θ P' t * P' t * LC.resolventWeight θ P' t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [weightK_eq_resolventWeight]
    simp only [P', if_pos ht]
  rw [heq]
  exact LC.resolvent_sum_le P' hP'H hP'I hθ outSlots

theorem sum_weightB_le (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ outSlots, weightB ℛ tagP outSlots θ D₀ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  have hfac : ∑ t ∈ outSlots, weightB ℛ tagP outSlots θ D₀ t =
      (ℛ.op1 .ref D₀)ᴴ *
        (∑ t ∈ outSlots, weightK ℛ tagP outSlots θ t * weightL ℛ tagP t *
          weightK ℛ tagP outSlots θ t) *
        ℛ.op1 .ref D₀ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by simp only [weightB, Matrix.mul_assoc]
  rw [hfac]
  exact conjTranspose_mul_mul_le_smul_one (div_pos (by linarith) hθ).le
    (sum_weightK_weightL_weightK_le ℛ tagP outSlots hP hidem hcomm hθ)
    (op1_conjTranspose_mul_self_le_one ℛ .ref hD)

theorem sum_weightB_sq_le (hP : ∀ t, (tagP t).IsHermitian)
    (hidem : ∀ t, tagP t * tagP t = tagP t) (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ outSlots, weightB ℛ tagP outSlots θ D₀ t * weightB ℛ tagP outSlots θ D₀ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix Ω) :=
  (Finset.sum_le_sum fun t _ =>
    weightB_sq_le_weightB ℛ tagP outSlots hP hidem hcomm hθ.le hD t).trans
    (sum_weightB_le ℛ tagP outSlots hP hidem hcomm hθ hD)

/-- `[X3]` (`locations.tex` line 297):
`L_t (1 - K_t)² L_t ⪯ (θ |{j ∈ outSlots | j < t}| / N) L_t`. -/
theorem weightL_mul_one_sub_weightK_sq_mul_weightL_le (hT : TagProjData ℛ)
    {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin L) :
    weightL ℛ hT.tagP t * (1 - weightK ℛ hT.tagP outSlots θ t) ^ 2 * weightL ℛ hT.tagP t ≤
      ((θ * ((outSlots.filter (· < t)).card : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) •
        weightL ℛ hT.tagP t := by
  have hLpsd : ∀ i, (weightL ℛ hT.tagP i).PosSemidef := fun i =>
    weightL_posSemidef ℛ hT.tagP hT.tagP_isHermitian hT.tagP_mul_self hT.tagP_commute_op1 i
  have hLH : (weightL ℛ hT.tagP t).IsHermitian :=
    weightL_isHermitian ℛ hT.tagP hT.tagP_isHermitian hT.tagP_commute_op1 t
  have hK0 : (weightK ℛ hT.tagP outSlots θ t).PosSemidef :=
    (weightK_posDef ℛ hT.tagP outSlots hT.tagP_isHermitian hT.tagP_mul_self
      hT.tagP_commute_op1 hθ t).posSemidef
  have hK1 : weightK ℛ hT.tagP outSlots θ t ≤ 1 :=
    weightK_le_one ℛ hT.tagP outSlots hT.tagP_isHermitian hT.tagP_mul_self
      hT.tagP_commute_op1 hθ t
  have h1K0 : (1 - weightK ℛ hT.tagP outSlots θ t).PosSemidef := Matrix.le_iff.mp hK1
  have h1K1 : 1 - weightK ℛ hT.tagP outSlots θ t ≤ 1 := sub_le_self 1 hK0.nonneg
  have hsq : (1 - weightK ℛ hT.tagP outSlots θ t) ^ 2 ≤ 1 - weightK ℛ hT.tagP outSlots θ t := by
    rw [sq]; exact sq_le_self_of_nonneg_of_le_one h1K0 h1K1
  have hlin : 1 - weightK ℛ hT.tagP outSlots θ t ≤
      (θ : ℂ) • ∑ j ∈ outSlots.filter (· < t), weightL ℛ hT.tagP j := by
    let P' : Fin L → CMatrix Ω := fun j => if j ∈ outSlots then weightL ℛ hT.tagP j else 0
    have hP' : ∀ j, (P' j).PosSemidef := fun j => by
      dsimp only [P']; split_ifs; exact hLpsd j; exact Matrix.PosSemidef.zero
    have h := LC.one_sub_resolventWeight_le hP' hθ t
    rw [← weightK_eq_resolventWeight] at h
    refine h.trans_eq ?_
    congr 1
    simp only [P', Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext j; simp [and_comm]
  have hstep1 := TC.conjTranspose_mul_mul_le (hsq.trans hlin) (weightL ℛ hT.tagP t)
  rw [hLH.eq] at hstep1
  refine hstep1.trans ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ j ∈ outSlots.filter (· < t),
      weightL ℛ hT.tagP t * weightL ℛ hT.tagP j * weightL ℛ hT.tagP t ≤
        (4 ^ k : ℂ)⁻¹ • weightL ℛ hT.tagP t := by
    intro j hj
    have hjt : j ≠ t := ne_of_lt (Finset.mem_filter.mp hj).2
    have hcj_bt : Commute (hT.tagP j) (ℛ.bellAt (.slotIn t) .ref) :=
      commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j) (by intro h; cases h)
    have hcj_bj : Commute (hT.tagP j) (ℛ.bellAt .ref (.slotIn j)) :=
      commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j) (by intro h; cases h)
    have hct_bt : Commute (hT.tagP t) (ℛ.bellAt (.slotIn t) .ref) :=
      commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t) (by intro h; cases h)
    have hct_bj : Commute (hT.tagP t) (ℛ.bellAt .ref (.slotIn j)) :=
      commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t) (by intro h; cases h)
    have heq : weightL ℛ hT.tagP t * weightL ℛ hT.tagP j * weightL ℛ hT.tagP t =
        (4 ^ k : ℂ)⁻¹ • (hT.tagP j * weightL ℛ hT.tagP t) := by
      have hmid : weightL ℛ hT.tagP t * weightL ℛ hT.tagP j * weightL ℛ hT.tagP t =
          (hT.tagP t * hT.tagP j) *
            (ℛ.bellAt (.slotIn t) .ref * ℛ.bellAt .ref (.slotIn j) *
              ℛ.bellAt (.slotIn t) .ref) := by
        have hbt : ℛ.bellAt .ref (.slotIn t) = ℛ.bellAt (.slotIn t) .ref :=
          ℛ.bellAt_comm (by intro h; cases h)
        simp only [weightL, hbt]
        calc hT.tagP t * ℛ.bellAt (.slotIn t) .ref *
              (hT.tagP j * ℛ.bellAt .ref (.slotIn j)) *
              (hT.tagP t * ℛ.bellAt (.slotIn t) .ref)
            = hT.tagP t * (ℛ.bellAt (.slotIn t) .ref * hT.tagP j) *
                (ℛ.bellAt .ref (.slotIn j) * hT.tagP t) * ℛ.bellAt (.slotIn t) .ref := by
              simp only [Matrix.mul_assoc]
          _ = hT.tagP t * hT.tagP j *
                (ℛ.bellAt (.slotIn t) .ref * hT.tagP t) *
                (ℛ.bellAt .ref (.slotIn j) * ℛ.bellAt (.slotIn t) .ref) := by
              rw [hcj_bt.symm.eq, hct_bj.symm.eq]; simp only [Matrix.mul_assoc]
          _ = (hT.tagP t * (hT.tagP j * hT.tagP t)) *
                (ℛ.bellAt (.slotIn t) .ref * ℛ.bellAt .ref (.slotIn j) *
                  ℛ.bellAt (.slotIn t) .ref) := by
              rw [hct_bt.symm.eq]; simp only [Matrix.mul_assoc]
          _ = (hT.tagP t * hT.tagP j) *
                (ℛ.bellAt (.slotIn t) .ref * ℛ.bellAt .ref (.slotIn j) *
                  ℛ.bellAt (.slotIn t) .ref) := by
              rw [(hT.tagP_commute_tagP j t).eq, ← Matrix.mul_assoc (hT.tagP t),
                hT.tagP_mul_self t]
      have hcomm_bt_j : Commute (ℛ.bellAt (.slotIn t) .ref) (ℛ.op1 (.slotIn j) 1) :=
        (ℛ.op1_op2_commute (a := .slotIn t) (b := .ref) (c := .slotIn j)
          (by intro h; cases h) (fun h => hjt (by cases h; rfl)) (by intro h; cases h)
          1 (LC.bellProj (TC.Dat k))).symm
      rw [hmid, ℛ.bell_contract (a := .slotIn t) (b := .ref) (c := .slotIn j)
          (by intro h; cases h) (by intro h; cases h) (fun h => hjt (TC.Addr.slotIn.inj h).symm),
        Matrix.mul_smul, ← Matrix.mul_assoc,
        show hT.tagP t * hT.tagP j * ℛ.bellAt (.slotIn t) .ref * ℛ.op1 (.slotIn j) 1 =
            hT.tagP j * (hT.tagP t * ℛ.bellAt (.slotIn t) .ref) from by
          rw [Matrix.mul_assoc (hT.tagP t * hT.tagP j), hcomm_bt_j.eq,
            ← Matrix.mul_assoc (hT.tagP t * hT.tagP j),
            (hT.tagP_commute_tagP t j).eq, Matrix.mul_assoc (hT.tagP j),
            (hT.tagP_commute_op1 t (.slotIn j) 1).eq, ← Matrix.mul_assoc (hT.tagP j),
            hT.tagP_mul_slotIn_one j, Matrix.mul_assoc],
        ← ℛ.bellAt_comm (a := .slotIn t) (b := .ref) (by intro h; cases h)]
      rw [weightL]
    rw [heq, Matrix.le_iff, ← smul_sub]
    have h4 : (0 : ℂ) ≤ (4 ^ k : ℂ)⁻¹ := by
      rw [show (4 ^ k : ℂ)⁻¹ = (((4 : ℝ) ^ k)⁻¹ : ℝ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    have hsub : hT.tagP j * weightL ℛ hT.tagP t ≤ weightL ℛ hT.tagP t :=
      proj_mul_le_of_commute (hT.tagP_isHermitian j) (hT.tagP_mul_self j) (hLpsd t)
        ((hT.tagP_commute_tagP j t).mul_right
          (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j) (by intro h; cases h)))
    exact (Matrix.le_iff.mp hsub).smul h4
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at hsum
  have hsc := (Matrix.le_iff.mp hsum).smul (Complex.zero_le_real.mpr hθ)
  rw [smul_sub, smul_smul] at hsc
  rw [Matrix.le_iff]
  convert hsc using 2
  push_cast
  ring

theorem weightL_commute_op1 (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    (t : Fin L) {a : TC.Addr L} (hr : a ≠ .ref) (hi : a ≠ .slotIn t) (A : CMatrix (TC.Dat k)) :
    Commute (weightL ℛ tagP t) (ℛ.op1 a A) :=
  (hcomm t a A).mul_left (ℛ.op1_op2_commute (by intro h; cases h) hr hi A (LC.bellProj (TC.Dat k))).symm

theorem weightK_commute_op1 (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    (θ : ℝ) (t : Fin L) {a : TC.Addr L} (hr : a ≠ .ref)
    (hi : ∀ j ∈ outSlots.filter (· < t), a ≠ .slotIn j) (A : CMatrix (TC.Dat k)) :
    Commute (weightK ℛ tagP outSlots θ t) (ℛ.op1 a A) :=
  (commute_nonsing_inv ((Commute.one_right _).add_right
    ((Commute.sum_right _ _ _ fun j hj =>
      (weightL_commute_op1 ℛ tagP hcomm j hr (hi j hj) A).symm).smul_right (θ : ℂ)))).symm

theorem weightB_commute_op1 (hcomm : ∀ t a A, Commute (tagP t) (ℛ.op1 a A))
    (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) {a : TC.Addr L} (hr : a ≠ .ref)
    (hi : ∀ j ∈ outSlots.filter (· ≤ t), a ≠ .slotIn j) (hit : a ≠ .slotIn t)
    (A : CMatrix (TC.Dat k)) :
    Commute (weightB ℛ tagP outSlots θ D₀ t) (ℛ.op1 a A) := by
  have hD : Commute (ℛ.op1 .ref D₀)ᴴ (ℛ.op1 a A) := by
    rw [ℛ.op1_conjTranspose]; exact ℛ.op1_commute hr.symm D₀ᴴ A
  have hK : Commute (weightK ℛ tagP outSlots θ t) (ℛ.op1 a A) :=
    weightK_commute_op1 ℛ tagP outSlots hcomm θ t hr
      (fun j hj => hi j (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        (Finset.mem_filter.mp hj).2.le⟩)) A
  have hL : Commute (weightL ℛ tagP t) (ℛ.op1 a A) :=
    weightL_commute_op1 ℛ tagP hcomm t hr hit A
  exact (((hD.mul_left hK).mul_left hL).mul_left hK).mul_left (ℛ.op1_commute hr.symm D₀ A)

theorem tagP_mul_weightB (hT : TagProjData ℛ) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) :
    hT.tagP t * weightB ℛ hT.tagP outSlots θ D₀ t = weightB ℛ hT.tagP outSlots θ D₀ t := by
  have hcD : Commute (hT.tagP t) (ℛ.op1 .ref D₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hT.tagP_commute_op1 t .ref D₀ᴴ
  have hcK : Commute (hT.tagP t) (weightK ℛ hT.tagP outSlots θ t) :=
    commute_nonsing_inv ((Commute.one_right _).add_right
      ((Commute.sum_right _ _ _ fun j _ =>
        (hT.tagP_commute_tagP t j).mul_right
          (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t) (by intro h; cases h))).smul_right _))
  calc hT.tagP t * weightB ℛ hT.tagP outSlots θ D₀ t
      = (ℛ.op1 .ref D₀)ᴴ * weightK ℛ hT.tagP outSlots θ t * (hT.tagP t * weightL ℛ hT.tagP t) *
          weightK ℛ hT.tagP outSlots θ t * ℛ.op1 .ref D₀ := by
        simp only [weightB, ← Matrix.mul_assoc]
        rw [hcD.eq, Matrix.mul_assoc _ (hT.tagP t), hcK.eq]
        simp only [Matrix.mul_assoc]
    _ = weightB ℛ hT.tagP outSlots θ D₀ t := by
        rw [weightL, ← Matrix.mul_assoc (hT.tagP t), hT.tagP_mul_self t]; rfl

theorem weightB_commute_tag (hT : TagProjData ℛ) {X : CMatrix Ω}
    (hP : ∀ j, Commute X (hT.tagP j)) (hO : ∀ a A, Commute X (ℛ.op1 a A))
    (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) :
    Commute X (weightB ℛ hT.tagP outSlots θ D₀ t) := by
  have hcL : ∀ j, Commute X (weightL ℛ hT.tagP j) := fun j =>
    (hP j).mul_right (commute_bellAt_of_commute_op1 ℛ hO (by intro h; cases h))
  have hcK : Commute X (weightK ℛ hT.tagP outSlots θ t) :=
    commute_nonsing_inv ((Commute.one_right _).add_right
      ((Commute.sum_right _ _ _ fun j _ => hcL j).smul_right _))
  have hcD : Commute X (ℛ.op1 .ref D₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hO .ref D₀ᴴ
  exact (((hcD.mul_right hcK).mul_right (hcL t)).mul_right hcK).mul_right (hO .ref D₀)

end OutwardWeights

/-! ### Return-list transferred weights `R_s`, `P_{st}`, `E_{st}` (Def B.4, `[L14]`) -/

section ReturnWeights

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
  (ℛ : TC.Regs Ω L k) (tagC : Fin L → CMatrix Ω) (retSlots : Finset (Fin L))

/-- Earlier `C`-tagged Bell sum `∑_{i ∈ retSlots, i < s} Π^C_i Φ_{cAddr, I_i}`. -/
def retSumAt (cAddr : TC.Addr L) (s : Fin L) : CMatrix Ω :=
  ∑ i ∈ retSlots.filter (· < s), tagC i * ℛ.bellAt cAddr (.slotIn i)

/-- Pre-transpose resolvent `(1 + λ ∑_{i ∈ retSlots, i < s} Π^C_i Φ_{cAddr, I_i})⁻¹`. -/
def bellResolventAt (cAddr : TC.Addr L) (s : Fin L) (lam : ℝ) : CMatrix Ω :=
  (1 + (lam : ℂ) • retSumAt ℛ tagC retSlots cAddr s)⁻¹

/-- **Def B.4 (`R_s`)** at center address `cAddr` (`.slotIn s` on `PsiCfg`/`RefEnv`, `.out` on
`MidCfg`): `R_s = [(1 + λ ∑_{i ∈ retSlots, i < s} Π^C_i Φ_{cAddr, I_i})⁻¹]^{T_{cAddr}}`. -/
def weightRAt (cAddr : TC.Addr L) (s : Fin L) (lam : ℝ) : CMatrix Ω :=
  ℛ.ptAt cAddr (bellResolventAt ℛ tagC retSlots cAddr s lam)

/-- **Def B.4 (`P_{st}`)**: `Π^C_s pTag Φ_{cAddr, outAddr}` (`pTag = Π^P_t` for `E_{st}`, `1` for
`D_s` in `LAppNormLow`). -/
def weightPAt (cAddr outAddr : TC.Addr L) (pTag : CMatrix Ω) (s : Fin L) : CMatrix Ω :=
  tagC s * pTag * ℛ.bellAt cAddr outAddr

/-- **Def B.4 (`E_{st}`)**: `E_{outAddr}ᴴ R_s P_{st} R_s E_{outAddr}`. -/
def weightEAt (cAddr outAddr : TC.Addr L) (pTag : CMatrix Ω) (s : Fin L) (lam : ℝ)
    (E₀ : CMatrix (TC.Dat k)) : CMatrix Ω :=
  (ℛ.op1 outAddr E₀)ᴴ * weightRAt ℛ tagC retSlots cAddr s lam *
    weightPAt ℛ tagC cAddr outAddr pTag s *
    weightRAt ℛ tagC retSlots cAddr s lam * ℛ.op1 outAddr E₀

theorem retSumAt_posSemidef (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) :
    (retSumAt ℛ hT.tagC retSlots cAddr s).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i hi => ?_
  have hci : cAddr ≠ .slotIn i := hdisj i hi
  have hc := commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 i) hci
  refine TC.posSemidef_of_isProj ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (ℛ.bellAt_isHermitian hci).eq,
      (hT.tagC_isHermitian i).eq, hc.eq]
  · calc hT.tagC i * ℛ.bellAt cAddr (.slotIn i) * (hT.tagC i * ℛ.bellAt cAddr (.slotIn i))
        = (hT.tagC i * hT.tagC i) *
            (ℛ.bellAt cAddr (.slotIn i) * ℛ.bellAt cAddr (.slotIn i)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ℛ.bellAt _ _), hc.symm.eq, Matrix.mul_assoc]
      _ = hT.tagC i * ℛ.bellAt cAddr (.slotIn i) := by
          rw [hT.tagC_mul_self i, ℛ.bellAt_mul_self hci]

theorem bellResolventAt_posDef (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (bellResolventAt ℛ hT.tagC retSlots cAddr s lam).PosDef :=
  (LC.posDef_one_add_smul (retSumAt_posSemidef ℛ retSlots hT cAddr s hdisj) hlam).inv

theorem tagBlockProj_mul_retSumAt (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    {U : Finset (Fin L)} (hU : U ⊆ retSlots.filter (· < s)) :
    tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
        retSumAt ℛ hT.tagC retSlots cAddr s =
      tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
        Ssum ℛ cAddr (U.image .slotIn) := by
  set S := retSlots.filter (· < s)
  set P_U := tagBlockProj hT.tagC hT.tagC_commute_tagC S U
  rw [retSumAt, Matrix.mul_sum, Ssum, Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
    Matrix.mul_sum]
  calc ∑ i ∈ S, P_U * (hT.tagC i * ℛ.bellAt cAddr (.slotIn i))
      = ∑ i ∈ S, if i ∈ U then P_U * ℛ.bellAt cAddr (.slotIn i) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Matrix.mul_assoc]
        by_cases hiU : i ∈ U
        · rw [if_pos hiU, tagBlockProj_mul_tag_of_mem hT.tagC hT.tagC_mul_self
            hT.tagC_commute_tagC hi hiU]
        · rw [if_neg hiU, tagBlockProj_mul_tag_of_notMem hT.tagC hT.tagC_mul_self
            hT.tagC_commute_tagC hi hiU, Matrix.zero_mul]
    _ = ∑ i ∈ U, P_U * ℛ.bellAt cAddr (.slotIn i) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]

private theorem tagBlockProj_commute_bellAt (hT : TagProjData ℛ) (S U : Finset (Fin L))
    {a b : TC.Addr L} (hab : a ≠ b) :
    Commute (tagBlockProj hT.tagC hT.tagC_commute_tagC S U) (ℛ.bellAt a b) :=
  (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U fun i _ =>
    (commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 i) hab).symm).symm

theorem tagBlockProj_mul_bellResolventAt (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam)
    {U : Finset (Fin L)} (hU : U ⊆ retSlots.filter (· < s)) :
    tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
        bellResolventAt ℛ hT.tagC retSlots cAddr s lam =
      tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
        bellResolvent ℛ cAddr (U.image .slotIn) lam := by
  set S := retSlots.filter (· < s)
  set P_U := tagBlockProj hT.tagC hT.tagC_commute_tagC S U
  set A := 1 + (lam : ℂ) • retSumAt ℛ hT.tagC retSlots cAddr s
  set B := 1 + (lam : ℂ) • Ssum ℛ cAddr (U.image .slotIn)
  have hcU : cAddr ∉ U.image .slotIn := by
    intro hmem
    obtain ⟨i, hiU, hi⟩ := Finset.mem_image.mp hmem
    exact hdisj i (hU hiU) hi.symm
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (LC.posDef_one_add_smul (retSumAt_posSemidef ℛ retSlots hT cAddr s hdisj) hlam).isUnit
  have hBdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp
      (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hcU) hlam).isUnit
  have hPA : Commute P_U A :=
    (Commute.one_right P_U).add_right
      ((Commute.sum_right _ _ _ fun i hi =>
        (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U
          (fun j _ => hT.tagC_commute_tagC i j)).symm.mul_right
          (tagBlockProj_commute_bellAt ℛ hT S U (hdisj i hi))).smul_right _)
  have hAB : P_U * A = P_U * B := by
    simp only [A, B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    exact congrArg (fun X => P_U + (lam : ℂ) • X) (tagBlockProj_mul_retSumAt ℛ retSlots hT cAddr s hU)
  have hPAB : P_U * A⁻¹ * B = P_U * B * A⁻¹ :=
    calc P_U * A⁻¹ * B
        = A⁻¹ * (P_U * B) := by rw [← Matrix.mul_assoc, (commute_nonsing_inv hPA).eq, Matrix.mul_assoc]
      _ = A⁻¹ * (P_U * A) := by rw [← hAB]
      _ = P_U * (A⁻¹ * A) := by rw [← Matrix.mul_assoc, (commute_nonsing_inv hPA).symm.eq, Matrix.mul_assoc]
      _ = P_U := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
      _ = (P_U * B) * A⁻¹ := by
          rw [← hAB, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
  calc P_U * A⁻¹
      = P_U * A⁻¹ * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
    _ = (P_U * A⁻¹ * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (P_U * B) * A⁻¹ * B⁻¹ := by rw [hPAB]
    _ = (P_U * A) * A⁻¹ * B⁻¹ := by rw [← hAB]
    _ = P_U * B⁻¹ := by rw [Matrix.mul_assoc P_U A A⁻¹, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]

/-- Block decomposition of `R_s` over the subset `U` of earlier `C`-tagged slots (used by
`LAppFirstTerm` `[L18]` to apply the symmetric extension and Gaussian compression on each `U`). -/
theorem tagBlockProj_mul_weightRAt (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam)
    {U : Finset (Fin L)} (hU : U ⊆ retSlots.filter (· < s)) :
    tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
        weightRAt ℛ hT.tagC retSlots cAddr s lam =
      tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
        transferWeight ℛ cAddr (U.image .slotIn) lam := by
  have hM : ∀ A, Commute (tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U)
      (ℛ.op1 cAddr A) := fun A =>
    (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC _ _ fun i _ =>
      (hT.tagC_commute_op1 i cAddr A).symm).symm
  rw [weightRAt, transferWeight, ← ℛ.ptAt_mul_left hM, ← ℛ.ptAt_mul_left hM,
    tagBlockProj_mul_bellResolventAt ℛ retSlots hT cAddr s hdisj hlam hU]

theorem weightRAt_eq_sum_blocks (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam) :
    weightRAt ℛ hT.tagC retSlots cAddr s lam =
      ∑ U ∈ (retSlots.filter (· < s)).powerset,
        tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
          transferWeight ℛ cAddr (U.image .slotIn) lam := by
  calc weightRAt ℛ hT.tagC retSlots cAddr s lam
      = (∑ U ∈ (retSlots.filter (· < s)).powerset,
          tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U) *
          weightRAt ℛ hT.tagC retSlots cAddr s lam := by
        rw [sum_tagBlockProj, Matrix.one_mul]
    _ = ∑ U ∈ (retSlots.filter (· < s)).powerset,
          tagBlockProj hT.tagC hT.tagC_commute_tagC (retSlots.filter (· < s)) U *
            weightRAt ℛ hT.tagC retSlots cAddr s lam := Matrix.sum_mul _ _ _
    _ = _ := Finset.sum_congr rfl fun U hU =>
          tagBlockProj_mul_weightRAt ℛ retSlots hT cAddr s hdisj hlam (Finset.mem_powerset.mp hU)

/-- **`0 ⪯ R_s ⪯ (1 + λ) I`** (`eq:transfer`, `[L14]`(7) with tag projectors). -/
theorem weightRAt_bounds (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ weightRAt ℛ hT.tagC retSlots cAddr s lam ∧
      weightRAt ℛ hT.tagC retSlots cAddr s lam ≤ ((1 + lam : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  rw [weightRAt_eq_sum_blocks ℛ retSlots hT cAddr s hdisj hlam]
  set S := retSlots.filter (· < s)
  have hterm : ∀ U ∈ S.powerset,
      0 ≤ tagBlockProj hT.tagC hT.tagC_commute_tagC S U *
            transferWeight ℛ cAddr (U.image .slotIn) lam ∧
      tagBlockProj hT.tagC hT.tagC_commute_tagC S U *
            transferWeight ℛ cAddr (U.image .slotIn) lam ≤
        ((1 + lam : ℝ) : ℂ) • tagBlockProj hT.tagC hT.tagC_commute_tagC S U := by
    intro U hU
    set P_U := tagBlockProj hT.tagC hT.tagC_commute_tagC S U
    set T := transferWeight ℛ cAddr (U.image .slotIn) lam
    have hcU : cAddr ∉ U.image .slotIn := by
      intro hmem
      obtain ⟨i, hiU, hi⟩ := Finset.mem_image.mp hmem
      exact hdisj i (Finset.mem_powerset.mp hU hiU) hi.symm
    have hPH : P_U.IsHermitian :=
      tagBlockProj_isHermitian hT.tagC hT.tagC_isHermitian hT.tagC_commute_tagC S U
    have hPI : P_U * P_U = P_U :=
      tagBlockProj_mul_self hT.tagC hT.tagC_mul_self hT.tagC_commute_tagC S U
    have hPT : Commute P_U T := by
      have hM : ∀ A, Commute P_U (ℛ.op1 cAddr A) := fun A =>
        (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U fun i _ =>
          (hT.tagC_commute_op1 i cAddr A).symm).symm
      have hK : Commute P_U (bellResolvent ℛ cAddr (U.image .slotIn) lam) :=
        commute_nonsing_inv ((Commute.one_right P_U).add_right
          ((Commute.sum_right _ _ _ fun a ha =>
            tagBlockProj_commute_bellAt ℛ hT S U (fun h => hcU (by rw [h]; exact ha))).smul_right _))
      change P_U * ℛ.ptAt cAddr _ = ℛ.ptAt cAddr _ * P_U
      rw [← ℛ.ptAt_mul_left hM, ← ℛ.ptAt_mul_right hM, hK.eq]
    have hb := transfer_bounds ℛ hlam hcU
    have heq : P_U * T = P_Uᴴ * T * P_U := by
      rw [hPH.eq, Matrix.mul_assoc, hPT.symm.eq, ← Matrix.mul_assoc, hPI]
    refine ⟨?_, ?_⟩
    · rw [heq, Matrix.nonneg_iff_posSemidef]
      exact (Matrix.nonneg_iff_posSemidef.mp hb.1).conjTranspose_mul_mul_same P_U
    · have h := TC.conjTranspose_mul_mul_le hb.2 P_U
      rw [← heq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPH.eq, hPI] at h
      exact h
  constructor
  · exact Finset.sum_nonneg fun U hU => (hterm U hU).1
  · calc ∑ U ∈ S.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC S U *
            transferWeight ℛ cAddr (U.image .slotIn) lam
        ≤ ∑ U ∈ S.powerset,
            ((1 + lam : ℝ) : ℂ) • tagBlockProj hT.tagC hT.tagC_commute_tagC S U :=
          Finset.sum_le_sum fun U hU => (hterm U hU).2
      _ = ((1 + lam : ℝ) : ℂ) • (1 : CMatrix Ω) := by
          rw [← Finset.smul_sum, sum_tagBlockProj]

theorem weightRAt_isHermitian (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (weightRAt ℛ hT.tagC retSlots cAddr s lam).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp
    (weightRAt_bounds ℛ retSlots hT cAddr s hdisj hlam).1).isHermitian

theorem norm_weightRAt_le (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖weightRAt ℛ hT.tagC retSlots cAddr s lam‖ ≤ 1 + lam := by
  have hb := weightRAt_bounds ℛ retSlots hT cAddr s hdisj hlam
  exact (TC.norm_le_norm_of_nonneg_of_le hb.1 hb.2).trans
    ((TC.norm_smul_one_le _).trans_eq (Complex.norm_of_nonneg (by linarith)))

omit [Fintype Ω] in
private theorem bellAt_self_eq_op1 (a : TC.Addr L) :
    ℛ.bellAt a a = ℛ.op1 a (Matrix.of fun v w => LC.bellProj (TC.Dat k) (v, v) (w, w)) := by
  ext ω ω'
  have hℓ : (ℛ.lens a).Lawful := ℛ.lawful a
  rw [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Regs.op1_apply]
  have hget : ((ℛ.lens a).pair (ℛ.lens a)).get ω = ((ℛ.lens a).get ω).map (fun v => (v, v)) := by
    simp only [TC.Lens.pair]
    cases (ℛ.lens a).get ω <;> rfl
  have hset : ∀ p : TC.Dat k × TC.Dat k,
      ((ℛ.lens a).pair (ℛ.lens a)).set ω p = (ℛ.lens a).set ω p.1 := by
    intro p
    simp only [TC.Lens.pair]
    cases h : (ℛ.lens a).get ω with
    | none => simp [hℓ.set_of_get_eq_none ω p.1 h]
    | some v => simp [hℓ.set_set]
  have hget : ∀ q, ((ℛ.lens a).pair (ℛ.lens a)).get q = ((ℛ.lens a).get q).map (fun v => (v, v)) := by
    intro q; simp only [TC.Lens.pair]; cases (ℛ.lens a).get q <;> rfl
  have hset : ∀ p : TC.Dat k × TC.Dat k,
      ((ℛ.lens a).pair (ℛ.lens a)).set ω p = (ℛ.lens a).set ω p.1 := by
    intro p
    simp only [TC.Lens.pair]
    cases h : (ℛ.lens a).get ω with
    | none => simp [hℓ.set_of_get_eq_none ω p.1 h]
    | some v => simp [hℓ.set_set]
  simp only [TC.Lens.link, hget]
  cases h1 : (ℛ.lens a).get ω with
  | none => rfl
  | some v =>
    cases h2 : (ℛ.lens a).get ω' with
    | none => rfl
    | some w =>
      simp only [Option.map_some, hset]
      by_cases hs : (ℛ.lens a).set ω w = ω'
      · simp [hs]
      · simp [hs]

theorem weightRAt_commute_op1 (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L) (lam : ℝ)
    {a : TC.Addr L} (hc : a ≠ cAddr) (hi : ∀ i ∈ retSlots.filter (· < s), a ≠ .slotIn i)
    (A : CMatrix (TC.Dat k)) :
    Commute (weightRAt ℛ hT.tagC retSlots cAddr s lam) (ℛ.op1 a A) := by
  have hK : Commute (bellResolventAt ℛ hT.tagC retSlots cAddr s lam) (ℛ.op1 a A) := by
    refine (commute_nonsing_inv ((Commute.one_right _).add_right
      ((Commute.sum_right _ _ _ fun i hi' => ?_).smul_right _))).symm
    refine (hT.tagC_commute_op1 i a A).symm.mul_right ?_
    by_cases hci : cAddr = .slotIn i
    · rw [hci, bellAt_self_eq_op1]
      exact ℛ.op1_commute (hi i hi') A _
    · exact ℛ.op1_op2_commute hci hc (hi i hi') A (LC.bellProj (TC.Dat k))
  have hM : ∀ B, Commute (ℛ.op1 a A) (ℛ.op1 cAddr B) := fun B => ℛ.op1_commute hc A B
  show ℛ.ptAt cAddr _ * ℛ.op1 a A = ℛ.op1 a A * ℛ.ptAt cAddr _
  rw [← ℛ.ptAt_mul_right hM, ← ℛ.ptAt_mul_left hM, hK.eq]

theorem weightRAt_commute_of_commute (hT : TagProjData ℛ) (cAddr : TC.Addr L) (s : Fin L)
    (lam : ℝ) {X : CMatrix Ω} (hC : ∀ i, Commute X (hT.tagC i))
    (hO : ∀ a A, Commute X (ℛ.op1 a A)) :
    Commute X (weightRAt ℛ hT.tagC retSlots cAddr s lam) := by
  have hK : Commute X (bellResolventAt ℛ hT.tagC retSlots cAddr s lam) :=
    commute_nonsing_inv ((Commute.one_right X).add_right
      ((Commute.sum_right _ _ _ fun i _ =>
        (hC i).mul_right (by
          by_cases hci : cAddr = .slotIn i
          · rw [hci, bellAt_self_eq_op1]; exact hO (.slotIn i) _
          · exact commute_bellAt_of_commute_op1 ℛ hO hci)).smul_right _))
  exact commute_ptAt_of_commute_op1 ℛ hO cAddr _ hK

/-- Bell transfer of `R_s` (`[L14]`(8) with tag projectors):
`K_{yAddr} Φ_{yAddr, cAddr} K_{yAddr} = R_{cAddr} Φ_{yAddr, cAddr} R_{cAddr}`. -/
theorem weightRAt_transfer (hT : TagProjData ℛ) {yAddr cAddr : TC.Addr L} (hyc : yAddr ≠ cAddr)
    (s : Fin L) (hy : ∀ i ∈ retSlots.filter (· < s), yAddr ≠ .slotIn i)
    (hc : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 ≤ lam) :
    bellResolventAt ℛ hT.tagC retSlots yAddr s lam * ℛ.bellAt yAddr cAddr *
        bellResolventAt ℛ hT.tagC retSlots yAddr s lam =
      weightRAt ℛ hT.tagC retSlots cAddr s lam * ℛ.bellAt yAddr cAddr *
        weightRAt ℛ hT.tagC retSlots cAddr s lam := by
  set S := retSlots.filter (· < s)
  have hblock : ∀ U ∈ S.powerset,
      tagBlockProj hT.tagC hT.tagC_commute_tagC S U *
        (bellResolventAt ℛ hT.tagC retSlots yAddr s lam * ℛ.bellAt yAddr cAddr *
          bellResolventAt ℛ hT.tagC retSlots yAddr s lam) =
      tagBlockProj hT.tagC hT.tagC_commute_tagC S U *
        (weightRAt ℛ hT.tagC retSlots cAddr s lam * ℛ.bellAt yAddr cAddr *
          weightRAt ℛ hT.tagC retSlots cAddr s lam) := by
    intro U hU
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    set P_U := tagBlockProj hT.tagC hT.tagC_commute_tagC S U
    have hPI : P_U * P_U = P_U :=
      tagBlockProj_mul_self hT.tagC hT.tagC_mul_self hT.tagC_commute_tagC S U
    have hPK : Commute P_U (bellResolventAt ℛ hT.tagC retSlots yAddr s lam) :=
      commute_nonsing_inv ((Commute.one_right P_U).add_right
        ((Commute.sum_right _ _ _ fun i hi =>
          (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U
            (fun j _ => hT.tagC_commute_tagC i j)).symm.mul_right
            (tagBlockProj_commute_bellAt ℛ hT S U (hy i hi))).smul_right _))
    have hPR : Commute P_U (weightRAt ℛ hT.tagC retSlots cAddr s lam) :=
      weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam
        (fun i => (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U
          (fun j _ => hT.tagC_commute_tagC i j)).symm)
        (fun a A => (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U
          (fun j _ => (hT.tagC_commute_op1 j a A).symm)).symm)
    have hPΦ : Commute P_U (ℛ.bellAt yAddr cAddr) :=
      tagBlockProj_commute_bellAt ℛ hT S U hyc
    have hyU : yAddr ∉ U.image .slotIn := by
      intro hm; obtain ⟨i, hiU, hi⟩ := Finset.mem_image.mp hm; exact hy i (hUS hiU) hi.symm
    have hcU : cAddr ∉ U.image .slotIn := by
      intro hm; obtain ⟨i, hiU, hi⟩ := Finset.mem_image.mp hm; exact hc i (hUS hiU) hi.symm
    have proj_sand : ∀ {A B : CMatrix Ω}, Commute P_U A → Commute P_U B →
        P_U * (A * B * A) = (P_U * A) * (P_U * B) * (P_U * A) := fun {A B} hA hB => by
      symm
      calc P_U * A * (P_U * B) * (P_U * A)
          = P_U * (A * P_U) * (B * P_U) * A := by simp only [Matrix.mul_assoc]
        _ = P_U * (P_U * A) * (P_U * B) * A := by rw [hA.symm.eq, hB.symm.eq]
        _ = P_U * (A * (P_U * B) * A) := by
            rw [← Matrix.mul_assoc P_U P_U A, hPI]; simp only [Matrix.mul_assoc]
        _ = P_U * ((A * P_U) * (B * A)) := by simp only [Matrix.mul_assoc]
        _ = P_U * ((P_U * A) * (B * A)) := by rw [hA.symm.eq]
        _ = (P_U * P_U) * (A * B * A) := by simp only [Matrix.mul_assoc]
        _ = P_U * (A * B * A) := by rw [hPI]
    have hL : P_U * (bellResolventAt ℛ hT.tagC retSlots yAddr s lam * ℛ.bellAt yAddr cAddr *
          bellResolventAt ℛ hT.tagC retSlots yAddr s lam) =
        P_U * (bellResolvent ℛ yAddr (U.image .slotIn) lam * ℛ.bellAt yAddr cAddr *
          bellResolvent ℛ yAddr (U.image .slotIn) lam) := by
      have hK := tagBlockProj_mul_bellResolventAt ℛ retSlots hT yAddr s hy hlam hUS
      have hPKu : Commute P_U (bellResolvent ℛ yAddr (U.image .slotIn) lam) :=
        commute_nonsing_inv ((Commute.one_right P_U).add_right
          ((Commute.sum_right _ _ _ fun a ha =>
            tagBlockProj_commute_bellAt ℛ hT S U (fun h => hyU (by rw [h]; exact ha))).smul_right _))
      rw [proj_sand hPK hPΦ, hK, ← proj_sand hPKu hPΦ]
    have hR : P_U * (weightRAt ℛ hT.tagC retSlots cAddr s lam * ℛ.bellAt yAddr cAddr *
          weightRAt ℛ hT.tagC retSlots cAddr s lam) =
        P_U * (transferWeight ℛ cAddr (U.image .slotIn) lam * ℛ.bellAt yAddr cAddr *
          transferWeight ℛ cAddr (U.image .slotIn) lam) := by
      have hReq := tagBlockProj_mul_weightRAt ℛ retSlots hT cAddr s hc hlam hUS
      have hPTu : Commute P_U (transferWeight ℛ cAddr (U.image .slotIn) lam) := by
        have hM : ∀ A, Commute P_U (ℛ.op1 cAddr A) := fun A =>
          (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC S U fun i _ =>
            (hT.tagC_commute_op1 i cAddr A).symm).symm
        have hKu : Commute P_U (bellResolvent ℛ cAddr (U.image .slotIn) lam) :=
          commute_nonsing_inv ((Commute.one_right P_U).add_right
            ((Commute.sum_right _ _ _ fun a ha =>
              tagBlockProj_commute_bellAt ℛ hT S U (fun h => hcU (by rw [h]; exact ha))).smul_right _))
        show P_U * ℛ.ptAt cAddr _ = ℛ.ptAt cAddr _ * P_U
        rw [← ℛ.ptAt_mul_left hM, ← ℛ.ptAt_mul_right hM, hKu.eq]
      rw [proj_sand hPR hPΦ, hReq, ← proj_sand hPTu hPΦ]
    rw [hL, hR, bell_weight_transfer ℛ hlam hyU hcU hyc]
  calc bellResolventAt ℛ hT.tagC retSlots yAddr s lam * ℛ.bellAt yAddr cAddr *
          bellResolventAt ℛ hT.tagC retSlots yAddr s lam
      = (∑ U ∈ S.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC S U) * _ := by
        rw [sum_tagBlockProj, Matrix.one_mul]
    _ = ∑ U ∈ S.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC S U * _ := Matrix.sum_mul _ _ _
    _ = ∑ U ∈ S.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC S U *
          (weightRAt ℛ hT.tagC retSlots cAddr s lam * ℛ.bellAt yAddr cAddr *
            weightRAt ℛ hT.tagC retSlots cAddr s lam) := Finset.sum_congr rfl hblock
    _ = (∑ U ∈ S.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC S U) * _ :=
        (Matrix.sum_mul _ _ _).symm
    _ = _ := by rw [sum_tagBlockProj, Matrix.one_mul]

private theorem sum_weightRAt_bell_le_finset (hT : TagProjData ℛ) {yAddr : TC.Addr L}
    (hy : ∀ i ∈ retSlots, yAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 < lam)
    {T : Finset (Fin L)} (hTsub : T ⊆ retSlots) :
    ∑ s ∈ T,
        weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
          (hT.tagC s * ℛ.bellAt (.slotIn s) yAddr) *
          weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  let P' : Fin L → CMatrix Ω := fun i =>
    if i ∈ retSlots then hT.tagC i * ℛ.bellAt yAddr (.slotIn i) else 0
  have hP'H : ∀ i, (P' i).IsHermitian := fun i => by
    dsimp only [P']; split_ifs with hi
    · have hci := hy i hi
      have hc := commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 i) hci
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (ℛ.bellAt_isHermitian hci).eq,
        (hT.tagC_isHermitian i).eq, hc.eq]
    · exact Matrix.isHermitian_zero
  have hP'I : ∀ i, P' i * P' i = P' i := fun i => by
    dsimp only [P']; split_ifs with hi
    · have hci := hy i hi
      have hc := commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 i) hci
      calc hT.tagC i * ℛ.bellAt yAddr (.slotIn i) * (hT.tagC i * ℛ.bellAt yAddr (.slotIn i))
          = (hT.tagC i * hT.tagC i) *
              (ℛ.bellAt yAddr (.slotIn i) * ℛ.bellAt yAddr (.slotIn i)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ℛ.bellAt _ _), hc.symm.eq, Matrix.mul_assoc]
        _ = hT.tagC i * ℛ.bellAt yAddr (.slotIn i) := by
            rw [hT.tagC_mul_self i, ℛ.bellAt_mul_self hci]
    · exact Matrix.zero_mul 0
  have heq : ∑ s ∈ T,
        weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
          (hT.tagC s * ℛ.bellAt (.slotIn s) yAddr) *
          weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam =
      ∑ s ∈ T, LC.resolventWeight lam P' s * P' s * LC.resolventWeight lam P' s := by
    refine Finset.sum_congr rfl fun s hsT => ?_
    have hs : s ∈ retSlots := hTsub hsT
    have hys : yAddr ≠ .slotIn s := hy s hs
    have hKeq : bellResolventAt ℛ hT.tagC retSlots yAddr s lam = LC.resolventWeight lam P' s := by
      simp only [bellResolventAt, retSumAt, LC.resolventWeight, P', Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      congr 4; ext i; simp [and_comm]
    have hcR : Commute (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) (hT.tagC s) :=
      (weightRAt_commute_of_commute ℛ retSlots hT (.slotIn s) s lam
        (fun i => hT.tagC_commute_tagC s i) (hT.tagC_commute_op1 s)).symm
    have hcK : Commute (bellResolventAt ℛ hT.tagC retSlots yAddr s lam) (hT.tagC s) :=
      (commute_nonsing_inv ((Commute.one_right _).add_right
        ((Commute.sum_right _ _ _ fun i hi =>
          (hT.tagC_commute_tagC s i).mul_right
            (commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 s)
              (hy i (Finset.mem_filter.mp hi).1))).smul_right _))).symm
    have htr := weightRAt_transfer ℛ retSlots hT hys s
      (fun i hi => hy i (Finset.mem_filter.mp hi).1)
      (fun i hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (by cases h; rfl)) hlam.le
    have hbt : ℛ.bellAt (.slotIn s) yAddr = ℛ.bellAt yAddr (.slotIn s) :=
      ℛ.bellAt_comm hys
    simp only [P', if_pos hs, ← hKeq, hbt]
    calc weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
            (hT.tagC s * ℛ.bellAt yAddr (.slotIn s)) *
            weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam
        = hT.tagC s * (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
            ℛ.bellAt yAddr (.slotIn s) *
            weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) := by
          rw [← Matrix.mul_assoc, hcR.eq]; simp only [Matrix.mul_assoc]
      _ = hT.tagC s * (bellResolventAt ℛ hT.tagC retSlots yAddr s lam *
            ℛ.bellAt yAddr (.slotIn s) *
            bellResolventAt ℛ hT.tagC retSlots yAddr s lam) := by rw [← htr]
      _ = bellResolventAt ℛ hT.tagC retSlots yAddr s lam *
            (hT.tagC s * ℛ.bellAt yAddr (.slotIn s)) *
            bellResolventAt ℛ hT.tagC retSlots yAddr s lam := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcK.symm.eq]; simp only [Matrix.mul_assoc]
  rw [heq]
  exact LC.resolvent_sum_le P' hP'H hP'I hlam T

/-- `∑_{s ∈ retSlots, s < t} R_s (Π^C_s Φ_{I_s, yAddr}) R_s ⪯ ((1 + λ) / λ) I`. -/
theorem sum_weightRAt_bell_le (hT : TagProjData ℛ) {yAddr : TC.Addr L}
    (hy : ∀ i ∈ retSlots, yAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 < lam) (t : Fin L) :
    ∑ s ∈ retSlots.filter (· < t),
        weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
          (hT.tagC s * ℛ.bellAt (.slotIn s) yAddr) *
          weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) :=
  sum_weightRAt_bell_le_finset ℛ retSlots hT hy hlam (Finset.filter_subset _ _)

/-- Unfiltered version `∑_{s ∈ retSlots} R_s (Π^C_s Φ_{I_s, yAddr}) R_s ⪯ ((1 + λ) / λ) I` (for
`LAppNormLow`, `[L23]`(2): `∑_s A_s ⪯ C_λ I`). -/
theorem sum_weightRAt_bell_le_univ (hT : TagProjData ℛ) {yAddr : TC.Addr L}
    (hy : ∀ i ∈ retSlots, yAddr ≠ .slotIn i) {lam : ℝ} (hlam : 0 < lam) :
    ∑ s ∈ retSlots,
        weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
          (hT.tagC s * ℛ.bellAt (.slotIn s) yAddr) *
          weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) :=
  sum_weightRAt_bell_le_finset ℛ retSlots hT hy hlam Finset.Subset.rfl

private theorem weightPAt_isProj (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L}
    (hco : cAddr ≠ outAddr) {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A)) (s : Fin L) :
    (weightPAt ℛ hT.tagC cAddr outAddr pTag s).IsHermitian ∧
      weightPAt ℛ hT.tagC cAddr outAddr pTag s * weightPAt ℛ hT.tagC cAddr outAddr pTag s =
        weightPAt ℛ hT.tagC cAddr outAddr pTag s := by
  have hc1 : Commute (hT.tagC s) (ℛ.bellAt cAddr outAddr) :=
    commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 s) hco
  have hc2 : Commute pTag (ℛ.bellAt cAddr outAddr) :=
    commute_bellAt_of_commute_op1 ℛ hpO hco
  have hcp : Commute (hT.tagC s) pTag := (hpC s).symm
  constructor
  · rw [weightPAt, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (ℛ.bellAt_isHermitian hco).eq, hpH.eq, (hT.tagC_isHermitian s).eq,
      hcp.symm.eq, ← Matrix.mul_assoc, hc1.symm.eq, Matrix.mul_assoc, hc2.symm.eq,
      ← Matrix.mul_assoc]
  · calc hT.tagC s * pTag * ℛ.bellAt cAddr outAddr *
            (hT.tagC s * pTag * ℛ.bellAt cAddr outAddr)
        = (hT.tagC s * pTag) * (hT.tagC s * pTag) *
            (ℛ.bellAt cAddr outAddr * ℛ.bellAt cAddr outAddr) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ℛ.bellAt cAddr outAddr) (hT.tagC s), hc1.symm.eq,
            Matrix.mul_assoc (hT.tagC s), ← Matrix.mul_assoc (ℛ.bellAt cAddr outAddr) pTag,
            hc2.symm.eq]
          simp only [Matrix.mul_assoc]
      _ = hT.tagC s * pTag * ℛ.bellAt cAddr outAddr := by
          rw [Matrix.mul_assoc (hT.tagC s) pTag, ← Matrix.mul_assoc pTag (hT.tagC s), hcp.symm.eq,
            Matrix.mul_assoc (hT.tagC s) pTag pTag, hpI,
            ← Matrix.mul_assoc (hT.tagC s) (hT.tagC s), hT.tagC_mul_self s,
            ℛ.bellAt_mul_self hco]

theorem weightEAt_posSemidef (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (s : Fin L) (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i)
    {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k)) :
    (weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀).PosSemidef := by
  have hp := weightPAt_isProj ℛ hT hco hpH hpI hpC hpO s
  have hP := TC.posSemidef_of_isProj hp.1 hp.2
  have h := hP.conjTranspose_mul_mul_same (weightRAt ℛ hT.tagC retSlots cAddr s lam * ℛ.op1 outAddr E₀)
  rw [Matrix.conjTranspose_mul, (weightRAt_isHermitian ℛ retSlots hT cAddr s hdisj hlam).eq] at h
  simpa only [weightEAt, Matrix.mul_assoc] using h

theorem weightEAt_isHermitian (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (s : Fin L) (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i)
    {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k)) :
    (weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀).IsHermitian :=
  (weightEAt_posSemidef ℛ retSlots hT hco hpH hpI hpC hpO s hdisj hlam E₀).isHermitian

theorem weightEAt_le (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (s : Fin L) (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i)
    {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ ≤
      (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  have hp := weightPAt_isProj ℛ hT hco hpH hpI hpC hpO s
  have hP1 : weightPAt ℛ hT.tagC cAddr outAddr pTag s ≤ 1 := TC.isProj_le_one hp.1 hp.2
  have hb := weightRAt_bounds ℛ retSlots hT cAddr s hdisj hlam
  have hR2 : weightRAt ℛ hT.tagC retSlots cAddr s lam *
        weightRAt ℛ hT.tagC retSlots cAddr s lam ≤
      (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix Ω) := by
    have h := mul_le_smul_one_of_commute (by linarith) hb.2 hb.1 hb.2 (Commute.refl _)
    rwa [← sq (1 + lam)] at h
  have hmid : weightRAt ℛ hT.tagC retSlots cAddr s lam *
        weightPAt ℛ hT.tagC cAddr outAddr pTag s *
        weightRAt ℛ hT.tagC retSlots cAddr s lam ≤
      (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix Ω) := by
    have h1 := TC.conjTranspose_mul_mul_le hP1 (weightRAt ℛ hT.tagC retSlots cAddr s lam)
    rw [(Matrix.nonneg_iff_posSemidef.mp hb.1).isHermitian.eq, Matrix.mul_one] at h1
    exact h1.trans hR2
  have h := conjTranspose_mul_mul_le_smul_one (sq_nonneg (1 + lam)) hmid
    (op1_conjTranspose_mul_self_le_one ℛ outAddr hE)
  simpa only [weightEAt, Matrix.mul_assoc] using h

theorem norm_weightEAt_le (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (s : Fin L) (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i)
    {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    ‖weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀‖ ≤ (1 + lam) ^ 2 := by
  have h0 := (weightEAt_posSemidef ℛ retSlots hT hco hpH hpI hpC hpO s hdisj hlam E₀).nonneg
  have h1 := weightEAt_le ℛ retSlots hT hco hpH hpI hpC hpO s hdisj hlam hE
  exact (TC.norm_le_norm_of_nonneg_of_le h0 h1).trans
    ((TC.norm_smul_one_le _).trans_eq (Complex.norm_of_nonneg (sq_nonneg _)))

theorem tagC_mul_weightEAt (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L}
    {pTag : CMatrix Ω} (_hpC : ∀ i, Commute pTag (hT.tagC i))
    (s : Fin L) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) :
    hT.tagC s * weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ =
      weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ := by
  have hcE : Commute (hT.tagC s) (ℛ.op1 outAddr E₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hT.tagC_commute_op1 s outAddr E₀ᴴ
  have hcR : Commute (hT.tagC s) (weightRAt ℛ hT.tagC retSlots cAddr s lam) :=
    weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam
      (fun i => hT.tagC_commute_tagC s i) (hT.tagC_commute_op1 s)
  calc hT.tagC s * weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀
      = (ℛ.op1 outAddr E₀)ᴴ * weightRAt ℛ hT.tagC retSlots cAddr s lam *
          ((hT.tagC s * hT.tagC s) * pTag * ℛ.bellAt cAddr outAddr) *
          weightRAt ℛ hT.tagC retSlots cAddr s lam * ℛ.op1 outAddr E₀ := by
        simp only [weightEAt, weightPAt, ← Matrix.mul_assoc]
        rw [hcE.eq, Matrix.mul_assoc (ℛ.op1 outAddr E₀)ᴴ (hT.tagC s), hcR.eq]
        simp only [Matrix.mul_assoc]
    _ = weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ := by
        rw [hT.tagC_mul_self s]; rfl

theorem pTag_mul_weightEAt (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L}
    {pTag : CMatrix Ω} (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (s : Fin L) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) :
    pTag * weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ =
      weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ := by
  have hcE : Commute pTag (ℛ.op1 outAddr E₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hpO outAddr E₀ᴴ
  have hcR : Commute pTag (weightRAt ℛ hT.tagC retSlots cAddr s lam) :=
    weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam hpC hpO
  simp only [weightEAt, weightPAt, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc pTag (ℛ.op1 outAddr E₀)ᴴ, hcE.eq,
    Matrix.mul_assoc (ℛ.op1 outAddr E₀)ᴴ pTag,
    ← Matrix.mul_assoc pTag (weightRAt ℛ hT.tagC retSlots cAddr s lam), hcR.eq,
    Matrix.mul_assoc (weightRAt ℛ hT.tagC retSlots cAddr s lam) pTag,
    ← Matrix.mul_assoc pTag (hT.tagC s), (hpC s).eq,
    Matrix.mul_assoc (hT.tagC s) pTag,
    ← Matrix.mul_assoc pTag pTag, hpI]

private theorem sum_weightEAt_le_finset (hT : TagProjData ℛ) {outAddr : TC.Addr L}
    (hout : ∀ i ∈ retSlots, outAddr ≠ .slotIn i)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    {T : Finset (Fin L)} (hTsub : T ⊆ retSlots) :
    ∑ s ∈ T, weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀ ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  have hterm : ∀ s ∈ T,
      weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀ ≤
        (ℛ.op1 outAddr E₀)ᴴ *
          (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
            (hT.tagC s * ℛ.bellAt (.slotIn s) outAddr) *
            weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) *
          ℛ.op1 outAddr E₀ := by
    intro s hsT
    have hs : s ∈ retSlots := hTsub hsT
    have hcR_E : Commute (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) (ℛ.op1 outAddr E₀) :=
      weightRAt_commute_op1 ℛ retSlots hT (.slotIn s) s lam (hout s hs)
        (fun i hi => hout i (Finset.mem_filter.mp hi).1) E₀
    have hcR_Eh : Commute (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) (ℛ.op1 outAddr E₀)ᴴ := by
      rw [ℛ.op1_conjTranspose]
      exact weightRAt_commute_op1 ℛ retSlots hT (.slotIn s) s lam (hout s hs)
        (fun i hi => hout i (Finset.mem_filter.mp hi).1) E₀ᴴ
    have hcP_E : Commute pTag (ℛ.op1 outAddr E₀) := hpO outAddr E₀
    have hcP_Eh : Commute pTag (ℛ.op1 outAddr E₀)ᴴ := by
      rw [ℛ.op1_conjTranspose]; exact hpO outAddr E₀ᴴ
    have hcP_R : Commute pTag (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) :=
      weightRAt_commute_of_commute ℛ retSlots hT (.slotIn s) s lam hpC hpO
    have hcP_B : Commute pTag (ℛ.bellAt (.slotIn s) outAddr) :=
      commute_bellAt_of_commute_op1 ℛ hpO (hout s hs).symm
    set X := weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
      (hT.tagC s * ℛ.bellAt (.slotIn s) outAddr) *
      weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam
    have hXpsd : X.PosSemidef := by
      have hdisj : ∀ i ∈ retSlots.filter (· < s), TC.Addr.slotIn s ≠ .slotIn i :=
        fun i hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (TC.Addr.slotIn.inj h).symm
      have hRH := weightRAt_isHermitian ℛ retSlots hT (.slotIn s) s hdisj hlam.le
      have hcb := commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 s) (hout s hs).symm
      have hmidP : (hT.tagC s * ℛ.bellAt (.slotIn s) outAddr).PosSemidef := by
        refine TC.posSemidef_of_isProj ?_ ?_
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
            (ℛ.bellAt_isHermitian (hout s hs).symm).eq, (hT.tagC_isHermitian s).eq, hcb.eq]
        · calc hT.tagC s * ℛ.bellAt (.slotIn s) outAddr *
                  (hT.tagC s * ℛ.bellAt (.slotIn s) outAddr)
                = (hT.tagC s * hT.tagC s) *
                    (ℛ.bellAt (.slotIn s) outAddr * ℛ.bellAt (.slotIn s) outAddr) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (ℛ.bellAt _ _), hcb.symm.eq, Matrix.mul_assoc]
              _ = _ := by rw [hT.tagC_mul_self s, ℛ.bellAt_mul_self (hout s hs).symm]
      have h := hmidP.conjTranspose_mul_mul_same (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam)
      rwa [hRH.eq] at h
    have hEq : weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀ =
        (ℛ.op1 outAddr E₀)ᴴ * (pTag * X) * ℛ.op1 outAddr E₀ := by
      have hpX : pTag * X = weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
          weightPAt ℛ hT.tagC (.slotIn s) outAddr pTag s *
          weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam := by
        simp only [X, weightPAt, ← Matrix.mul_assoc]
        rw [hcP_R.eq, Matrix.mul_assoc _ pTag (hT.tagC s), (hpC s).eq]
        simp only [Matrix.mul_assoc]
      rw [hpX]; simp only [weightEAt, Matrix.mul_assoc]
    rw [hEq]
    exact TC.conjTranspose_mul_mul_le
      (proj_mul_le_of_commute hpH hpI hXpsd
        ((hcP_R.mul_right ((hpC s).mul_right hcP_B)).mul_right hcP_R))
      (ℛ.op1 outAddr E₀)
  calc ∑ s ∈ T, weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀
      ≤ ∑ s ∈ T, (ℛ.op1 outAddr E₀)ᴴ *
          (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
            (hT.tagC s * ℛ.bellAt (.slotIn s) outAddr) *
            weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) *
          ℛ.op1 outAddr E₀ := Finset.sum_le_sum hterm
    _ = (ℛ.op1 outAddr E₀)ᴴ *
          (∑ s ∈ T, weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam *
            (hT.tagC s * ℛ.bellAt (.slotIn s) outAddr) *
            weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) *
          ℛ.op1 outAddr E₀ := by rw [Matrix.mul_sum, Matrix.sum_mul]
    _ ≤ (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) :=
        conjTranspose_mul_mul_le_smul_one (div_pos (by linarith) hlam).le
          (sum_weightRAt_bell_le_finset ℛ retSlots hT hout hlam hTsub)
          (op1_conjTranspose_mul_self_le_one ℛ outAddr hE)

/-- **`sum_Est_le` (generic)**: `∑_{s ∈ retSlots, s < t} E_{st} ⪯ ((1 + λ) / λ) I`. -/
theorem sum_weightEAt_le (hT : TagProjData ℛ) {outAddr : TC.Addr L}
    (hout : ∀ i ∈ retSlots, outAddr ≠ .slotIn i)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) (t : Fin L) :
    ∑ s ∈ retSlots.filter (· < t),
        weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀ ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) :=
  sum_weightEAt_le_finset ℛ retSlots hT hout hpH hpI hpC hpO hlam hE (Finset.filter_subset _ _)

/-- Unfiltered version `∑_{s ∈ retSlots} E_{s, outAddr} ⪯ ((1 + λ) / λ) I` (for `LAppNormLow`,
`[L23]`(2): `∑_s A_s ⪯ C_λ I`). -/
theorem sum_weightEAt_le_univ (hT : TagProjData ℛ) {outAddr : TC.Addr L}
    (hout : ∀ i ∈ retSlots, outAddr ≠ .slotIn i)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ retSlots, weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀ ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) :=
  sum_weightEAt_le_finset ℛ retSlots hT hout hpH hpI hpC hpO hlam hE Finset.Subset.rfl

set_option maxHeartbeats 800000 in
/-- **`avOut_Est` (generic, exact)**:
`av_{outAddr} E_{s, outAddr} = N⁻¹ • (Π^C_s pTag R_s ((E₀ E₀ᴴ)ᵀ)_{cAddr} R_s)`. -/
theorem avOut_weightEAt (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpC : ∀ i, Commute pTag (hT.tagC i))
    (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (hpOut : pTag * ℛ.op1 outAddr 1 = pTag)
    (s : Fin L) (hout : ∀ i ∈ retSlots.filter (· < s), outAddr ≠ .slotIn i)
    (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) :
    ℛ.avAt outAddr (weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀) =
      (4 ^ k : ℂ)⁻¹ • (hT.tagC s * pTag * weightRAt ℛ hT.tagC retSlots cAddr s lam *
        ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ * weightRAt ℛ hT.tagC retSlots cAddr s lam) := by
  set R := weightRAt ℛ hT.tagC retSlots cAddr s lam
  have hcR_out : ∀ A, Commute R (ℛ.op1 outAddr A) := fun A =>
    weightRAt_commute_op1 ℛ retSlots hT cAddr s lam hco.symm hout A
  have hcC_out : ∀ A, Commute (hT.tagC s) (ℛ.op1 outAddr A) := hT.tagC_commute_op1 s outAddr
  have hcP_out : ∀ A, Commute pTag (ℛ.op1 outAddr A) := hpO outAddr
  have hcC_R : Commute (hT.tagC s) R :=
    weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam
      (fun i => hT.tagC_commute_tagC s i) (hT.tagC_commute_op1 s)
  have hcP_R : Commute pTag R :=
    weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam hpC hpO
  have hcC_c : ∀ A, Commute (hT.tagC s) (ℛ.op1 cAddr A) := hT.tagC_commute_op1 s cAddr
  have hcP_c : ∀ A, Commute pTag (ℛ.op1 cAddr A) := hpO cAddr
  have htr1 : ℛ.op1 outAddr E₀ᴴ * ℛ.bellAt cAddr outAddr =
      ℛ.op1 cAddr (E₀ᴴ)ᵀ * ℛ.bellAt cAddr outAddr :=
    calc ℛ.op1 outAddr E₀ᴴ * ℛ.bellAt cAddr outAddr
        = ℛ.op1 outAddr E₀ᴴ * ℛ.bellAt outAddr cAddr := by rw [ℛ.bellAt_comm hco]
      _ = ℛ.op1 cAddr (E₀ᴴ)ᵀ * ℛ.bellAt outAddr cAddr := ℛ.bell_transfer_left hco.symm E₀ᴴ
      _ = ℛ.op1 cAddr (E₀ᴴ)ᵀ * ℛ.bellAt cAddr outAddr := by rw [ℛ.bellAt_comm hco.symm]
  have htr2 : ℛ.bellAt cAddr outAddr * ℛ.op1 outAddr E₀ =
      ℛ.bellAt cAddr outAddr * ℛ.op1 cAddr E₀ᵀ :=
    calc ℛ.bellAt cAddr outAddr * ℛ.op1 outAddr E₀
        = ℛ.bellAt outAddr cAddr * ℛ.op1 outAddr E₀ := by rw [ℛ.bellAt_comm hco]
      _ = ℛ.bellAt outAddr cAddr * ℛ.op1 cAddr E₀ᵀ := ℛ.bell_transfer hco.symm E₀
      _ = ℛ.bellAt cAddr outAddr * ℛ.op1 cAddr E₀ᵀ := by rw [ℛ.bellAt_comm hco.symm]
  have hrew : weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀ =
      (hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ᴴ)ᵀ) * ℛ.bellAt cAddr outAddr *
        (ℛ.op1 cAddr E₀ᵀ * R) := by
    simp only [weightEAt, weightPAt, ℛ.op1_conjTranspose]
    calc ℛ.op1 outAddr E₀ᴴ * R * (hT.tagC s * pTag * ℛ.bellAt cAddr outAddr) * R *
            ℛ.op1 outAddr E₀
        = hT.tagC s * pTag * R * (ℛ.op1 outAddr E₀ᴴ * ℛ.bellAt cAddr outAddr) *
            (ℛ.op1 outAddr E₀ * R) := by
          rw [(hcR_out E₀ᴴ).symm.eq,
            show R * ℛ.op1 outAddr E₀ᴴ * (hT.tagC s * pTag * ℛ.bellAt cAddr outAddr) * R *
                ℛ.op1 outAddr E₀ =
              R * (ℛ.op1 outAddr E₀ᴴ * (hT.tagC s * pTag)) * ℛ.bellAt cAddr outAddr *
                (R * ℛ.op1 outAddr E₀) by simp only [Matrix.mul_assoc],
            ((hcC_out E₀ᴴ).mul_left (hcP_out E₀ᴴ)).symm.eq,
            ← Matrix.mul_assoc R (hT.tagC s * pTag),
            (hcC_R.mul_left hcP_R).symm.eq,
            (hcR_out E₀).eq]
          simp only [Matrix.mul_assoc]
      _ = hT.tagC s * pTag * R * (ℛ.op1 cAddr (E₀ᴴ)ᵀ * ℛ.bellAt cAddr outAddr *
            ℛ.op1 cAddr E₀ᵀ) * R := by
          rw [htr1, ← Matrix.mul_assoc (hT.tagC s * pTag * R),
            Matrix.mul_assoc (hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ᴴ)ᵀ),
            ← Matrix.mul_assoc (ℛ.bellAt cAddr outAddr), htr2]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hrew]
  have hL : ∀ A, Commute (hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ᴴ)ᵀ) (ℛ.op1 outAddr A) := fun A =>
    (((hcC_out A).mul_left (hcP_out A)).mul_left (hcR_out A)).mul_left
      (ℛ.op1_commute hco (E₀ᴴ)ᵀ A)
  have hR : ∀ A, Commute (ℛ.op1 cAddr E₀ᵀ * R) (ℛ.op1 outAddr A) := fun A =>
    (ℛ.op1_commute hco E₀ᵀ A).mul_left (hcR_out A)
  rw [Matrix.mul_assoc (hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ᴴ)ᵀ),
    ℛ.avAt_mul_left hL, ℛ.avAt_mul_right hR, ℛ.avAt_bell_right hco, ℛ.op2_one hco,
    Matrix.smul_mul, Matrix.mul_smul]
  refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) ?_
  have hcomm_out : Commute (ℛ.op1 outAddr (1 : CMatrix (TC.Dat k))) (ℛ.op1 cAddr E₀ᵀ) :=
    ℛ.op1_commute hco.symm 1 E₀ᵀ
  calc hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ᴴ)ᵀ *
          (ℛ.op1 cAddr 1 * ℛ.op1 outAddr 1 * (ℛ.op1 cAddr E₀ᵀ * R))
      = hT.tagC s * pTag * R *
          (ℛ.op1 cAddr (E₀ᴴ)ᵀ * ℛ.op1 cAddr 1 * ℛ.op1 cAddr E₀ᵀ) * ℛ.op1 outAddr 1 * R := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ℛ.op1 outAddr 1) (ℛ.op1 cAddr E₀ᵀ), hcomm_out.eq]
        simp only [Matrix.mul_assoc]
    _ = hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ * ℛ.op1 outAddr 1 * R := by
        rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.mul_one, ← Matrix.transpose_mul]
    _ = hT.tagC s * pTag * ℛ.op1 outAddr 1 * R * ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ * R := by
        rw [Matrix.mul_assoc (hT.tagC s * pTag * R), (ℛ.op1_commute hco (E₀ * E₀ᴴ)ᵀ 1).eq,
          ← Matrix.mul_assoc (hT.tagC s * pTag * R),
          Matrix.mul_assoc (hT.tagC s * pTag) R (ℛ.op1 outAddr 1), (hcR_out 1).eq]
        simp only [Matrix.mul_assoc]
    _ = hT.tagC s * pTag * R * ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ * R := by
        rw [Matrix.mul_assoc (hT.tagC s) pTag, hpOut]

private theorem transpose_mul_conjTranspose_le_one {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    (E₀ * E₀ᴴ)ᵀ ≤ 1 := by
  have hsq : ‖E₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg E₀]
  have h1 : (1 - E₀ * E₀ᴴ).PosSemidef := by
    have h := TC.mul_conjTranspose_le E₀
    refine Matrix.le_iff.mp (h.trans ?_)
    rw [Matrix.le_iff]
    rw [show (1 : CMatrix (TC.Dat k)) - ((‖E₀‖ ^ 2 : ℝ) : ℂ) • 1 =
        ((1 - ‖E₀‖ ^ 2 : ℝ) : ℂ) • 1 by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hsq))
  rw [Matrix.le_iff, ← Matrix.transpose_one, ← Matrix.transpose_sub]
  exact h1.transpose

/-- `av_{outAddr} E_{s, outAddr} ⪯ N⁻¹ • (Π^C_s pTag R_s²)` (for `‖E₀‖ ≤ 1`). -/
theorem avOut_weightEAt_le_sq (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (hpOut : pTag * ℛ.op1 outAddr 1 = pTag)
    (s : Fin L) (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i)
    (hout : ∀ i ∈ retSlots.filter (· < s), outAddr ≠ .slotIn i)
    {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    ℛ.avAt outAddr (weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀) ≤
      (4 ^ k : ℂ)⁻¹ • (hT.tagC s * pTag * weightRAt ℛ hT.tagC retSlots cAddr s lam *
        weightRAt ℛ hT.tagC retSlots cAddr s lam) := by
  rw [avOut_weightEAt ℛ retSlots hT hco hpC hpO hpOut s hout lam E₀,
    Matrix.le_iff, ← smul_sub]
  have h4 : (0 : ℂ) ≤ (4 ^ k : ℂ)⁻¹ := by
    rw [show (4 ^ k : ℂ)⁻¹ = (((4 : ℝ) ^ k)⁻¹ : ℝ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity)
  refine (Matrix.le_iff.mp ?_).smul h4
  set R := weightRAt ℛ hT.tagC retSlots cAddr s lam
  set Q := hT.tagC s * pTag
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hpH.eq, (hT.tagC_isHermitian s).eq,
      (hpC s).eq]
  have hQI : Q * Q = Q := by
    calc (hT.tagC s * pTag) * (hT.tagC s * pTag)
        = (hT.tagC s * hT.tagC s) * (pTag * pTag) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc pTag, (hpC s).eq, Matrix.mul_assoc]
      _ = Q := by rw [hT.tagC_mul_self s, hpI]
  have hQR : Commute Q R :=
    (weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam
      (fun i => hT.tagC_commute_tagC s i) (hT.tagC_commute_op1 s)).mul_left
      (weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam hpC hpO)
  have hQM : Commute Q (ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ) :=
    (hT.tagC_commute_op1 s cAddr _).mul_left (hpO cAddr _)
  have hM1 : ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ ≤ 1 := by
    have h1 : ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ ≤ ℛ.op1 cAddr 1 := by
      rw [Matrix.le_iff, ← ℛ.op1_sub]
      exact lens_op_posSemidef (ℛ.lawful cAddr)
        (Matrix.le_iff.mp (transpose_mul_conjTranspose_le_one hE))
    exact h1.trans (TC.isProj_le_one (ℛ.op1_isHermitian cAddr Matrix.isHermitian_one)
      (by rw [← ℛ.op1_mul, Matrix.mul_one]))
  have hRH := weightRAt_isHermitian ℛ retSlots hT cAddr s hdisj hlam
  have hinner : R * ℛ.op1 cAddr (E₀ * E₀ᴴ)ᵀ * R ≤ R * R := by
    have h := TC.conjTranspose_mul_mul_le hM1 R
    rwa [hRH.eq, Matrix.mul_one] at h
  have h := proj_conj_le_of_commute hQH hQI hinner
    ((hQR.mul_right hQM).mul_right hQR) (hQR.mul_right hQR)
  simpa only [Matrix.mul_assoc] using h

/-- `av_{outAddr} E_{s, outAddr} ⪯ ((1 + λ)² / N) • 1` (for `‖E₀‖ ≤ 1`, `0 ≤ λ`). -/
theorem avOut_weightEAt_le (hT : TagProjData ℛ) {cAddr outAddr : TC.Addr L} (hco : cAddr ≠ outAddr)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    (hpOut : pTag * ℛ.op1 outAddr 1 = pTag)
    (s : Fin L) (hdisj : ∀ i ∈ retSlots.filter (· < s), cAddr ≠ .slotIn i)
    (hout : ∀ i ∈ retSlots.filter (· < s), outAddr ≠ .slotIn i)
    {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    ℛ.avAt outAddr (weightEAt ℛ hT.tagC retSlots cAddr outAddr pTag s lam E₀) ≤
      (((1 + lam) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  refine (avOut_weightEAt_le_sq ℛ retSlots hT hco hpH hpI hpC hpO hpOut s hdisj hout hlam hE).trans ?_
  set R := weightRAt ℛ hT.tagC retSlots cAddr s lam
  set Q := hT.tagC s * pTag
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hpH.eq, (hT.tagC_isHermitian s).eq,
      (hpC s).eq]
  have hQI : Q * Q = Q := by
    calc (hT.tagC s * pTag) * (hT.tagC s * pTag)
        = (hT.tagC s * hT.tagC s) * (pTag * pTag) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc pTag, (hpC s).eq, Matrix.mul_assoc]
      _ = Q := by rw [hT.tagC_mul_self s, hpI]
  have hQR : Commute Q R :=
    (weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam
      (fun i => hT.tagC_commute_tagC s i) (hT.tagC_commute_op1 s)).mul_left
      (weightRAt_commute_of_commute ℛ retSlots hT cAddr s lam hpC hpO)
  have hb := weightRAt_bounds ℛ retSlots hT cAddr s hdisj hlam
  have hR2 : R * R ≤ (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix Ω) := by
    have h := mul_le_smul_one_of_commute (by linarith) hb.2 hb.1 hb.2 (Commute.refl _)
    rwa [← sq (1 + lam)] at h
  have hQR2 : Q * (R * R) ≤ (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix Ω) :=
    (proj_mul_le_of_commute hQH hQI
      (Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hb.1 hb.1 (Commute.refl _)))
      (hQR.mul_right hQR)).trans hR2
  have h4 : (0 : ℂ) ≤ (4 ^ k : ℂ)⁻¹ := by
    rw [show (4 ^ k : ℂ)⁻¹ = (((4 : ℝ) ^ k)⁻¹ : ℝ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity)
  have h := (Matrix.le_iff.mp hQR2).smul h4
  rw [smul_sub, smul_smul] at h
  rw [Matrix.le_iff, Matrix.mul_assoc]
  convert h using 2
  push_cast
  ring

/-- `∑_{s ∈ retSlots, s < t} av_{outAddr} E_{st} ⪯ ((1 + λ) / λ) • 1`. -/
theorem sum_avOut_weightEAt_le (hT : TagProjData ℛ) {outAddr : TC.Addr L}
    (hout : ∀ i ∈ retSlots, outAddr ≠ .slotIn i)
    {pTag : CMatrix Ω} (hpH : pTag.IsHermitian) (hpI : pTag * pTag = pTag)
    (hpC : ∀ i, Commute pTag (hT.tagC i)) (hpO : ∀ a A, Commute pTag (ℛ.op1 a A))
    {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) (t : Fin L) :
    ∑ s ∈ retSlots.filter (· < t),
        ℛ.avAt outAddr (weightEAt ℛ hT.tagC retSlots (.slotIn s) outAddr pTag s lam E₀) ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix Ω) := by
  rw [← map_sum, Matrix.le_iff]
  have h := ℛ.avAt_posSemidef outAddr
    (Matrix.le_iff.mp (sum_weightEAt_le ℛ retSlots hT hout hpH hpI hpC hpO hlam hE t))
  rwa [map_sub, map_smul, ℛ.avAt_one] at h

private theorem weightB_commute_of_commute {outSlots : Finset (Fin L)}
    (tagP : Fin L → CMatrix Ω) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) {X : CMatrix Ω}
    (hP : ∀ j, Commute X (tagP j)) (hR : ∀ A, Commute X (ℛ.op1 .ref A))
    (hbell : ∀ j ∈ outSlots.filter (· ≤ t), Commute X (ℛ.bellAt .ref (.slotIn j)))
    (hbellt : Commute X (ℛ.bellAt .ref (.slotIn t))) :
    Commute X (weightB ℛ tagP outSlots θ D₀ t) := by
  have hK : Commute X (weightK ℛ tagP outSlots θ t) :=
    commute_nonsing_inv ((Commute.one_right X).add_right
      ((Commute.sum_right _ _ _ fun j hj =>
        (hP j).mul_right (hbell j (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2.le⟩))).smul_right _))
  have hD : Commute X (ℛ.op1 .ref D₀)ᴴ := by rw [ℛ.op1_conjTranspose]; exact hR D₀ᴴ
  have hLt : Commute X (weightL ℛ tagP t) := (hP t).mul_right hbellt
  exact (((hD.mul_right hK).mul_right hLt).mul_right hK).mul_right (hR D₀)

theorem weightEAt_commute_weightB (hT : TagProjData ℛ) {outSlots : Finset (Fin L)}
    (hdisj : Disjoint retSlots outSlots) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    {s t : Fin L} (hs : s ∈ retSlots) (ht : t ∈ outSlots) :
    Commute (weightEAt ℛ hT.tagC retSlots (.slotIn s) (.slotOut t) (hT.tagP t) s lam E₀)
      (weightB ℛ hT.tagP outSlots θ D₀ t) := by
  set B := weightB ℛ hT.tagP outSlots θ D₀ t
  have hne_rs : ∀ {u j : Fin L}, u ∈ retSlots → j ∈ outSlots → u ≠ j :=
    fun hu hj h => Finset.disjoint_left.mp hdisj hu (h ▸ hj)
  have hB_Ot : ∀ A, Commute B (ℛ.op1 (.slotOut t) A) := fun A =>
    weightB_commute_op1 ℛ hT.tagP outSlots hT.tagP_commute_op1 θ D₀ t
      (by intro h; cases h) (fun _ _ h => by cases h) (by intro h; cases h) A
  have hB_Is : ∀ A, Commute B (ℛ.op1 (.slotIn s) A) := fun A =>
    weightB_commute_op1 ℛ hT.tagP outSlots hT.tagP_commute_op1 θ D₀ t
      (by intro h; cases h)
      (fun j hj h => hne_rs hs (Finset.mem_filter.mp hj).1 (TC.Addr.slotIn.inj h))
      (fun h => hne_rs hs ht (TC.Addr.slotIn.inj h)) A
  have hB_C : ∀ i, Commute B (hT.tagC i) := fun i =>
    (weightB_commute_tag ℛ outSlots hT (fun j => (hT.tagP_commute_tagC j i).symm)
      (hT.tagC_commute_op1 i) θ D₀ t).symm
  have hB_P : Commute B (hT.tagP t) :=
    (weightB_commute_tag ℛ outSlots hT (hT.tagP_commute_tagP t)
      (hT.tagP_commute_op1 t) θ D₀ t).symm
  have hB_bell_pair : ∀ {u : Fin L} {b : TC.Addr L}, u ∈ retSlots →
      b ≠ .slotIn u → b ≠ .ref → (∀ j ∈ outSlots, b ≠ .slotIn j) →
      Commute B (ℛ.bellAt (.slotIn u) b) := fun {u b} hu hbu hbr hbj =>
    (weightB_commute_of_commute ℛ hT.tagP θ D₀ t
      (fun j => (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j) hbu.symm).symm)
      (fun A => (ℛ.op1_op2_commute hbu.symm (by intro h; cases h) hbr.symm A
        (LC.bellProj (TC.Dat k))).symm)
      (fun j hj => ℛ.op2_commute_of_disjoint (a := .slotIn u) (b := b) (c := .ref) (e := .slotIn j)
        hbu.symm (by intro h; cases h) (by intro h; cases h)
        (fun h => hne_rs hu (Finset.mem_filter.mp hj).1 (TC.Addr.slotIn.inj h))
        hbr (hbj j (Finset.mem_filter.mp hj).1) (LC.bellProj (TC.Dat k)) (LC.bellProj (TC.Dat k)))
      (ℛ.op2_commute_of_disjoint (a := .slotIn u) (b := b) (c := .ref) (e := .slotIn t)
        hbu.symm (by intro h; cases h) (by intro h; cases h)
        (fun h => hne_rs hu ht (TC.Addr.slotIn.inj h))
        hbr (hbj t ht) (LC.bellProj (TC.Dat k)) (LC.bellProj (TC.Dat k)))).symm
  have hB_bell_st : Commute B (ℛ.bellAt (.slotIn s) (.slotOut t)) :=
    hB_bell_pair hs (by intro h; cases h) (by intro h; cases h) (fun _ _ h => by cases h)
  have hB_K : Commute B (bellResolventAt ℛ hT.tagC retSlots (.slotIn s) s lam) :=
    commute_nonsing_inv ((Commute.one_right _).add_right
      ((Commute.sum_right _ _ _ fun i hi =>
        (hB_C i).mul_right (hB_bell_pair hs
          (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2) (TC.Addr.slotIn.inj h))
          (by intro h; cases h)
          (fun j hj h => hne_rs (Finset.mem_filter.mp hi).1 hj (TC.Addr.slotIn.inj h)))).smul_right _))
  have hB_R : Commute B (weightRAt ℛ hT.tagC retSlots (.slotIn s) s lam) := by
    change B * ℛ.ptAt (.slotIn s) _ = ℛ.ptAt (.slotIn s) _ * B
    rw [← ℛ.ptAt_mul_left hB_Is, ← ℛ.ptAt_mul_right hB_Is, hB_K.eq]
  have hB_Eh : Commute B (ℛ.op1 (.slotOut t) E₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hB_Ot E₀ᴴ
  exact ((((hB_Eh.mul_right hB_R).mul_right
    (((hB_C s).mul_right hB_P).mul_right hB_bell_st)).mul_right hB_R).mul_right (hB_Ot E₀)).symm

theorem avOut_weightEAt_commute_weightB (hT : TagProjData ℛ) {outSlots : Finset (Fin L)}
    (hdisj : Disjoint retSlots outSlots) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    {s t : Fin L} (hs : s ∈ retSlots) (ht : t ∈ outSlots) :
    Commute
      (ℛ.avAt (.slotOut t)
        (weightEAt ℛ hT.tagC retSlots (.slotIn s) (.slotOut t) (hT.tagP t) s lam E₀))
      (weightB ℛ hT.tagP outSlots θ D₀ t) := by
  have hM : ∀ A, Commute (weightB ℛ hT.tagP outSlots θ D₀ t) (ℛ.op1 (.slotOut t) A) := fun A =>
    weightB_commute_op1 ℛ hT.tagP outSlots hT.tagP_commute_op1 θ D₀ t
      (by intro h; cases h) (fun _ _ h => by cases h) (by intro h; cases h) A
  have hE := (weightEAt_commute_weightB ℛ retSlots hT hdisj θ lam D₀ E₀ hs ht).symm
  refine Commute.symm ?_
  change weightB ℛ hT.tagP outSlots θ D₀ t * ℛ.avAt (.slotOut t) _ =
    ℛ.avAt (.slotOut t) _ * weightB ℛ hT.tagP outSlots θ D₀ t
  rw [← ℛ.avAt_mul_left hM, ← ℛ.avAt_mul_right hM, hE.eq]

end ReturnWeights

end

end Indefinite.LApp
