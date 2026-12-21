import Indefinite.LCFamily2
import Indefinite.LCHistory

/-!
# Regime 2: the mark signal and the mark count (`LCMarks`)

The high range `b ≥ n` of Lemma 10.  The mark test `F_{H,Y}(τ)` of order `first`, its ideal value
`pτ` (C36(c)) and its circuit value within `2ε` of `pτ` for every `τ ∈ [-1, 1]` (C36(d)); the
operator moment bound for the number of marks of box `A` and its tail (C37).

**Paper.**  Appendix B, `sec:follow` (`sections/force.tex`), the paragraph after the bias
`E[x | σ, y_*] = τ σ y_*`: "In order first undo `W_h` on this path.  Now `Σ = x`", the ideal
expectation of `Π_⊥ Σ Hᵀ_R Y_F` is exactly `pτ`, and the circuit's expectation is within `2ε` on
the whole interval.  Then the count of the marks: their number is dominated by a binomial of mean
`mp ≤ δb`, and discarding the histories with more than a large constant times `b` marks costs
`e^{-Ω(b)}` (this file gives the tail; the polynomial split and Bernstein are `LCSlope`).

**Plan.**  Tier C outline Part 5.3, row `LCMarks` (deps `LCFamily2`, `LCHistory`; LC
C36–C37, LApp [H3]; "operator-MGF mark count (FL-17)"), X4 ("the operator version by induction
over slots"), P34 (`⟨v|z^𝒦|v⟩ ≤ (1+(z-1)p)^m`, `C_K = ⌈(e-1)δ⌉ + 2`, "`+1` is not enough") and 3.3
(two-list rule).  lower-bound outline D6 (`ψ_first`, the reference `(c, R, h')`), D7 (the
correction `C_first`, its part `Π^C_0 Π_⊥ ⊗ W`), C33 (`mp ≤ δb`), C36(c)(d) and C37 with their
proofs in 2.D, FLAG 17, and 5.4 (`LCMarks`: `Fmark`, `idealFmark`, `mark_ideal`, `mark_circuit`,
`markCount`, `markCount_mgf`, `markCount_tail`).  lower-bound appendix outline [H3]
(`LAppMarkSignal`: `Fideal_eq`, `abs_Fcirc_sub_le`) and [H4](2) (the count of the marks).

## Contents

* The mark count (C37), on the coefficient space `R × TC.Env L (Lab2 k ⊕ Lab2 k)`:
  `isMarkReg` (a register holds a mark of `A`), `markNum κ` (the number `𝒦` of such registers),
  the projectors `markProjAt R L k j` (`Π^mark_j`), the count `markCount R L k = ∑_j Π^mark_j`
  (`markCount_eq_sum`), and the spectral projectors `markLow R L k K₀ = 1[𝒦 ≤ K₀]`,
  `markTail R L k K₀ = 1[𝒦 > K₀]` (`markLow_add_markTail`, `markLow_mul_self`,
  `markTail_mul_self`, `markLow_mul_markTail`, `markLow_isHermitian`, `markTail_isHermitian`).
  Combinatorics of `markNum`: `markNum_blank`, `markNum_le`, `card_le_markNum`,
  `markNum_update_of_eq_none` (writing a label into a blank register),
  `markNum_update_of_isMarkReg_eq` (an operator that keeps the mark status of a register keeps
  `𝒦`).
* Lifted to the output space: `lift_markLow_mulVec_apply`, `lift_markTail_mulVec_apply`, and the
  commutations `commute_outRefOp_lift_markLow`, `commute_outRefOp_lift_markTail` (`1[𝒦 ≤ K₀]`
  acts on the environment only, an output-reference test does not touch it).
* The constants `markCK δ = C_K = ⌈(e-1)δ⌉ + 2` and `markK0 δ b = K₀ = ⌊C_K b⌋₊`, with
  `markCK_ge`, `lt_markK0`, `markK0_le`.
* **C37**: `markCount_mgf` (for every input, every `τ ∈ [-1, 1]`, every `θ` and `z ≥ 1`,
  `∑_ω z^{𝒦(ω)} |v(ω)|² ≤ (1 + (z-1)p)^{#A-slots} ‖v‖²`), `markCount_tail`
  (`‖1[𝒦 > K₀] v‖² ≤ e^{-b} ‖v‖²` for `b ≥ 1` and `#A-slots · p ≤ δb`) and the two-list form
  `markCount_tail_high` (`p = HP.p`, `P.CountLE HP.m mB`).
* The mark test (C36(c)(d)): `markRot S θ = ∑_h |⊥, h⟩⟨⊥, h| ⊗ W_h`; the correction `markCorr S θ`
  (`C`: undo `W` on `⊥` in order `first`); `markCore S H Y = Π_⊥ Σ Hᵀ_R Y_F`; the observable
  `markObs S H Y θ = C (Π_⊥ Σ Hᵀ_R Y_F) Cᴴ` on output ⊗ reference (`markCorr_mem_unitaryGroup`,
  `markCore_isHermitian`, `markObs_isHermitian`, `norm_markObs_le`); `Fmark P S p τ H Y θ`
  (circuit value on `ψ_first`), `idealFmark S hp hτ H Y θ` (ideal value), `markW P S p τ H Y θ`
  (`w_first(τ) = (C ⊗ 1)ᴴ v_first(τ)`) with `Fmark_eq_markW` and `markW_tau_zero` (at `τ = 0` the
  corrected output does not depend on `H, Y`; C39).
* **C36(c)** `mark_ideal : idealFmark S hp hτ H Y θ = p * τ`; **C36(d)** `mark_circuit`:
  `ErrLE P ε → |Fmark P S p τ H Y θ - p * τ| ≤ 2 * ε`.

## Conventions

* `S : TC.Sectors k D`, `n = 2^k`; the regime-2 boxes are `boxA2 S p τ H Y θ` (marks, bias `τ`)
  and `boxB2 S θ` (`LCFamily2`), the environment labels `Lab2 k ⊕ Lab2 k` (`A` left, `B` right).
* Order `first` (`A` first, then `B`) is the basis-control input `basisInput S false` (control
  `0`); `v_first(τ) = final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)` on
  `OmegaOut P (Ref k) (Lab2 k) (Lab2 k)`, with the reference `Ref k = (c, R, h')`.
* Operators on output ⊗ reference `(Fin 2 × Fin D) × Ref k` are (control ⊗ target) ⊗
  (`c` ⊗ `R` ⊗ `h'`): `Π_⊥ = S.pathProj .bot` and `Z_h = S.Zh` and `Y_F = S.dataOp (pauli Y)` on
  the target, `Hᵀ_R = (pauli H)ᵀ` on the data reference, `Z_{h'}` on the qubit reference
  (`Σ = Z_h Z_{h'}` is `parityZ S` of `LCErrorTests`).  They act on the purified output through
  `outRefOp P (Lab2 k) (Lab2 k)`.
* The mark count lives on the coefficient space `R × TC.Env L (Lab2 k ⊕ Lab2 k)` and acts on the
  purified output through `lift P` (`LCHistoryA`); it is diagonal.  `𝒦` counts the registers
  holding `some (inl (mark f u v))`: a run writes `inl` labels at the `A`-slots only (the padded
  Kraus operators of the wrong box are `0`, `TC.Protocol.boxKraus`), so on the support of a run
  this is `∑_{A-slots j} Π^mark_j` of C37, and no reference to the pattern is needed.
* Vectors are functions, inner products `star v ⬝ᵥ w`, squared norms `∑ ω, ‖v ω‖ ^ 2`; the norm of
  an operator on output ⊗ reference is the L2 operator norm (`Matrix.Norms.L2Operator`, as in
  `observable_test`).

## Deviations from the plans

* The MGF is stated in sum form, `∑ ω, z ^ markNum ω.2.2 * ‖v ω‖ ^ 2`, which is
  `Re ⟨v, z^𝒦 v⟩` for the diagonal `𝒦`; no functional calculus is needed.  The plan's `m` is
  `P.countA` (the number of `A`-slots); `markCount_tail_high` is the two-list form
  (`CountLE`, `HighParams`, `p = δ/(βb)`; `mp ≤ δ min(b, N) ≤ δb` is `HighParams.mp_le`).
* `markCount_tail` takes the hypotheses of C33 that it uses, `1 ≤ b` and
  `(P.countA : ℝ) * p ≤ δ * b`, for any real `δ`; `K₀ = markK0 δ b = ⌊C_K b⌋₊` (`Nat.floor`).
* The correction `markCorr` is the `⊥` block of D7's `C_first`:
  `Π^C_0 Π_⊥ ⊗ ∑_h |h⟩⟨h| ⊗ W_h + (1 - Π^C_0 Π_⊥)` (with the control projector, as in D7 and C42's
  `Π_* = Π^C_0 Π_⊥`).  The `V`-correction of `C_first` on path 0 commutes with `Π_⊥` and is killed
  by it, so it does not change the test; the names carry the prefix `mark` to keep them apart
  from the full corrections of `LCAlignment`/`LCWeights`.
* All statements hold for every pair of Paulis `H, Y`, including `H = I` (the ideal value is
  centered by the sign `x̂` of the flip, not by `Tr H = 0`); the paper takes `H ≠ I`.
* Hypotheses made explicit: `p ∈ [0, 1]`, `τ ∈ [-1, 1]` (the boxes are isometries;
  `idealFmark` needs the proofs), `[NeZero D]` for `mark_circuit` (`observable_test`), `z ≥ 1`.
* Added for the consumer `LCSlope`: `markLow`, `markTail` and their algebra, the commutations with
  `outRefOp`, `card_le_markNum` (the degree bound of the truncated polynomial),
  `markNum_update_of_isMarkReg_eq`, `markW`, `Fmark_eq_markW`, `markW_tau_zero`,
  `markCount_tail_high`, the constants' bounds.

## Proof route

* `markNum` lemmas: `Finset.card_filter_le`, `Finset.filter_congr`; for an update of a blank
  register the filter gains `j` exactly when `isMarkReg x` (`Function.update_apply`,
  `Finset.filter_insert`, `Finset.card_insert_of_not_mem`).  `markCount_eq_sum`: entrywise,
  `Matrix.diagonal_apply`, `Matrix.sum_apply`, `Finset.card_eq_sum_ones`, `Finset.sum_filter`,
  `Nat.cast_sum`.  The projector algebra: `Matrix.diagonal_add`, `Matrix.diagonal_mul_diagonal`,
  `Matrix.diagonal_one`, `Matrix.diagonal_conjTranspose`.
* `lift_mark*_mulVec_apply`: `lift_apply`, `Matrix.mulVec`, `dotProduct`, `Fintype.sum_prod_type`,
  `Matrix.diagonal_apply`, `Finset.sum_ite_eq`.  Commutations: entrywise; `outRefOp` keeps the
  environment (`outRefOp_apply`), the lifted projector is diagonal with entries depending on the
  environment only.
* **`markCount_mgf`** (C37.1–3, operator induction over the slots).  Put
  `M_z(t) = ∑_ω z^{𝒦(ω)} |history P VA VB ψ t ω|²` (on `Omega`).  `M_z(0) = ‖ψ‖²`
  (`initVec` lives on the blank environment, `markNum_blank`, `pre` isometric).  Step `t → t+1`
  (`history_succ`): `midOp` is unitary on `Fin D × Mem` and the weight depends on the environment
  only (`LCHistoryAAux.sum_normSq_mulVec_of_isometry` fibrewise); `slotOp` reads configurations
  whose register `t` is blank (`history_blankFrom`) and writes `some l` there
  (`slotOp_mulVec_apply`), so by `markNum_update_of_eq_none` the weight is multiplied by
  `z^{[isMarkReg (some l)]}`.  Summing over `l`: at an `A`-slot the inner operator is
  `∑_l z^{[l mark]} K_lᴴ K_l = 1 + (z-1) ∑_{l mark} K_lᴴ K_l = 1 + (z-1) p Π_0 ⪯ (1 + (z-1)p) 1`
  (`boxA2_complete`, `boxA2_markProj` with `TC.krausOf`/`TC.stine`, `0 ≤ (z-1)p`, `Π_0 ⪯ 1`); the
  `τ`-term vanishes there by `boxA2_markProj`.  At a `B`-slot the labels are `inr` (never marks)
  and `∑_l K_lᴴ K_l = 1` (`boxB2_complete`).  So
  `M_z(t+1) ≤ (1 + (z-1)p)^{[pattern t = false]} M_z(t)`, and after `P.L` steps the exponent is
  `P.countA`.  Finally `postOp` is an isometry on `Fin D × Mem` (fibrewise), and
  `‖v‖² = ‖ψ‖²` (`final_norm` with `boxA2_iso`, `boxB2_iso`).
* **`markCount_tail`** (C37.4): `lift_markTail_mulVec_apply`; on `𝒦 > K₀`,
  `1 ≤ e^{𝒦 - K₀}`; `markCount_mgf` at `z = e`; `1 + (e-1)p ≤ exp((e-1)p)`
  (`Real.add_one_le_exp`, `pow_le_pow_left`, `Real.exp_nat_mul`), `(e-1) p #A ≤ (e-1) δ b`
  (`hmp`); `K₀ > C_K b - 1 ≥ (e-1)δb + 2b - 1` (`lt_markK0`, `markCK_ge`, `0 < b`); the exponent is
  `≤ 1 - 2b ≤ -b` (`1 ≤ b`); `Real.exp_le_exp`, `Real.exp_add`.
* `markCorr_mem_unitaryGroup`: `markRotᴴ markRot = Π_⊥ = markRot markRotᴴ` (`coreOp_mul_coreOp`,
  `conjTranspose_coreOp`, `Matrix.single_mul_single_same`, `conjTranspose_gate2_mul`,
  `gate2_mul_conjTranspose`, `∑_h |h⟩⟨h| = 1`), `markRot (1 - Π_⊥) = 0 = (1 - Π_⊥) markRot`; then
  the two control blocks (`Matrix.mul_kronecker_mul`, `Matrix.single_mul_single_same`).
  `markCore_isHermitian`: `Π_⊥`, `Z_h`, `Y_F` commute (`commute_dataOp_pathProj`,
  `commute_Zh_pathProj`, `commute_qubitOp_dataOp`) and are Hermitian (`pauli_isHermitian`,
  `pauli_transpose_isHermitian`), `Matrix.conjTranspose_kronecker`.  `norm_markObs_le`:
  `‖C X Cᴴ‖ ≤ ‖X‖` for unitary `C` (`Matrix.l2_opNorm_mul`, C*-identity), and `‖X‖² = ‖Xᴴ X‖`
  with `Xᴴ X = (1 ⊗ Π_⊥) ⊗ 1` a projector.
* **`mark_ideal`** (C36(c)).  `ideal_expect` gives `∑_{ab} ⟨K_{ab} ψ, O K_{ab} ψ⟩`
  (`switchKrausFull`, control `0` applies `B A`).  `O = C (Π_⊥ …) Cᴴ` with `C` block diagonal in
  the path, so only branches ending on `⊥` count: `a = mark f u v`, `b = bot` (C34(d); `B`'s other
  branches start on path `0` or `1`, `branchB2`, `krausOf_boxB2`; `A`'s ordinary branch ends on
  path `1`, `bot`/`unused` vanish on `ψ_first`; `pathProj_mul_pathProj_of_ne`).  By
  `krausOf_boxA2_mark`, `K_{mark f u v} = α B_{fuv} + β ∑_{u',v'} s_f H_{uu'} Yᵀ_{vv'} B_{fu'v'}`
  (`α, β = biasCoeffs τ`, `s_f = flowSign f`).  The corrected branch vectors (`Cᴴ` undoes
  `W_{h+f}`) are `e_{fuv} = Cᴴ B_{fuv} ψ_first = √p (2n)^{-1} ∑_h |0⟩_C |⊥, h+f, v⟩ ⊗ |0, u, h⟩`
  (`conjTranspose_gate2_mul`, `targetVec_apply`, `amp2`), mutually orthogonal of squared norm
  `p/(2n²)`, and `Π_⊥ Σ Hᵀ_R Y_F e_{fuv} = s_f ∑ (Hᵀ)_{u''u} Y_{v''v} e_{fu''v''}`
  (`Σ = (-1)^{h+f}(-1)^h = s_f`).  With `M = Hᵀ ⊗ Y` (Hermitian, `M² = 1`) the value is
  `p/(2n²) ∑_f Tr((α + β s_f M) s_f M (α + β s_f M)) = p/(2n²) ∑_f (s_f Tr M + τ n²) = pτ`
  (`biasCoeffs_sq_add`, `biasCoeffs_two_mul`, `pauli_mul_self`, `∑_f s_f = 0`).
* **`mark_circuit`** (C36(d)): `observable_test` with `ι = refEmb S`, `basisInput_norm`,
  `norm_markObs_le`, `mark_ideal`, `ErrLE.nonneg` (written below).
* `Fmark_eq_markW`: `outRefOp_mul`, `outRefOp_conjTranspose`, `Matrix.star_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`.

Private helpers go in the namespace `Indefinite.LC.LCMarksAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### The number of marks of `A` in an environment (C37) -/

section Count

variable {k : ℕ}

/-- `true` exactly when an environment register holds a mark of box `A`
(`some (inl (mark f u v))`); blank registers, the labels of `B` and the other labels of `A` give
`false`. -/
def isMarkReg : Option (Lab2 k ⊕ Lab2 k) → Bool
  | none => false
  | some (Sum.inl l) => l.isMark
  | some (Sum.inr _) => false

variable {L : ℕ}

/-- The number `𝒦(κ)` of registers of the environment `κ` that hold a mark of `A` (C37). -/
def markNum (κ : TC.Env L (Lab2 k ⊕ Lab2 k)) : ℕ :=
  (Finset.univ.filter fun j => isMarkReg (κ j) = true).card

/-- The blank environment has no marks. -/
theorem markNum_blank : markNum (TC.Env.blank : TC.Env L (Lab2 k ⊕ Lab2 k)) = 0 := by
  simp [markNum, TC.Env.blank, isMarkReg]

/-- At most one mark per slot. -/
theorem markNum_le (κ : TC.Env L (Lab2 k ⊕ Lab2 k)) : markNum κ ≤ L :=
  (Finset.card_filter_le _ _).trans (Finset.card_fin L).le

/-- If every register of `T` holds a mark of `A`, then `𝒦 ≥ |T|` (the degree bound of
`LCSlope`: on `𝒦 ≤ K₀` a product of more than `K₀` mark insertions vanishes). -/
theorem card_le_markNum (κ : TC.Env L (Lab2 k ⊕ Lab2 k)) {T : Finset (Fin L)}
    (hT : ∀ j ∈ T, isMarkReg (κ j) = true) : T.card ≤ markNum κ :=
  Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hT j hj⟩

namespace LCMarksAux

private theorem markNum_eq_sum_ite {k L : ℕ} (κ : TC.Env L (Lab2 k ⊕ Lab2 k)) :
    markNum κ = ∑ i : Fin L, if isMarkReg (κ i) = true then 1 else 0 := by
  rw [markNum, Finset.card_filter]

end LCMarksAux

/-- Writing `x` into a blank register adds one to `𝒦` exactly when `x` is a mark of `A` (the
step of the induction of C37). -/
theorem markNum_update_of_eq_none {κ : TC.Env L (Lab2 k ⊕ Lab2 k)} {j : Fin L}
    (hj : κ j = none) (x : Option (Lab2 k ⊕ Lab2 k)) :
    markNum (Function.update κ j x) = markNum κ + if isMarkReg x = true then 1 else 0 := by
  rw [LCMarksAux.markNum_eq_sum_ite, LCMarksAux.markNum_eq_sum_ite,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      (if isMarkReg (Function.update κ j x i) = true then 1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if isMarkReg (κ i) = true then 1 else 0) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self, hj]
  simp [isMarkReg]
  omega

/-- Changing a register without changing its mark status keeps `𝒦` (for example the mark
observable `X_s`, which maps marks to marks). -/
theorem markNum_update_of_isMarkReg_eq {κ : TC.Env L (Lab2 k ⊕ Lab2 k)} {j : Fin L}
    {x : Option (Lab2 k ⊕ Lab2 k)} (hx : isMarkReg x = isMarkReg (κ j)) :
    markNum (Function.update κ j x) = markNum κ := by
  rw [LCMarksAux.markNum_eq_sum_ite, LCMarksAux.markNum_eq_sum_ite,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      (if isMarkReg (Function.update κ j x i) = true then 1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if isMarkReg (κ i) = true then 1 else 0) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self, hx]

end Count

/-! ### The mark count and its spectral projectors -/

section CountOps

variable (R : Type) [DecidableEq R] (L k : ℕ)

/-- `Π^mark_j`: the projector onto the environments whose register `j` holds a mark of `A` (the
identity on the reference). -/
def markProjAt (j : Fin L) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun q => if isMarkReg (q.2 j) = true then 1 else 0

/-- **The mark count** `𝒦 = ∑_{A-slots j} Π^mark_j` (C37), diagonal on the environment
(`markCount_eq_sum`). -/
def markCount : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun q => (markNum q.2 : ℂ)

/-- The projector `1[𝒦 ≤ K₀]`. -/
def markLow (K₀ : ℕ) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun q => if markNum q.2 ≤ K₀ then 1 else 0

/-- The projector `1[𝒦 > K₀]` (C37, C38: the histories with many marks). -/
def markTail (K₀ : ℕ) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun q => if K₀ < markNum q.2 then 1 else 0

theorem markCount_eq_sum : markCount R L k = ∑ j, markProjAt R L k j := by
  ext q q'
  rw [markCount, Matrix.diagonal_apply, Matrix.sum_apply]
  by_cases h : q = q'
  · subst h
    simp only [↓reduceIte, markProjAt, Matrix.diagonal_apply, LCMarksAux.markNum_eq_sum_ite,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [markProjAt, h]

theorem markLow_add_markTail (K₀ : ℕ) : markLow R L k K₀ + markTail R L k K₀ = 1 := by
  rw [markLow, markTail, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext q
  by_cases h : K₀ < markNum q.2
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

variable [Fintype R]

theorem markLow_mul_self (K₀ : ℕ) : markLow R L k K₀ * markLow R L k K₀ = markLow R L k K₀ := by
  rw [markLow, Matrix.diagonal_mul_diagonal]
  congr 1
  funext q
  split_ifs <;> simp

theorem markTail_mul_self (K₀ : ℕ) :
    markTail R L k K₀ * markTail R L k K₀ = markTail R L k K₀ := by
  rw [markTail, Matrix.diagonal_mul_diagonal]
  congr 1
  funext q
  split_ifs <;> simp

theorem markLow_mul_markTail (K₀ : ℕ) : markLow R L k K₀ * markTail R L k K₀ = 0 := by
  rw [markLow, markTail, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext q
  split_ifs with h1 h2 <;> first | omega | simp

theorem markLow_isHermitian (K₀ : ℕ) : (markLow R L k K₀).IsHermitian := by
  show (markLow R L k K₀)ᴴ = markLow R L k K₀
  rw [markLow, Matrix.diagonal_conjTranspose]
  congr 1
  funext q
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem markTail_isHermitian (K₀ : ℕ) : (markTail R L k K₀).IsHermitian := by
  show (markTail R L k K₀)ᴴ = markTail R L k K₀
  rw [markTail, Matrix.diagonal_conjTranspose]
  congr 1
  funext q
  simp only [Pi.star_apply]
  split_ifs <;> simp

end CountOps

/-! ### The projectors on the purified output -/

section Lifted

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}

namespace LCMarksAux

private theorem lift_diagonal_eq {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [DecidableEq R]
    {k : ℕ} (f : R × TC.Env P.L (Lab2 k ⊕ Lab2 k) → ℂ) :
    lift P (Matrix.diagonal f) =
      Matrix.diagonal (fun ω : OmegaOut P R (Lab2 k) (Lab2 k) => f ω.2) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [lift_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hx : x = x'
  · subst hx
    by_cases hq : q = q' <;> simp [hq]
  · simp [hx]

private theorem commute_outRefOp_lift_diag_env {D : ℕ} {In Out : Type} [Fintype In]
    [DecidableEq In] [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} (O : CMatrix (Out × R))
    (f : TC.Env P.L (Lab2 k ⊕ Lab2 k) → ℂ) :
    Commute (outRefOp P (Lab2 k) (Lab2 k) O)
      (lift P (Matrix.diagonal fun q : R × TC.Env P.L (Lab2 k ⊕ Lab2 k) => f q.2)) := by
  show outRefOp P (Lab2 k) (Lab2 k) O * _ = _ * outRefOp P (Lab2 k) (Lab2 k) O
  rw [lift_diagonal_eq]
  ext ω ω'
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, outRefOp_apply]
  by_cases h : ω.1.2 = ω'.1.2 ∧ ω.2.2 = ω'.2.2
  · rw [if_pos h, h.2, mul_comm]
  · simp [h]

end LCMarksAux

/-- `1[𝒦 ≤ K₀]` on the purified output keeps the configurations with at most `K₀` marks. -/
theorem lift_markLow_mulVec_apply (K₀ : ℕ) (v : OmegaOut P R (Lab2 k) (Lab2 k) → ℂ)
    (ω : OmegaOut P R (Lab2 k) (Lab2 k)) :
    (lift P (markLow R P.L k K₀) *ᵥ v) ω = if markNum ω.2.2 ≤ K₀ then v ω else 0 := by
  rw [markLow, LCMarksAux.lift_diagonal_eq, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- `1[𝒦 > K₀]` on the purified output keeps the configurations with more than `K₀` marks. -/
theorem lift_markTail_mulVec_apply (K₀ : ℕ) (v : OmegaOut P R (Lab2 k) (Lab2 k) → ℂ)
    (ω : OmegaOut P R (Lab2 k) (Lab2 k)) :
    (lift P (markTail R P.L k K₀) *ᵥ v) ω = if K₀ < markNum ω.2.2 then v ω else 0 := by
  rw [markTail, LCMarksAux.lift_diagonal_eq, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- An output-reference test commutes with `1[𝒦 ≤ K₀]` (which acts on the environment only). -/
theorem commute_outRefOp_lift_markLow (O : CMatrix (Out × R)) (K₀ : ℕ) :
    Commute (outRefOp P (Lab2 k) (Lab2 k) O) (lift P (markLow R P.L k K₀)) :=
  LCMarksAux.commute_outRefOp_lift_diag_env P O (fun κ => if markNum κ ≤ K₀ then 1 else 0)

/-- An output-reference test commutes with `1[𝒦 > K₀]`. -/
theorem commute_outRefOp_lift_markTail (O : CMatrix (Out × R)) (K₀ : ℕ) :
    Commute (outRefOp P (Lab2 k) (Lab2 k) O) (lift P (markTail R P.L k K₀)) :=
  LCMarksAux.commute_outRefOp_lift_diag_env P O (fun κ => if K₀ < markNum κ then 1 else 0)

end Lifted

/-! ### The constants `C_K` and `K₀` -/

section Constants

/-- `C_K = ⌈(e - 1) δ⌉ + 2` (C37; FLAG 17: `+1` is not enough). -/
def markCK (δ : ℝ) : ℝ :=
  ((⌈(Real.exp 1 - 1) * δ⌉ : ℤ) : ℝ) + 2

/-- `K₀ = ⌊C_K b⌋`, the cut-off of the mark count (C37, C38). -/
def markK0 (δ b : ℝ) : ℕ :=
  ⌊markCK δ * b⌋₊

theorem markCK_ge (δ : ℝ) : (Real.exp 1 - 1) * δ + 2 ≤ markCK δ := by
  unfold markCK
  linarith [Int.le_ceil ((Real.exp 1 - 1) * δ)]

theorem lt_markK0 (δ b : ℝ) : markCK δ * b - 1 < markK0 δ b := by
  unfold markK0
  linarith [Nat.lt_floor_add_one (markCK δ * b)]

theorem markK0_le {δ b : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) : (markK0 δ b : ℝ) ≤ markCK δ * b := by
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hC : 0 ≤ markCK δ := by linarith [markCK_ge δ, mul_nonneg he hδ]
  exact Nat.floor_le (mul_nonneg hC hb)

end Constants

/-! ### C37: the moment bound and the tail of the mark count -/

section RunBounds

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}
  (S : TC.Sectors k D)

namespace LCMarksAux

private theorem sum_envWeight_kron_one_mulVec {α β R Env : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Fintype R] [DecidableEq R] [Fintype Env] [DecidableEq Env]
    (M : Matrix β α ℂ) (hM : Mᴴ * M = 1) (w : Env → ℝ) (u : α × R × Env → ℂ) :
    ∑ p : β × R × Env, w p.2.2 * ‖((M ⊗ₖ (1 : CMatrix (R × Env))) *ᵥ u) p‖ ^ 2 =
      ∑ q : α × R × Env, w q.2.2 * ‖u q‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right (f := fun p : β × R × Env =>
        w p.2.2 * ‖((M ⊗ₖ (1 : CMatrix (R × Env))) *ᵥ u) p‖ ^ 2),
      Fintype.sum_prod_type_right (f := fun q : α × R × Env => w q.2.2 * ‖u q‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨r, κ⟩ := p
  dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hmul : ∀ x : β, ((M ⊗ₖ (1 : CMatrix (R × Env))) *ᵥ u) (x, (r, κ)) =
      (M *ᵥ fun y => u (y, (r, κ))) x := by
    intro x
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, Prod.mk.injEq]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single κ]
      · simp
      · intro κ' _ hκ'; simp [Ne.symm hκ']
      · intro h; exact absurd (Finset.mem_univ κ) h
    · intro r' _ hr'; simp [Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ r) h
  simp_rw [hmul]
  exact LCHistoryAAux.sum_normSq_mulVec_of_isometry M hM _

private theorem sum_kraus_markProj {D : ℕ} {LA : Type} [Fintype LA] [DecidableEq LA]
    (V : Matrix (Fin D × LA) (Fin D) ℂ) (Q : LA → ℂ) :
    ∑ l : LA, Q l • ((TC.krausOf V l)ᴴ * TC.krausOf V l) =
      Vᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Matrix.diagonal Q) * V := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, TC.krausOf_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply]
  have hRHS : ∀ (d' : Fin D) (l' : LA),
      (∑ d : Fin D, ∑ l : LA, star (V (d, l) x) *
        ((if d = d' then 1 else 0) * Matrix.diagonal Q l l')) * V (d', l') y =
      Q l' * (star (V (d', l') x) * V (d', l') y) := by
    intro d' l'
    rw [Finset.sum_eq_single d']
    · rw [Finset.sum_eq_single l']
      · simp only [↓reduceIte, one_mul, Matrix.diagonal_apply_eq]; ring
      · intro l _ hl; simp [Matrix.diagonal_apply_ne _ hl]
      · intro h; exact absurd (Finset.mem_univ l') h
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ d') h
  simp_rw [hRHS, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem weighted_kraus_le_A {k D : ℕ} (S : TC.Sectors k D) {p τ z : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k)
    (θ : Theta2 k) (hz : 1 ≤ z) (u : Fin D → ℂ) :
    ∑ l : Lab2 k, (if l.isMark = true then z else 1) *
        ∑ x : Fin D, ‖(TC.krausOf (boxA2 S p τ H Y θ) l *ᵥ u) x‖ ^ 2 ≤
      (1 + (z - 1) * p) * ∑ x : Fin D, ‖u x‖ ^ 2 := by
  set VA := boxA2 S p τ H Y θ
  let Q : Lab2 k → ℂ := fun l => if l.isMark = true then (z : ℂ) else 1
  have hQeq : ∀ l : Lab2 k, Q l = 1 + ((z - 1 : ℝ) : ℂ) * (if l.isMark then 1 else 0) := by
    intro l
    simp only [Q]
    cases l.isMark <;> simp
  have hOp : ∑ l : Lab2 k, Q l • ((TC.krausOf VA l)ᴴ * TC.krausOf VA l) =
      1 + (((z - 1) * p : ℝ) : ℂ) • S.pathProj .zero := by
    calc ∑ l : Lab2 k, Q l • ((TC.krausOf VA l)ᴴ * TC.krausOf VA l)
        = (∑ l : Lab2 k, (TC.krausOf VA l)ᴴ * TC.krausOf VA l) +
          ((z - 1 : ℝ) : ℂ) • ∑ l : Lab2 k,
            (if l.isMark then (1 : ℂ) else 0) • ((TC.krausOf VA l)ᴴ * TC.krausOf VA l) := by
          simp_rw [hQeq, add_smul, one_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      _ = 1 + ((z - 1 : ℝ) : ℂ) •
            (VAᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ markProj k) * VA) := by
          rw [boxA2_complete S hp hτ H Y θ, sum_kraus_markProj]
          rfl
      _ = 1 + (((z - 1) * p : ℝ) : ℂ) • S.pathProj .zero := by
          rw [boxA2_markProj S hp.1 hτ H Y θ, smul_smul, ← Complex.ofReal_mul]
  have hLHS : ∑ l : Lab2 k, (if l.isMark = true then z else 1) *
        ∑ x : Fin D, ‖(TC.krausOf VA l *ᵥ u) x‖ ^ 2 =
      (star u ⬝ᵥ ((∑ l : Lab2 k, Q l • ((TC.krausOf VA l)ᴴ * TC.krausOf VA l)) *ᵥ u)).re := by
    have hcomplex : ((∑ l : Lab2 k, (if l.isMark = true then z else 1) *
          ∑ x : Fin D, ‖(TC.krausOf VA l *ᵥ u) x‖ ^ 2 : ℝ) : ℂ) =
        star u ⬝ᵥ ((∑ l : Lab2 k, Q l • ((TC.krausOf VA l)ᴴ * TC.krausOf VA l)) *ᵥ u) := by
      rw [Complex.ofReal_sum, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.ofReal_mul, ← LCPurifiedAux.star_dotProduct_self, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
      congr 1
      simp only [Q]
      split_ifs <;> simp
    rw [← hcomplex, Complex.ofReal_re]
  rw [hLHS, hOp, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.add_re, LCPurifiedAux.star_dotProduct_self,
    Complex.ofReal_re, Complex.re_ofReal_mul]
  have hproj : (star u ⬝ᵥ (S.pathProj .zero *ᵥ u)).re ≤ ∑ x : Fin D, ‖u x‖ ^ 2 := by
    have h1 : star u ⬝ᵥ (S.pathProj .zero *ᵥ u) =
        ((∑ x : Fin D, if S.path x = some .zero then ‖u x‖ ^ 2 else 0 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, TC.Sectors.pathProj_apply,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · by_cases hx : S.path x = some .zero
        · simp [hx, Complex.conj_mul']
        · simp [hx]
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [h1, Complex.ofReal_re]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hzp : 0 ≤ (z - 1) * p := mul_nonneg (by linarith) hp.1
  nlinarith

private theorem weighted_kraus_eq_B {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k)
    (u : Fin D → ℂ) :
    ∑ l : Lab2 k, ∑ x : Fin D, ‖(TC.krausOf (boxB2 S θ) l *ᵥ u) x‖ ^ 2 =
      ∑ x : Fin D, ‖u x‖ ^ 2 := by
  set VB := boxB2 S θ
  have hcomplex : ((∑ l : Lab2 k, ∑ x : Fin D, ‖(TC.krausOf VB l *ᵥ u) x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x : Fin D, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← LCPurifiedAux.star_dotProduct_self]
    calc ∑ l : Lab2 k, ((∑ x : Fin D, ‖(TC.krausOf VB l *ᵥ u) x‖ ^ 2 : ℝ) : ℂ)
        = ∑ l : Lab2 k, star (TC.krausOf VB l *ᵥ u) ⬝ᵥ (TC.krausOf VB l *ᵥ u) :=
          Finset.sum_congr rfl fun l _ => (LCPurifiedAux.star_dotProduct_self _).symm
      _ = ∑ l : Lab2 k, star u ⬝ᵥ (((TC.krausOf VB l)ᴴ * TC.krausOf VB l) *ᵥ u) :=
          Finset.sum_congr rfl fun l _ => by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ ((∑ l : Lab2 k, (TC.krausOf VB l)ᴴ * TC.krausOf VB l) *ᵥ u) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = star u ⬝ᵥ u := by rw [boxB2_complete S θ, Matrix.one_mulVec]
  exact_mod_cast hcomplex

private theorem sum_env_some_eq {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (j : Fin L) (g : TC.Env L Lab → ℝ) (hg : ∀ κ, κ j = none → g κ = 0) :
    ∑ κ : TC.Env L Lab, g κ =
      ∑ κ₀ ∈ Finset.univ.filter (fun κ₀ : TC.Env L Lab => κ₀ j = none),
        ∑ l : Lab, g (Function.update κ₀ j (some l)) := by
  let S : Finset (TC.Env L Lab) := Finset.univ.filter (fun κ₀ : TC.Env L Lab => κ₀ j = none)
  let f : TC.Env L Lab × Lab → TC.Env L Lab := fun p => Function.update p.1 j (some p.2)
  rw [← Finset.sum_product']
  have hinj : Set.InjOn f (↑(S ×ˢ (Finset.univ : Finset Lab))) := by
    intro p₁ h₁ p₂ h₂ heq
    obtain ⟨κ₁, l₁⟩ := p₁
    obtain ⟨κ₂, l₂⟩ := p₂
    have h₁' : κ₁ j = none := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
    have h₂' : κ₂ j = none := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
    have hl : l₁ = l₂ := by
      have := congrFun heq j
      simpa [f] using this
    have hκ : κ₁ = κ₂ := by
      funext i
      by_cases hi : i = j
      · subst hi; rw [h₁', h₂']
      · have := congrFun heq i
        simpa [f, Function.update_of_ne hi] using this
    exact Prod.ext hκ hl
  rw [← Finset.sum_image (f := g) (g := f) hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun κ _ hnot => ?_
  cases hkj : κ j with
  | none => exact hg κ hkj
  | some l =>
    exfalso
    apply hnot
    refine Finset.mem_image.mpr ⟨(Function.update κ j none, l), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Finset.mem_univ _⟩
    · funext i
      by_cases hi : i = j
      · subst hi; simp [f, hkj]
      · simp [f, Function.update_of_ne hi]

private theorem slotOp_mgf_step {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R]
    [DecidableEq R] {k : ℕ} (S : TC.Sectors k D) {p τ z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k) (hz : 1 ≤ z)
    (j : Fin P.L) (v : Omega P R (Lab2 k) (Lab2 k) → ℂ)
    (hblank : ∀ ω : Omega P R (Lab2 k) (Lab2 k), ω.2.2 j ≠ none → v ω = 0) :
    ∑ ω, z ^ markNum ω.2.2 *
        ‖(slotOp P R (boxA2 S p τ H Y θ) (boxB2 S θ) j *ᵥ v) ω‖ ^ 2 ≤
      (if P.pattern j = false then 1 + (z - 1) * p else 1) *
        ∑ ω, z ^ markNum ω.2.2 * ‖v ω‖ ^ 2 := by
  set VA := boxA2 S p τ H Y θ
  set VB := boxB2 S θ
  let T : Finset (TC.Env P.L (Lab2 k ⊕ Lab2 k)) := Finset.univ.filter fun κ => κ j = none
  have hz0 : 0 ≤ z := by linarith
  have hLHS : ∑ ω, z ^ markNum ω.2.2 * ‖(slotOp P R VA VB j *ᵥ v) ω‖ ^ 2 =
      ∑ m : P.Mem, ∑ r : R, ∑ κ₀ ∈ T, z ^ markNum κ₀ *
        ∑ l : Lab2 k ⊕ Lab2 k, (if isMarkReg (some l) = true then z else 1) *
          ∑ x : Fin D, ‖(P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l *ᵥ
            fun y => v ((y, m), r, κ₀)) x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin D) (α₂ := P.Mem)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    trans ∑ r : R, ∑ κ : TC.Env P.L (Lab2 k ⊕ Lab2 k), ∑ x : Fin D,
        z ^ markNum κ * ‖(slotOp P R VA VB j *ᵥ v) ((x, m), r, κ)‖ ^ 2
    · have hsp : ∀ x : Fin D,
          ∑ y : R × TC.Env P.L (Lab2 k ⊕ Lab2 k), z ^ markNum y.2 *
            ‖(slotOp P R VA VB j *ᵥ v) ((x, m), y)‖ ^ 2 =
          ∑ r : R, ∑ κ : TC.Env P.L (Lab2 k ⊕ Lab2 k), z ^ markNum κ *
            ‖(slotOp P R VA VB j *ᵥ v) ((x, m), r, κ)‖ ^ 2 :=
        fun x => Fintype.sum_prod_type _
      simp_rw [hsp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_env_some_eq j (fun κ => ∑ x : Fin D, z ^ markNum κ *
          ‖(slotOp P R VA VB j *ᵥ v) ((x, m), r, κ)‖ ^ 2)
        (fun κ hκ => Finset.sum_eq_zero fun x _ => by
          rw [slotOp_mulVec_apply, hκ]; simp)]
      refine Finset.sum_congr rfl fun κ₀ hκ₀ => ?_
      have hκ₀n : κ₀ j = none := (Finset.mem_filter.mp hκ₀).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [markNum_update_of_eq_none hκ₀n (some l), pow_add, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hupd : Function.update (Function.update κ₀ j (some l)) j none = κ₀ := by
        rw [Function.update_idem]
        exact Function.update_eq_self_iff.mpr hκ₀n.symm
      have hvec : (slotOp P R VA VB j *ᵥ v) ((x, m), r, Function.update κ₀ j (some l)) =
          (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l *ᵥ fun y => v ((y, m), r, κ₀)) x := by
        rw [slotOp_mulVec_apply, Function.update_self, Option.elim_some, hupd]
        rfl
      rw [hvec]
      have hpow : z ^ (if isMarkReg (some l) = true then 1 else 0) =
          if isMarkReg (some l) = true then z else 1 := by
        split_ifs <;> simp
      rw [hpow, mul_assoc]
  have hRHS : ∑ ω, z ^ markNum ω.2.2 * ‖v ω‖ ^ 2 =
      ∑ m : P.Mem, ∑ r : R, ∑ κ₀ ∈ T, z ^ markNum κ₀ *
        ∑ x : Fin D, ‖v ((x, m), r, κ₀)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin D) (α₂ := P.Mem)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    trans ∑ r : R, ∑ κ : TC.Env P.L (Lab2 k ⊕ Lab2 k), ∑ x : Fin D,
        z ^ markNum κ * ‖v ((x, m), r, κ)‖ ^ 2
    · have hsp : ∀ x : Fin D,
          ∑ y : R × TC.Env P.L (Lab2 k ⊕ Lab2 k), z ^ markNum y.2 *
            ‖v ((x, m), y)‖ ^ 2 =
          ∑ r : R, ∑ κ : TC.Env P.L (Lab2 k ⊕ Lab2 k), z ^ markNum κ *
            ‖v ((x, m), r, κ)‖ ^ 2 :=
        fun x => Fintype.sum_prod_type _
      simp_rw [hsp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    refine Finset.sum_congr rfl fun r _ => ?_
    calc ∑ κ : TC.Env P.L (Lab2 k ⊕ Lab2 k), ∑ x : Fin D, z ^ markNum κ * ‖v ((x, m), r, κ)‖ ^ 2
        = ∑ κ₀ ∈ T, ∑ x : Fin D, z ^ markNum κ₀ * ‖v ((x, m), r, κ₀)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun κ _ hnot => ?_
          have hne : κ j ≠ none := by
            intro h
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Finset.sum_eq_zero fun x _ => by
            rw [hblank ((x, m), r, κ) hne]; simp
      _ = ∑ κ₀ ∈ T, z ^ markNum κ₀ * ∑ x : Fin D, ‖v ((x, m), r, κ₀)‖ ^ 2 :=
          Finset.sum_congr rfl fun κ₀ _ => (Finset.mul_sum _ _ _).symm
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun κ₀ _ => ?_
  rw [← mul_assoc, mul_comm _ (z ^ markNum κ₀), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 _)
  cases hpat : P.pattern j with
  | false =>
    simp only [↓reduceIte, TC.Protocol.slotKraus, hpat, Fintype.sum_sum_type,
      TC.Protocol.boxKraus_false_inl, TC.Protocol.boxKraus_false_inr, Matrix.zero_mulVec,
      Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero,
      isMarkReg]
    exact weighted_kraus_le_A S hp hτ H Y θ hz _
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, one_mul, TC.Protocol.slotKraus, hpat,
      Fintype.sum_sum_type, TC.Protocol.boxKraus_true_inl, TC.Protocol.boxKraus_true_inr,
      Matrix.zero_mulVec, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
      mul_zero, zero_add, isMarkReg, Bool.false_eq_true]
    exact le_of_eq (weighted_kraus_eq_B S θ _)

end LCMarksAux

/-- **C37, the operator moment bound** (LC C37; master X4, P34): for every input `ψ`, every
bias `τ ∈ [-1, 1]`, all `H, Y, θ` and every `z ≥ 1`, the purified output `v` of the regime-2
boxes satisfies `Re ⟨v, z^𝒦 v⟩ ≤ (1 + (z-1) p)^m ‖v‖²`, `m` the number of `A`-slots. -/
theorem markCount_mgf {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) {z : ℝ} (hz : 1 ≤ z) (ψ : In × R → ℂ) :
    ∑ ω, z ^ markNum ω.2.2 * ‖final P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ ω‖ ^ 2 ≤
      (1 + (z - 1) * p) ^ P.countA *
        ∑ ω, ‖final P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ ω‖ ^ 2 := by
  set VA := boxA2 S p τ H Y θ
  set VB := boxB2 S θ
  have hA : VAᴴ * VA = 1 := boxA2_iso S hp hτ H Y θ
  have hB : VBᴴ * VB = 1 := boxB2_iso S θ
  have hbase_nn : 0 ≤ 1 + (z - 1) * p := by nlinarith [hp.1]
  let cA : ℕ → ℕ := fun t => (Finset.univ.filter fun j : Fin P.L =>
    (j : ℕ) < t ∧ P.pattern j = false).card
  have hstep_cA : ∀ {t : ℕ} (ht : t < P.L),
      cA (t + 1) = cA t + if P.pattern ⟨t, ht⟩ = false then 1 else 0 := by
    intro t ht
    let j₀ : Fin P.L := ⟨t, ht⟩
    have heq : (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t + 1 ∧ P.pattern j = false) =
        if P.pattern j₀ = false then
          insert j₀ (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t ∧ P.pattern j = false)
        else Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t ∧ P.pattern j = false := by
      split_ifs with hpat
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hpj⟩
          by_cases he : j = j₀
          · exact Or.inl he
          · refine Or.inr ⟨?_, hpj⟩
            have : (j : ℕ) ≠ t := fun h => he (Fin.ext h)
            omega
        · rintro (rfl | ⟨hj, hpj⟩)
          · exact ⟨Nat.lt_succ_self t, hpat⟩
          · exact ⟨Nat.lt_succ_of_lt hj, hpj⟩
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hpj⟩
          refine ⟨?_, hpj⟩
          by_contra hnot
          have he : j = j₀ := Fin.ext (by change (j : ℕ) = t; omega)
          exact hpat (he ▸ hpj)
        · rintro ⟨hj, hpj⟩
          exact ⟨Nat.lt_succ_of_lt hj, hpj⟩
    change (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t + 1 ∧ P.pattern j = false).card = _
    rw [heq]
    split_ifs with hpat
    · rw [Finset.card_insert_of_notMem]
      simp [j₀]
    · simp [cA]
  have hind : ∀ t : ℕ,
      ∑ ω, z ^ markNum ω.2.2 * ‖history P VA VB ψ t ω‖ ^ 2 ≤
        (1 + (z - 1) * p) ^ cA t * ∑ x, ‖ψ x‖ ^ 2 := by
    intro t
    induction t with
    | zero =>
      have hc0 : cA 0 = 0 := by simp [cA]
      rw [hc0, pow_zero, one_mul]
      have heq : ∑ ω, z ^ markNum ω.2.2 * ‖history P VA VB ψ 0 ω‖ ^ 2 =
          ∑ ω, ‖history P VA VB ψ 0 ω‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hκ : ω.2.2 = TC.Env.blank
        · rw [hκ, markNum_blank, pow_zero, one_mul]
        · simp [history_zero, initVec, hκ]
      rw [heq]
      have hinner := history_inner P VA VB hA hB ψ ψ 0
      rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at hinner
      exact le_of_eq (by exact_mod_cast hinner)
    | succ t ih =>
      by_cases ht : t < P.L
      · rw [history_succ P VA VB ψ ht]
        have hmid : ∑ ω, z ^ markNum ω.2.2 *
              ‖(midOp P R (Lab2 k) (Lab2 k) ⟨t, ht⟩ *ᵥ
                (slotOp P R VA VB ⟨t, ht⟩ *ᵥ history P VA VB ψ t)) ω‖ ^ 2 =
            ∑ ω, z ^ markNum ω.2.2 *
              ‖(slotOp P R VA VB ⟨t, ht⟩ *ᵥ history P VA VB ψ t) ω‖ ^ 2 :=
          LCMarksAux.sum_envWeight_kron_one_mulVec (P.mid ⟨t, ht⟩) (P.mid_isometry ⟨t, ht⟩)
            (fun κ => z ^ markNum κ) _
        rw [hmid]
        have hstep := LCMarksAux.slotOp_mgf_step P S hp hτ H Y θ hz ⟨t, ht⟩
          (history P VA VB ψ t) (fun ω hω => history_blank P VA VB ψ le_rfl hω)
        have hfac_nn : 0 ≤ (if P.pattern ⟨t, ht⟩ = false then 1 + (z - 1) * p else 1) := by
          split_ifs <;> linarith
        refine hstep.trans ((mul_le_mul_of_nonneg_left ih hfac_nn).trans ?_)
        rw [hstep_cA ht, pow_add, ← mul_assoc]
        refine le_of_eq ?_
        split_ifs <;> simp [mul_comm, mul_assoc]
      · have hge : P.L ≤ t := not_lt.mp ht
        have hce : cA (t + 1) = cA t := by
          simp only [cA]
          congr 1
          refine Finset.filter_congr fun j _ => ?_
          have := j.isLt
          constructor <;> rintro ⟨_, hpj⟩ <;> exact ⟨by omega, hpj⟩
        rw [history_succ_of_le P VA VB ψ hge, hce]
        exact ih
  have hcL : cA P.L = P.countA := by
    simp only [cA, TC.Protocol.countA, TC.Protocol.slots]
    congr 1
    refine Finset.filter_congr fun j _ => by simp [j.isLt]
  have hpost : ∑ ω, z ^ markNum ω.2.2 * ‖final P VA VB ψ ω‖ ^ 2 =
      ∑ ω, z ^ markNum ω.2.2 * ‖history P VA VB ψ P.L ω‖ ^ 2 :=
    LCMarksAux.sum_envWeight_kron_one_mulVec P.post P.post_iso (fun κ => z ^ markNum κ) _
  rw [hpost, final_norm P VA VB hA hB ψ, ← hcL]
  exact hind P.L

/-- **C37, the tail of the mark count**: with `C_K = ⌈(e-1)δ⌉ + 2` and `K₀ = ⌊C_K b⌋`,
`‖1[𝒦 > K₀] v‖² ≤ e^{-b} ‖v‖²` for `b ≥ 1` and `m p ≤ δ b` (C33), for every input, every
`τ ∈ [-1, 1]` and all `H, Y, θ`. -/
theorem markCount_tail {p τ δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k) (hb : 1 ≤ b)
    (hmp : (P.countA : ℝ) * p ≤ δ * b) (ψ : In × R → ℂ) :
    ∑ ω, ‖(lift P (markTail R P.L k (markK0 δ b)) *ᵥ
        final P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ) ω‖ ^ 2 ≤
      Real.exp (-b) * ∑ ω, ‖final P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ ω‖ ^ 2 := by
  set v := final P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ
  set K₀ := markK0 δ b
  have hmarkov : ∑ ω, ‖(lift P (markTail R P.L k K₀) *ᵥ v) ω‖ ^ 2 ≤
      Real.exp (-(K₀ : ℝ)) * ∑ ω, (Real.exp 1) ^ markNum ω.2.2 * ‖v ω‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [lift_markTail_mulVec_apply]
    have hexp_eq : Real.exp (-(K₀ : ℝ)) * (Real.exp 1) ^ markNum ω.2.2 =
        Real.exp ((markNum ω.2.2 : ℝ) - K₀) := by
      rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc, hexp_eq]
    split_ifs with hlt
    · have hnn : 0 ≤ (markNum ω.2.2 : ℝ) - K₀ := by
        have : (K₀ : ℝ) < (markNum ω.2.2 : ℝ) := by exact_mod_cast hlt
        linarith
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp hnn)
    · simp only [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hmgf := markCount_mgf P S hp hτ H Y θ (Real.one_le_exp zero_le_one) ψ
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hbase_nn : 0 ≤ 1 + (Real.exp 1 - 1) * p := by nlinarith [hp.1]
  have hpow : (1 + (Real.exp 1 - 1) * p) ^ P.countA ≤
      Real.exp ((P.countA : ℝ) * ((Real.exp 1 - 1) * p)) := by
    calc (1 + (Real.exp 1 - 1) * p) ^ P.countA
        ≤ (Real.exp ((Real.exp 1 - 1) * p)) ^ P.countA :=
          pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp ((Real.exp 1 - 1) * p)]) _
      _ = Real.exp ((P.countA : ℝ) * ((Real.exp 1 - 1) * p)) := (Real.exp_nat_mul _ _).symm
  have hcoef : Real.exp (-(K₀ : ℝ)) * (1 + (Real.exp 1 - 1) * p) ^ P.countA ≤ Real.exp (-b) := by
    calc Real.exp (-(K₀ : ℝ)) * (1 + (Real.exp 1 - 1) * p) ^ P.countA
        ≤ Real.exp (-(K₀ : ℝ)) * Real.exp ((P.countA : ℝ) * ((Real.exp 1 - 1) * p)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
      _ = Real.exp (-(K₀ : ℝ) + (Real.exp 1 - 1) * ((P.countA : ℝ) * p)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-b) := by
          apply Real.exp_le_exp.mpr
          have h1 : (Real.exp 1 - 1) * ((P.countA : ℝ) * p) ≤ (Real.exp 1 - 1) * (δ * b) :=
            mul_le_mul_of_nonneg_left hmp he1
          have h2 : markCK δ * b - 1 < (K₀ : ℝ) := lt_markK0 δ b
          have h3 : ((Real.exp 1 - 1) * δ + 2) * b ≤ markCK δ * b :=
            mul_le_mul_of_nonneg_right (markCK_ge δ) (by linarith)
          linarith
  calc ∑ ω, ‖(lift P (markTail R P.L k K₀) *ᵥ v) ω‖ ^ 2
      ≤ Real.exp (-(K₀ : ℝ)) * ∑ ω, (Real.exp 1) ^ markNum ω.2.2 * ‖v ω‖ ^ 2 := hmarkov
    _ ≤ Real.exp (-(K₀ : ℝ)) * ((1 + (Real.exp 1 - 1) * p) ^ P.countA * ∑ ω, ‖v ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = (Real.exp (-(K₀ : ℝ)) * (1 + (Real.exp 1 - 1) * p) ^ P.countA) * ∑ ω, ‖v ω‖ ^ 2 := by
        ring
    _ ≤ Real.exp (-b) * ∑ ω, ‖v ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **C37, two-list form** (master plan 3.3): box `A` has at most `HP.m` slots and the mark
probability is `p = HP.p = δ/(βb)`; then `‖1[𝒦 > K₀] v‖² ≤ e^{-b} ‖v‖²` with
`K₀ = markK0 cs.δ HP.b`. -/
theorem markCount_tail_high {cs : TC.HighConsts} (HP : TC.HighParams cs k) {mB : ℕ}
    (hc : P.CountLE HP.m mB) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k)
    (θ : Theta2 k) (ψ : In × R → ℂ) :
    ∑ ω, ‖(lift P (markTail R P.L k (markK0 cs.δ HP.b)) *ᵥ
        final P (boxA2 S HP.p τ H Y θ) (boxB2 S θ) ψ) ω‖ ^ 2 ≤
      Real.exp (-HP.b) * ∑ ω, ‖final P (boxA2 S HP.p τ H Y θ) (boxB2 S θ) ψ ω‖ ^ 2 := by
  have h1 : (P.countA : ℝ) ≤ HP.m := by exact_mod_cast hc.countA_le
  have h2 : (P.countA : ℝ) * HP.p ≤ cs.δ * HP.b :=
    (mul_le_mul_of_nonneg_right h1 HP.p_pos.le).trans
      (HP.mp_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) cs.δ_pos.le))
  exact markCount_tail P S (highP_mem_Icc HP) hτ H Y θ HP.one_le_b h2 ψ

end RunBounds

/-! ### The mark test of order `first` (C36(c)) -/

section MarkTest

variable {k D : ℕ} (S : TC.Sectors k D)

/-- The rotation `W` on path `⊥`: `∑_h |⊥, h⟩⟨⊥, h| ⊗ W_h` on the target (zero off path `⊥` and
on the unused levels). -/
def markRot (θ : Theta2 k) : CMatrix (Fin D) :=
  ∑ h : Fin 2, S.coreOp (Matrix.single TC.Path.bot TC.Path.bot 1) (Matrix.single h h 1)
    (gate2 θ.W h)

/-- **The correction of the mark test** (D7, C36(c): "`C_first` undoes `W` on `⊥`"):
`C = Π^C_0 ⊗ (∑_h |⊥, h⟩⟨⊥, h| ⊗ W_h + (1 - Π_⊥)) + Π^C_1 ⊗ 1` on control ⊗ target, the identity
on the reference.  It is the `⊥` block of D7's `C_first`; `Cᴴ` undoes the rotation `W_{h̃}` of a
mark. -/
def markCorr (θ : Theta2 k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (markRot S θ + (1 - S.pathProj TC.Path.bot)) +
      (Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
    (1 : CMatrix (Ref k))

/-- The core `Π_⊥ Σ Hᵀ_R Y_F` of the mark test on output ⊗ reference: `Π_⊥ Z_h Y_F` on the
target (both controls), `Hᵀ` on the data reference `R` and `Z` on the qubit reference `h'`. -/
def markCore (H Y : PIdx k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ (S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y))) ⊗ₖ
    ((1 : CMatrix (Fin 2)) ⊗ₖ ((pauli H)ᵀ ⊗ₖ (!![1, 0; 0, -1] : CMatrix (Fin 2))))

/-- **The mark observable** `O_{H,Y} = C Π_⊥ Σ Hᵀ_R Y_F Cᴴ` (C36(c)) on output ⊗ reference. -/
def markObs (H Y : PIdx k) (θ : Theta2 k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  markCorr S θ * markCore S H Y * (markCorr S θ)ᴴ

namespace LCMarksAux

private theorem pauliZ_conjTranspose :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem pauliZ_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem conjTranspose_markRot {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k) :
    (markRot S θ)ᴴ =
      ∑ h : Fin 2, S.coreOp (Matrix.single TC.Path.bot TC.Path.bot 1) (Matrix.single h h 1)
        (gate2 θ.W h)ᴴ := by
  rw [markRot, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [S.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one]

private theorem conjTranspose_markRot_mul_self {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k) :
    (markRot S θ)ᴴ * markRot S θ = S.pathProj TC.Path.bot := by
  rw [conjTranspose_markRot, markRot, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc ∑ h : Fin 2, ∑ h' : Fin 2,
        S.coreOp (Matrix.single TC.Path.bot TC.Path.bot 1) (Matrix.single h h 1) (gate2 θ.W h)ᴴ *
        S.coreOp (Matrix.single TC.Path.bot TC.Path.bot 1) (Matrix.single h' h' 1) (gate2 θ.W h')
      = ∑ h : Fin 2,
          S.coreOp (Matrix.single TC.Path.bot TC.Path.bot 1) (Matrix.single h h 1) 1 := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_eq_single h]
        · rw [S.coreOp_mul_coreOp, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
            mul_one, conjTranspose_gate2_mul]
        · intro h' _ hh'
          rw [S.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hh'.symm,
            S.coreOp_zero_mid]
        · intro hm; exact absurd (Finset.mem_univ h) hm
    _ = S.pathProj TC.Path.bot := by
        rw [Fin.sum_univ_two, ← S.coreOp_add_mid]
        have h1 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) +
            Matrix.single (1 : Fin 2) 1 (1 : ℂ) : CMatrix (Fin 2)) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [h1, TC.Sectors.pathProj]

private theorem markRot_mul_pathProj {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k) :
    markRot S θ * S.pathProj TC.Path.bot = markRot S θ := by
  rw [markRot, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, mul_one,
    Matrix.mul_one]

private theorem pathProj_mul_markRot {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k) :
    S.pathProj TC.Path.bot * markRot S θ = markRot S θ := by
  rw [markRot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_same, one_mul, one_mul,
    Matrix.one_mul]

private theorem markRot_block_unitary {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k) :
    (markRot S θ + (1 - S.pathProj TC.Path.bot))ᴴ *
      (markRot S θ + (1 - S.pathProj TC.Path.bot)) = 1 := by
  set P := S.pathProj TC.Path.bot
  set W := markRot S θ
  have hPW : P * W = W := pathProj_mul_markRot S θ
  have hWP : W * P = W := markRot_mul_pathProj S θ
  have hP1 : Pᴴ = P := S.conjTranspose_pathProj TC.Path.bot
  have hPP : P * P = P := S.pathProj_mul_pathProj_self TC.Path.bot
  have h1P_W : (1 - P) * W = 0 := by rw [sub_mul, one_mul, hPW, sub_self]
  have hWh_1P : Wᴴ * (1 - P) = 0 := by
    have := congrArg Matrix.conjTranspose h1P_W
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1,
      Matrix.conjTranspose_zero] at this
  have h1P_sq : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1,
    add_mul, mul_add, mul_add, conjTranspose_markRot_mul_self, hWh_1P, h1P_W, h1P_sq,
    add_zero, zero_add, add_sub_cancel]

private theorem markCore_mul_self {k D : ℕ} (S : TC.Sectors k D) (H Y : PIdx k) :
    markCore S H Y * markCore S H Y =
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k)) := by
  have htarget : (S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y)) *
      (S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y)) = S.pathProj TC.Path.bot := by
    have hZP : S.Zh * S.pathProj TC.Path.bot = S.pathProj TC.Path.bot * S.Zh :=
      S.commute_Zh_pathProj TC.Path.bot
    have hYP : S.dataOp (pauli Y) * S.pathProj TC.Path.bot =
        S.pathProj TC.Path.bot * S.dataOp (pauli Y) :=
      S.commute_dataOp_pathProj (pauli Y) TC.Path.bot
    have hZY : S.dataOp (pauli Y) * S.Zh = S.Zh * S.dataOp (pauli Y) :=
      (S.commute_qubitOp_dataOp _ (pauli Y)).symm
    calc (S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y)) *
          (S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y))
        = S.pathProj TC.Path.bot * S.Zh * (S.dataOp (pauli Y) * S.pathProj TC.Path.bot) *
            S.Zh * S.dataOp (pauli Y) := by simp only [Matrix.mul_assoc]
      _ = S.pathProj TC.Path.bot * (S.Zh * S.pathProj TC.Path.bot) *
            (S.dataOp (pauli Y) * S.Zh) * S.dataOp (pauli Y) := by
          rw [hYP]; simp only [Matrix.mul_assoc]
      _ = (S.pathProj TC.Path.bot * S.pathProj TC.Path.bot) * (S.Zh * S.Zh) *
            (S.dataOp (pauli Y) * S.dataOp (pauli Y)) := by
          rw [hZP, hZY]; simp only [Matrix.mul_assoc]
      _ = S.pathProj TC.Path.bot := by
          rw [S.pathProj_mul_pathProj_self, S.Zh_mul_Zh, S.dataOp_mul_dataOp, pauli_mul_self,
            S.dataOp_one, Matrix.mul_one, Matrix.mul_one]
  simp only [markCore, ← Matrix.mul_kronecker_mul, Matrix.one_mul, htarget,
    pauli_transpose_mul_self, pauliZ_mul_self, Matrix.one_kronecker_one]

private theorem sum_normSq_unitary_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {U : CMatrix α} (hU : U ∈ Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 :=
  LCHistoryAAux.sum_normSq_mulVec_of_isometry U
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU) v

end LCMarksAux

theorem markCorr_mem_unitaryGroup (θ : Theta2 k) :
    markCorr S θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  set U₀ : CMatrix (Fin D) := markRot S θ + (1 - S.pathProj TC.Path.bot)
  have hU₀ : U₀ᴴ * U₀ = 1 := LCMarksAux.markRot_block_unitary S θ
  have h01 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) *
      (Matrix.single (1 : Fin 2) 1 (1 : ℂ) : CMatrix (Fin 2)) = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℂ) 0 0 1 (by decide) (1 : ℂ)
  have h10 : (Matrix.single (1 : Fin 2) 1 (1 : ℂ) : CMatrix (Fin 2)) *
      (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℂ) 1 1 0 (by decide) (1 : ℂ)
  have hsum : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) +
      (Matrix.single (1 : Fin 2) 1 (1 : ℂ) : CMatrix (Fin 2)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  change (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ U₀ +
      (Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
    (1 : CMatrix (Ref k)))ᴴ *
    (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ U₀ +
      (Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
    (1 : CMatrix (Ref k))) = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_one, Matrix.conjTranspose_one,
    add_mul, mul_add, mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same, h01, h10, mul_one,
    hU₀, Matrix.one_mul, Matrix.one_mul, Matrix.zero_kronecker, Matrix.zero_kronecker,
    add_zero, zero_add, ← Matrix.add_kronecker, hsum, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

theorem markCore_isHermitian (H Y : PIdx k) : (markCore S H Y).IsHermitian := by
  show (markCore S H Y)ᴴ = markCore S H Y
  have htarget : (S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y))ᴴ =
      S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, S.conjTranspose_dataOp,
      (pauli_isHermitian Y).eq, S.conjTranspose_Zh, S.conjTranspose_pathProj]
    calc S.dataOp (pauli Y) * (S.Zh * S.pathProj TC.Path.bot)
        = (S.dataOp (pauli Y) * S.pathProj TC.Path.bot) * S.Zh := by
          rw [S.commute_Zh_pathProj TC.Path.bot, ← Matrix.mul_assoc]
      _ = S.pathProj TC.Path.bot * (S.dataOp (pauli Y) * S.Zh) := by
          rw [S.commute_dataOp_pathProj (pauli Y) TC.Path.bot, Matrix.mul_assoc]
      _ = S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y) := by
          rw [TC.Sectors.Zh, (S.commute_qubitOp_dataOp _ (pauli Y)).symm, ← TC.Sectors.Zh,
            ← Matrix.mul_assoc]
  simp only [markCore, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, htarget,
    (pauli_transpose_isHermitian H).eq, LCMarksAux.pauliZ_conjTranspose]

theorem markObs_isHermitian (H Y : PIdx k) (θ : Theta2 k) : (markObs S H Y θ).IsHermitian := by
  show (markObs S H Y θ)ᴴ = markObs S H Y θ
  simp only [markObs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (markCore_isHermitian S H Y).eq, Matrix.mul_assoc]

/-- `‖O_{H,Y}‖ ≤ 1` (LApp [H3](3)). -/
theorem norm_markObs_le (H Y : PIdx k) (θ : Theta2 k) : ‖markObs S H Y θ‖ ≤ 1 := by
  have hsq_eq : ∀ (x : EuclideanSpace ℂ ((Fin 2 × Fin D) × Ref k)),
      ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hC := markCorr_mem_unitaryGroup S θ
  have hCh : (markCorr S θ)ᴴ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ :=
    Unitary.star_mem hC
  let u : (Fin 2 × Fin D) × Ref k → ℂ := (markCorr S θ)ᴴ *ᵥ v
  have hnorm_obs : ∑ i, ‖(markObs S H Y θ *ᵥ v) i‖ ^ 2 =
      ∑ i, ‖(markCore S H Y *ᵥ u) i‖ ^ 2 := by
    have heq : markObs S H Y θ *ᵥ v = markCorr S θ *ᵥ (markCore S H Y *ᵥ u) := by
      simp only [markObs, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq, LCMarksAux.sum_normSq_unitary_mulVec hC]
  have hnorm_core : ∑ i, ‖(markCore S H Y *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := by
    have hkey : star (markCore S H Y *ᵥ u) ⬝ᵥ (markCore S H Y *ᵥ u) =
        star u ⬝ᵥ ((((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ
          (1 : CMatrix (Ref k))) *ᵥ u) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        (markCore_isHermitian S H Y).eq, LCMarksAux.markCore_mul_self]
    have hdiag : star u ⬝ᵥ ((((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ
          (1 : CMatrix (Ref k))) *ᵥ u) =
        ((∑ i : (Fin 2 × Fin D) × Ref k,
          if S.path i.1.2 = some TC.Path.bot then ‖u i‖ ^ 2 else 0 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ⟨⟨c, d⟩, r⟩ _ => ?_
      rw [Finset.sum_eq_single ((c, d), r)]
      · simp only [Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, one_mul, mul_one,
          TC.Sectors.pathProj_apply, true_and]
        split_ifs
        · simp [Complex.conj_mul']
        · simp
      · rintro ⟨⟨c', d'⟩, r'⟩ _ hne
        simp only [Matrix.kronecker_apply, Matrix.one_apply, TC.Sectors.pathProj_apply]
        by_cases hc : c = c'
        · by_cases hd : d = d'
          · by_cases hr : r = r'
            · exfalso; exact hne (by subst hc hd hr; rfl)
            · simp [hr]
          · simp [hd]
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [LCPurifiedAux.star_dotProduct_self, hdiag] at hkey
    have hre : ∑ i, ‖(markCore S H Y *ᵥ u) i‖ ^ 2 =
        ∑ i : (Fin 2 × Fin D) × Ref k,
          if S.path i.1.2 = some TC.Path.bot then ‖u i‖ ^ 2 else 0 := by
      exact_mod_cast hkey
    rw [hre]
    exact Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have hnorm_u : ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
    LCMarksAux.sum_normSq_unitary_mulVec hCh v
  have hsq : ‖(EuclideanSpace.equiv _ ℂ).symm (markObs S H Y θ *ᵥ v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hsq_eq, hsq_eq]
    exact hnorm_obs.trans_le (hnorm_core.trans_eq hnorm_u)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg v) (by simpa only [sq] using hsq)

/-- **The ideal value of the mark test**: `Re Tr (O_{H,Y} ρ_id(ψ_first))` for the regime-2 boxes
`A = boxA2 S p τ H Y θ`, `B = boxB2 S θ`. -/
def idealFmark {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) : ℝ :=
  (markObs S H Y θ * idealOut (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ)
    (basisInput S false)).trace.re

namespace LCMarksAux

private theorem pathProj_bot_mul_branchB2 {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k)
    (b : Lab2 k) :
    S.pathProj TC.Path.bot * branchB2 S θ b =
      if b = .bot then S.pathProj TC.Path.bot else 0 := by
  have hwire : ∀ (x y : TC.Path) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b' : TC.Dat k),
      y ≠ TC.Path.bot → S.pathProj TC.Path.bot * flipWire S x y f R G a b' = 0 := by
    intro x y f R G a b' hy
    rw [flipWire, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hy.symm,
      S.coreOp_zero_left]
  cases b with
  | ord f u v =>
    rw [branchB2, Matrix.mul_smul, Matrix.mul_add,
      hwire .zero .one f _ _ _ _ (by decide),
      hwire .one .zero f _ _ _ _ (by decide), add_zero, smul_zero]
    simp
  | mark f u v => simp [branchB2]
  | bot => simp [branchB2]
  | unused => simp [branchB2]

private theorem pathProj_bot_mul_branchA2_mul_zero {k D : ℕ} (S : TC.Sectors k D) (p : ℝ)
    (θ : Theta2 k) (a : Lab2 k) :
    S.pathProj TC.Path.bot * branchA2 S p θ a * S.pathProj TC.Path.zero =
      if a.isMark then branchA2 S p θ a else 0 := by
  have hwireL : ∀ (x y : TC.Path) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k))
      (c d : TC.Dat k),
      y ≠ TC.Path.bot → S.pathProj TC.Path.bot * flipWire S x y f R G c d = 0 := by
    intro x y f R G c d hy
    rw [flipWire, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hy.symm,
      S.coreOp_zero_left]
  cases a with
  | ord f u v =>
    rw [branchA2, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
      hwireL .zero .one f _ _ _ _ (by decide),
      hwireL .one .zero f _ _ _ _ (by decide)]
    simp [Lab2.isMark]
  | mark f u v =>
    simp only [branchA2, Lab2.isMark, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [flipWire, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [TC.Sectors.pathProj, TC.Sectors.pathProj, S.coreOp_mul_coreOp, S.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, mul_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  | bot =>
    simp [branchA2, Lab2.isMark, S.pathProj_mul_pathProj_of_ne (by decide : TC.Path.bot ≠ .zero)]
  | unused => simp [branchA2, Lab2.isMark]

private theorem markRot_adj_mul_flipWire {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k)
    (f : Fin 2) (u v : TC.Dat k) :
    (markRot S θ)ᴴ * flipWire S .zero .bot f (gate2 θ.W) 1 v u =
      flipWire S .zero .bot f 1 1 v u := by
  rw [conjTranspose_markRot, flipWire, flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · rw [S.coreOp_mul_coreOp, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      one_mul]
    simp only [Pi.one_apply, Matrix.mul_one, ← Matrix.mul_assoc, conjTranspose_gate2_mul,
      Matrix.one_mul]
  · intro h' _ hh'
    rw [S.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne (1 : ℂ) h' h' (h + f) hh' (1 : ℂ),
      S.coreOp_zero_mid]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def markBasis {k D : ℕ} (S : TC.Sectors k D) (f : Fin 2) (u v : TC.Dat k) :
    (Fin 2 × Fin D) × Ref k → ℂ :=
  fun x => if x.1.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = u ∧ x.1.2 = S.lvl TC.Path.bot (x.2.2.2 + f) v
    then 1 else 0

private theorem markBasis_inner {k D : ℕ} (S : TC.Sectors k D) (f : Fin 2)
    (u₁ v₁ u₂ v₂ : TC.Dat k) :
    star (markBasis S f u₁ v₁) ⬝ᵥ markBasis S f u₂ v₂ =
      if u₁ = u₂ ∧ v₁ = v₂ then (2 : ℂ) else 0 := by
  simp only [dotProduct, Pi.star_apply, markBasis]
  rw [Fintype.sum_prod_type (f := fun x : (Fin 2 × Fin D) × Ref k => _)]
  rw [Fintype.sum_prod_type (f := fun p : Fin 2 × Fin D => _)]
  rw [Fin.sum_univ_two]
  have hzero1 : ∑ i : Fin D, ∑ p : Ref k,
      star (if (1 : Fin 2) = 0 ∧ p.1 = 0 ∧ p.2.1 = u₁ ∧ i = S.lvl TC.Path.bot (p.2.2 + f) v₁
        then (1 : ℂ) else 0) *
      (if (1 : Fin 2) = 0 ∧ p.1 = 0 ∧ p.2.1 = u₂ ∧ i = S.lvl TC.Path.bot (p.2.2 + f) v₂
        then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
  rw [hzero1, add_zero]
  have hsplit : ∀ i : Fin D, ∑ p : Ref k,
      star (if (0 : Fin 2) = 0 ∧ p.1 = 0 ∧ p.2.1 = u₁ ∧ i = S.lvl TC.Path.bot (p.2.2 + f) v₁
        then (1 : ℂ) else 0) *
      (if (0 : Fin 2) = 0 ∧ p.1 = 0 ∧ p.2.1 = u₂ ∧ i = S.lvl TC.Path.bot (p.2.2 + f) v₂
        then 1 else 0) =
      ∑ h' : Fin 2, ∑ r : TC.Dat k,
        star (if r = u₁ ∧ i = S.lvl TC.Path.bot (h' + f) v₁ then (1 : ℂ) else 0) *
        (if r = u₂ ∧ i = S.lvl TC.Path.bot (h' + f) v₂ then 1 else 0) := by
    intro i
    rw [Fintype.sum_prod_type (f := fun p : Ref k => _), Fin.sum_univ_two]
    have hz : ∑ q : TC.Dat k × Fin 2,
        star (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 ∧ q.1 = u₁ ∧
          i = S.lvl TC.Path.bot (q.2 + f) v₁ then (1 : ℂ) else 0) *
        (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 ∧ q.1 = u₂ ∧
          i = S.lvl TC.Path.bot (q.2 + f) v₂ then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp
    rw [hz, add_zero]
    rw [Fintype.sum_prod_type_right (f := fun q : TC.Dat k × Fin 2 => _)]
    refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun r _ => by simp
  rw [Finset.sum_congr rfl fun i _ => hsplit i]
  rw [Finset.sum_comm]
  have hterm : ∀ h' : Fin 2, ∑ i : Fin D, ∑ r : TC.Dat k,
      star (if r = u₁ ∧ i = S.lvl TC.Path.bot (h' + f) v₁ then (1 : ℂ) else 0) *
      (if r = u₂ ∧ i = S.lvl TC.Path.bot (h' + f) v₂ then 1 else 0) =
      if u₁ = u₂ ∧ v₁ = v₂ then (1 : ℂ) else 0 := by
    intro h'
    rw [Finset.sum_eq_single (S.lvl TC.Path.bot (h' + f) v₁)]
    · rw [Finset.sum_eq_single u₁]
      · simp only [S.lvl_inj, true_and, and_true]
        by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;> simp [hu, hv]
      · intro r _ hr; simp [hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      exact Finset.sum_eq_zero fun r _ => by simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm, Fin.sum_univ_two]
  split_ifs <;> norm_num

private theorem proj0_mulVec_basisInput {k D : ℕ} (S : TC.Sectors k D) :
    (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) ⊗ₖ
        (1 : CMatrix (Ref k))) *ᵥ basisInput S false = basisInput S false := by
  funext ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (C, i)]
  · rw [Finset.sum_eq_single (c, r, h')]
    · simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.single_apply,
        basisInput_apply, orderCtrl, Bool.false_eq_true, ↓reduceIte,
        TC.Sectors.pathProj_apply, mul_one, true_and]
      by_cases hCc : C = 0 ∧ c = 0
      · rcases hCc with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, one_mul, targetVec_apply]
        by_cases hi : i = S.lvl TC.Path.zero h' r
        · subst hi; simp
        · simp [hi]
      · simp [hCc]
    · intro q _ hq
      simp only [Matrix.kronecker_apply, Matrix.one_apply]
      rw [if_neg hq.symm, mul_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rintro ⟨C', j⟩ _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hC : C = C'
    · subst hC
      have hj : i ≠ j := fun h => hne (by subst h; rfl)
      simp only [Matrix.kronecker_apply, TC.Sectors.pathProj_apply, hj, false_and, ↓reduceIte,
        mul_zero, zero_mul]
    · simp only [Matrix.kronecker_apply, Matrix.single_apply]
      by_cases h1 : 0 = C ∧ 0 = C'
      · exact absurd (h1.1.symm.trans h1.2) hC
      · rw [if_neg h1, zero_mul, zero_mul, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem flipWire_bot_mulVec_basisInput {k D : ℕ} (S : TC.Sectors k D)
    (f : Fin 2) (u v : TC.Dat k) :
    (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ flipWire S .zero .bot f 1 1 v u) ⊗ₖ
        (1 : CMatrix (Ref k))) *ᵥ basisInput S false =
      ((Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹) • markBasis S f u v := by
  funext ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D)]
  simp only [Pi.smul_apply, smul_eq_mul, markBasis]
  by_cases hCc : C = 0 ∧ c = 0
  · rcases hCc with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single (S.lvl .zero h' r)]
      · rw [Finset.sum_eq_single ((0 : Fin 2), r, h')]
        · simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.single_apply,
            basisInput_apply, orderCtrl, Bool.false_eq_true, ↓reduceIte, and_self, one_mul,
            mul_one, targetVec_apply, true_and]
          rw [flipWire, Matrix.sum_apply, Finset.sum_eq_single h']
          · rcases S.lvl_or_unusedLvl i with ⟨x, q, w, rfl⟩ | ⟨j, rfl⟩
            · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Pi.one_apply,
                Matrix.one_mul, Matrix.mul_one, S.lvl_inj]
              by_cases hcond : r = u ∧ x = TC.Path.bot ∧ q = h' + f ∧ w = v
              · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩; simp
              · simp only [hcond, ↓reduceIte, mul_zero]
                by_cases hx : TC.Path.bot = x
                · by_cases hq : h' + f = q
                  · by_cases hw : v = w
                    · have hu : u ≠ r := fun hu => hcond ⟨hu.symm, hx.symm, hq.symm, hw.symm⟩
                      simp [hu]
                    · simp [hw]
                  · simp [hq]
                · simp [hx]
            · simp
          · intro h'' _ hh''
            rcases S.lvl_or_unusedLvl i with ⟨x, q, w, rfl⟩ | ⟨j, rfl⟩
            · simp [Matrix.single_apply, hh'']
            · simp
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro q _ hq
          simp only [Matrix.kronecker_apply, Matrix.one_apply]
          rw [if_neg hq.symm, mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : q = (0, r, h')
        · subst hq; simp [basisInput_apply, orderCtrl, targetVec_apply, hj]
        · simp only [Matrix.kronecker_apply, Matrix.one_apply]
          rw [if_neg (Ne.symm hq), mul_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro C' _ hC'
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => by
        simp only [Matrix.kronecker_apply, Matrix.single_apply]
        have : ¬ (True ∧ (0 : Fin 2) = C') := fun hh => hC' hh.2.symm
        rw [if_neg this, zero_mul, zero_mul, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hLHS : ∑ C' : Fin 2, ∑ j : Fin D, ∑ q : Ref k,
        ((((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ flipWire S .zero .bot f 1 1 v u) ⊗ₖ
          (1 : CMatrix (Ref k))) ((C, i), (c, r, h')) ((C', j), q)) *
        basisInput S false ((C', j), q) = 0 :=
      Finset.sum_eq_zero fun C' _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun ⟨c', r', h''⟩ _ => by
          simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.single_apply,
            basisInput_apply, orderCtrl, Bool.false_eq_true, ↓reduceIte]
          by_cases hC0 : C = 0
          · have hc0 : c ≠ 0 := fun hc => hCc ⟨hC0, hc⟩
            by_cases hc' : c' = 0
            · subst hc'
              have hne : (c, r, h') ≠ ((0 : Fin 2), r', h'') := fun hh =>
                hc0 (congrArg Prod.fst hh)
              rw [if_neg hne, mul_zero, zero_mul]
            · simp [hc']
          · have : ¬ ((0 : Fin 2) = C ∧ (0 : Fin 2) = C') := fun hh => hC0 hh.1.symm
            rw [if_neg this, zero_mul, zero_mul, zero_mul]
    rw [hLHS, if_neg (fun hh => hCc ⟨hh.1, hh.2.1⟩), mul_zero]

private theorem flowSign_add_mul (h f : Fin 2) :
    (flowSign (h + f) : ℂ) * (flowSign h : ℂ) = (flowSign f : ℂ) := by
  fin_cases h <;> fin_cases f <;> simp [flowSign]

private theorem markCore_mulVec_markBasis {k D : ℕ} (S : TC.Sectors k D) (H Y : PIdx k)
    (f : Fin 2) (u v : TC.Dat k) :
    markCore S H Y *ᵥ markBasis S f u v =
      (flowSign f : ℂ) • ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
        ((pauli H)ᵀ u' u * pauli Y v' v) • markBasis S f u' v' := by
  funext ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, markCore, Matrix.kronecker_apply,
    Matrix.one_apply, markBasis, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  by_cases hCc : C = 0 ∧ c = 0
  · rcases hCc with ⟨rfl, rfl⟩
    have hLHS : ∑ C' : Fin 2, ∑ j : Fin D, ∑ c' : Fin 2, ∑ r' : TC.Dat k, ∑ h'' : Fin 2,
          ((if (0 : Fin 2) = C' then 1 else 0) *
            (S.pathProj .bot * S.Zh * S.dataOp (pauli Y)) i j) *
          ((if (0 : Fin 2) = c' then 1 else 0) *
            ((pauli H)ᵀ r r' * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) h' h'')) *
          (if C' = 0 ∧ c' = 0 ∧ r' = u ∧ j = S.lvl .bot (h'' + f) v then 1 else 0) =
        (S.pathProj .bot * S.Zh * S.dataOp (pauli Y)) i (S.lvl .bot (h' + f) v) *
          ((pauli H)ᵀ r u * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) h' h') := by
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp only [↓reduceIte, one_mul, true_and]
        rw [Finset.sum_eq_single (S.lvl .bot (h' + f) v)]
        · rw [Finset.sum_eq_single (0 : Fin 2)]
          · rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single h']
              · simp
              · intro h'' _ hh''
                have hne : S.lvl TC.Path.bot (h' + f) v ≠ S.lvl .bot (h'' + f) v := by
                  simp [S.lvl_inj, hh''.symm]
                simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro r' _ hr'
              exact Finset.sum_eq_zero fun h'' _ => by simp [hr']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro c' _ hc'
            exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun h'' _ => by simp [hc']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j _ hj
          refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun r' _ =>
            Finset.sum_eq_zero fun h'' _ => ?_
          by_cases hh : h'' = h'
          · subst hh; simp [hj]
          · have hZ0 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) h' h'' = 0 := by
              fin_cases h' <;> fin_cases h'' <;> simp_all
            simp [hZ0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro C' _ hC'
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c' _ =>
          Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun h'' _ => by simp [hC']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hRHS : ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
          (flowSign f : ℂ) * ((pauli H)ᵀ u' u * pauli Y v' v *
            if r = u' ∧ i = S.lvl .bot (h' + f) v' then 1 else 0) =
        match S.e i with
        | Sum.inl (TC.Path.bot, q, w) =>
            if q = h' + f then (flowSign f : ℂ) * ((pauli H)ᵀ r u * pauli Y w v) else 0
        | _ => 0 := by
      rcases S.lvl_or_unusedLvl i with ⟨x, q, w, rfl⟩ | ⟨j, rfl⟩
      · simp only [S.e_lvl, S.lvl_inj]
        by_cases hxq : x = TC.Path.bot ∧ q = h' + f
        · rcases hxq with ⟨rfl, rfl⟩
          simp only [↓reduceIte, true_and]
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single w]
            · simp
            · intro v' _ hv'; simp [hv'.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro u' _ hu'
            exact Finset.sum_eq_zero fun v' _ => by simp [hu'.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hzero : ∀ u' v' : TC.Dat k,
              ¬ (r = u' ∧ x = TC.Path.bot ∧ q = h' + f ∧ w = v') := fun u' v' hh =>
            hxq ⟨hh.2.1, hh.2.2.1⟩
          cases x with
          | bot =>
            have hq : q ≠ h' + f := fun h => hxq ⟨rfl, h⟩
            simp [hq]
          | zero => simp
          | one => simp
      · simp
    simp only [true_and]
    rw [hLHS, hRHS]
    have hZeq : ∀ a : Fin 2, (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) a a = (flowSign a : ℂ) :=
      fun a => by fin_cases a <;> simp [flowSign]
    rcases S.lvl_or_unusedLvl i with ⟨x, q, w, rfl⟩ | ⟨j, rfl⟩
    · simp only [S.e_lvl]
      rw [show S.pathProj .bot * S.Zh * S.dataOp (pauli Y) =
          S.coreOp (Matrix.single .bot .bot 1) !![1, 0; 0, -1] (pauli Y) by
        rw [TC.Sectors.pathProj, TC.Sectors.Zh, S.coreOp_mul_qubitOp, one_mul,
          S.coreOp_mul_dataOp, one_mul]]
      simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hZeq]
      cases x with
      | bot =>
        by_cases hq : q = h' + f
        · subst hq
          simp only [and_self, ↓reduceIte, one_mul]
          rw [hZeq (h' + f)]
          rw [show (flowSign (h' + f) : ℂ) * pauli Y w v * ((pauli H)ᵀ r u * (flowSign h' : ℂ)) =
              ((flowSign (h' + f) : ℂ) * (flowSign h' : ℂ)) * ((pauli H)ᵀ r u * pauli Y w v)
              by ring, flowSign_add_mul]
        · have hZ0 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) q (h' + f) = 0 := by
            fin_cases q <;> fin_cases h' <;> fin_cases f <;> simp_all
          simp [hq, hZ0]
      | zero => simp
      | one => simp
    · simp [S.e_unusedLvl, TC.Sectors.pathProj, TC.Sectors.Zh]
  · have hLHS : ∑ C' : Fin 2, ∑ j : Fin D, ∑ c' : Fin 2, ∑ r' : TC.Dat k, ∑ h'' : Fin 2,
          ((if C = C' then 1 else 0) * (S.pathProj .bot * S.Zh * S.dataOp (pauli Y)) i j) *
          ((if c = c' then 1 else 0) *
            ((pauli H)ᵀ r r' * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) h' h'')) *
          (if C' = 0 ∧ c' = 0 ∧ r' = u ∧ j = S.lvl .bot (h'' + f) v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun C' _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun h'' _ => by
          by_cases h1 : C = C'
          · by_cases h2 : c = c'
            · subst h1 h2
              have : ¬ (C = 0 ∧ c = 0) := hCc
              by_cases h0 : C = 0
              · have hc0 : c ≠ 0 := fun hc => this ⟨h0, hc⟩
                simp [h0, hc0]
              · simp [h0]
            · simp [h2]
          · simp [h1]
    rw [hLHS]
    symm
    exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by
      have : ¬ (C = 0 ∧ c = 0 ∧ r = u' ∧ i = S.lvl TC.Path.bot (h' + f) v') := fun hh =>
        hCc ⟨hh.1, hh.2.1⟩
      simp [this]

private theorem kronecker_sum_left {ι a b : Type*} [Fintype a] [Fintype b]
    (s : Finset ι) (g : ι → CMatrix a) (N : CMatrix b) :
    (∑ i ∈ s, g i) ⊗ₖ N = ∑ i ∈ s, (g i ⊗ₖ N) := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_sum_right {ι a b : Type*} [Fintype a] [Fintype b]
    (s : Finset ι) (N : CMatrix a) (g : ι → CMatrix b) :
    N ⊗ₖ (∑ i ∈ s, g i) = ∑ i ∈ s, (N ⊗ₖ g i) := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private theorem ideal_mark_branch {k D : ℕ} (S : TC.Sectors k D) (p τ : ℝ) (H Y : PIdx k)
    (θ : Theta2 k) (f : Fin 2) (u v : TC.Dat k) :
    (markCorr S θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot) =
      let c₀ : ℂ := amp2 k * (Real.sqrt p : ℂ) *
        (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹
      let M : CMatrix (TC.Dat k × TC.Dat k) := (pauli H)ᵀ ⊗ₖ pauli Y
      let A : CMatrix (TC.Dat k × TC.Dat k) :=
        ((biasCoeffs τ).1 : ℂ) • 1 + (((biasCoeffs τ).2 : ℂ) * (flowSign f : ℂ)) • M
      c₀ • ∑ q : TC.Dat k × TC.Dat k, A q (u, v) • markBasis S f q.1 q.2 := by
  dsimp only
  set α : ℂ := ((biasCoeffs τ).1 : ℂ)
  set β : ℂ := ((biasCoeffs τ).2 : ℂ)
  set sf : ℂ := (flowSign f : ℂ)
  set M : CMatrix (TC.Dat k × TC.Dat k) := (pauli H)ᵀ ⊗ₖ pauli Y
  set A : CMatrix (TC.Dat k × TC.Dat k) := α • 1 + (β * sf) • M
  have hB : TC.krausOf (boxB2 S θ) .bot = S.pathProj TC.Path.bot := by
    rw [krausOf_boxB2]; rfl
  have hbranch : (markRot S θ)ᴴ *
      (S.pathProj TC.Path.bot * TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v) *
        S.pathProj TC.Path.zero) =
      (amp2 k * (Real.sqrt p : ℂ)) • ∑ q : TC.Dat k × TC.Dat k,
        A q (u, v) • flipWire S .zero .bot f 1 1 q.2 q.1 := by
    have hmark : ∀ u' v' : TC.Dat k,
        (markRot S θ)ᴴ * (S.pathProj TC.Path.bot * branchA2 S p θ (.mark f u' v') *
          S.pathProj TC.Path.zero) =
        (amp2 k * (Real.sqrt p : ℂ)) • flipWire S .zero .bot f 1 1 v' u' := by
      intro u' v'
      rw [pathProj_bot_mul_branchA2_mul_zero]
      simp only [Lab2.isMark, ↓reduceIte, branchA2, Matrix.mul_smul, smul_smul,
        markRot_adj_mul_flipWire]
    rw [krausOf_boxA2_mark, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hmark u v,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hmark]
    rw [← Fintype.sum_prod_type' (f := fun u' v' : TC.Dat k =>
      (sf * (pauli H u u' * (pauli Y)ᵀ v v')) •
        ((amp2 k * (Real.sqrt p : ℂ)) • flipWire S .zero .bot f 1 1 v' u'))]
    calc α • ((amp2 k * (Real.sqrt p : ℂ)) • flipWire S .zero .bot f 1 1 v u) +
          β • ∑ q : TC.Dat k × TC.Dat k,
            (sf * (pauli H u q.1 * (pauli Y)ᵀ v q.2)) •
              ((amp2 k * (Real.sqrt p : ℂ)) • flipWire S .zero .bot f 1 1 q.2 q.1)
        = (amp2 k * (Real.sqrt p : ℂ)) •
            (α • flipWire S .zero .bot f 1 1 v u +
              ∑ q : TC.Dat k × TC.Dat k,
                (β * sf * M q (u, v)) • flipWire S .zero .bot f 1 1 q.2 q.1) := by
          rw [smul_add, Finset.smul_sum, Finset.smul_sum]
          refine congrArg₂ (· + ·) (by rw [smul_comm]) (Finset.sum_congr rfl fun ⟨u', v'⟩ _ => ?_)
          simp only [smul_smul]
          refine congrArg
            (fun z : ℂ => z • flipWire S TC.Path.zero TC.Path.bot f 1 1 (u', v').2 (u', v').1) ?_
          change β * (sf * (pauli H u u' * (pauli Y)ᵀ v v') * (amp2 k * (Real.sqrt p : ℂ))) =
            amp2 k * (Real.sqrt p : ℂ) * (β * sf * ((pauli H)ᵀ u' u * pauli Y v' v))
          simp only [Matrix.transpose_apply]
          ring
      _ = (amp2 k * (Real.sqrt p : ℂ)) • ∑ q : TC.Dat k × TC.Dat k,
            A q (u, v) • flipWire S .zero .bot f 1 1 q.2 q.1 := by
          congr 1
          simp_rw [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
            Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (u, v)]
          · simp
          · intro q _ hq; simp [hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmat : (markCorr S θ)ᴴ *
      (switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v))
          (TC.krausOf (boxB2 S θ) .bot) ⊗ₖ (1 : CMatrix (Ref k))) *
      (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) ⊗ₖ
        (1 : CMatrix (Ref k))) =
      (amp2 k * (Real.sqrt p : ℂ)) • ∑ q : TC.Dat k × TC.Dat k,
        A q (u, v) •
          (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ flipWire S .zero .bot f 1 1 q.2 q.1) ⊗ₖ
            (1 : CMatrix (Ref k))) := by
    have hsw : switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v))
          (TC.krausOf (boxB2 S θ) .bot) *
          ((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) =
        (Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ
          (S.pathProj .bot * TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v) *
            S.pathProj .zero) := by
      rw [hB]
      ext ⟨c, i⟩ ⟨c', j⟩
      fin_cases c <;> fin_cases c'
      · simp [switchKrausFull, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single_apply,
          Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      · simp [switchKrausFull, Matrix.mul_apply]
      · simp [switchKrausFull, Matrix.mul_apply, Matrix.single_apply]
        exact Finset.sum_eq_zero fun x _ => by
          split_ifs with h0 h1
          · exact absurd (h0.trans h1.symm) (by decide)
          · rfl
          · rfl
      · simp [switchKrausFull, Matrix.mul_apply]
    have hU₀ : (markRot S θ + (1 - S.pathProj TC.Path.bot))ᴴ *
        (S.pathProj .bot * TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v) * S.pathProj .zero) =
        (markRot S θ)ᴴ *
          (S.pathProj .bot * TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v) * S.pathProj .zero) := by
      have h1P : (1 - S.pathProj TC.Path.bot) * S.pathProj TC.Path.bot = 0 := by
        rw [sub_mul, one_mul, S.pathProj_mul_pathProj_self, sub_self]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        S.conjTranspose_pathProj, add_mul, Matrix.mul_assoc (S.pathProj TC.Path.bot),
        ← Matrix.mul_assoc (1 - S.pathProj TC.Path.bot), h1P, Matrix.zero_mul, add_zero]
    rw [markCorr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_assoc, hsw, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one, Matrix.conjTranspose_one, add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne (1 : ℂ) 1 1 0 (by decide) (1 : ℂ), mul_one,
      Matrix.zero_kronecker, add_zero, hU₀, hbranch, Matrix.kronecker_smul, Matrix.smul_kronecker,
      kronecker_sum_right, kronecker_sum_left]
    congr 1
    refine Finset.sum_congr rfl fun q _ => by rw [Matrix.kronecker_smul, Matrix.smul_kronecker]
  have hfix := proj0_mulVec_basisInput S
  calc (markCorr S θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot)
      = ((markCorr S θ)ᴴ *
          (switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v))
            (TC.krausOf (boxB2 S θ) .bot) ⊗ₖ (1 : CMatrix (Ref k))) *
          (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) ⊗ₖ
            (1 : CMatrix (Ref k)))) *ᵥ basisInput S false := by
        rw [idealBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix]
    _ = (amp2 k * (Real.sqrt p : ℂ)) • ∑ q : TC.Dat k × TC.Dat k,
          A q (u, v) •
            ((((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ flipWire S .zero .bot f 1 1 q.2 q.1) ⊗ₖ
              (1 : CMatrix (Ref k))) *ᵥ basisInput S false) := by
        rw [hmat, Matrix.smul_mulVec, Matrix.sum_mulVec]
        congr 1
        exact Finset.sum_congr rfl fun q _ => Matrix.smul_mulVec _ _ _
    _ = (amp2 k * (Real.sqrt p : ℂ) *
          (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹) •
          ∑ q : TC.Dat k × TC.Dat k, A q (u, v) • markBasis S f q.1 q.2 := by
        simp_rw [flipWire_bot_mulVec_basisInput, smul_comm _ ((Real.sqrt _ : ℂ)⁻¹),
          ← Finset.smul_sum, smul_smul]

private theorem markCore_ideal_zero_of_ne {k D : ℕ} (S : TC.Sectors k D) (p τ : ℝ)
    (H Y : PIdx k) (θ : Theta2 k) (a b : Lab2 k) (h : ¬ (a.isMark = true ∧ b = .bot)) :
    markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b)) = 0 := by
  have hP0 : (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k))) *
      (markCorr S θ)ᴴ =
      (markCorr S θ)ᴴ *
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k))) := by
    have hP := S.pathProj_mul_pathProj_self TC.Path.bot
    have hWP := markRot_mul_pathProj S θ
    have hPW := pathProj_mul_markRot S θ
    have hWhP : (markRot S θ)ᴴ * S.pathProj TC.Path.bot = (markRot S θ)ᴴ := by
      have := congrArg Matrix.conjTranspose hPW
      rwa [Matrix.conjTranspose_mul, S.conjTranspose_pathProj] at this
    have hPWh : S.pathProj TC.Path.bot * (markRot S θ)ᴴ = (markRot S θ)ᴴ := by
      have := congrArg Matrix.conjTranspose hWP
      rwa [Matrix.conjTranspose_mul, S.conjTranspose_pathProj] at this
    have hU₀ : S.pathProj TC.Path.bot * (markRot S θ + (1 - S.pathProj TC.Path.bot))ᴴ =
        (markRot S θ + (1 - S.pathProj TC.Path.bot))ᴴ * S.pathProj TC.Path.bot := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        S.conjTranspose_pathProj, mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, hP,
        hPWh, hWhP]
    rw [markCorr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one]
    congr 1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one, Matrix.conjTranspose_one, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hU₀]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have hcoreP : markCore S H Y *
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k))) =
      markCore S H Y := by
    have ht : S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y) * S.pathProj TC.Path.bot =
        S.pathProj TC.Path.bot * S.Zh * S.dataOp (pauli Y) := by
      rw [Matrix.mul_assoc (S.pathProj TC.Path.bot * S.Zh), S.commute_dataOp_pathProj,
        ← Matrix.mul_assoc, Matrix.mul_assoc (S.pathProj TC.Path.bot), S.commute_Zh_pathProj,
        ← Matrix.mul_assoc, S.pathProj_mul_pathProj_self]
    simp only [markCore, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ht]
  have hkill : S.pathProj TC.Path.bot *
      (TC.krausOf (boxB2 S θ) b * TC.krausOf (boxA2 S p τ H Y θ) a) *
      S.pathProj TC.Path.zero = 0 := by
    rw [krausOf_boxB2, ← Matrix.mul_assoc (S.pathProj _), pathProj_bot_mul_branchB2]
    split_ifs with hb
    · subst hb
      have ha : a.isMark = false := by
        cases hma : a.isMark
        · rfl
        · exact absurd ⟨hma, rfl⟩ h
      rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ ha,
        pathProj_bot_mul_branchA2_mul_zero, ha]
      simp
    · simp
  have hsw : (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k))) *
      (switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) a) (TC.krausOf (boxB2 S θ) b) ⊗ₖ
        (1 : CMatrix (Ref k))) *
      (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) ⊗ₖ
        (1 : CMatrix (Ref k))) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hinner : ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) *
        switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) a) (TC.krausOf (boxB2 S θ) b) *
        ((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) = 0 := by
      ext ⟨c, i⟩ ⟨c', j⟩
      fin_cases c <;> fin_cases c' <;>
        simp only [switchKrausFull, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kronecker_apply, Matrix.one_apply, Matrix.single_apply, Matrix.zero_apply]
      · have := congrFun (congrFun hkill i) j
        simpa [Matrix.mul_apply, Matrix.mul_assoc] using this
      all_goals simp
    rw [hinner, Matrix.zero_kronecker]
  have hfix := proj0_mulVec_basisInput S
  calc markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b))
      = (markCore S H Y *
          (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k))) *
          (markCorr S θ)ᴴ *
          (switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) a) (TC.krausOf (boxB2 S θ) b) ⊗ₖ
            (1 : CMatrix (Ref k))) *
          (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) ⊗ₖ
            (1 : CMatrix (Ref k)))) *ᵥ basisInput S false := by
        rw [idealBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix]
        conv_rhs => rw [Matrix.mulVec_mulVec, hcoreP]
    _ = (markCore S H Y * (markCorr S θ)ᴴ *
          ((((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.bot) ⊗ₖ (1 : CMatrix (Ref k))) *
            (switchKrausFull (TC.krausOf (boxA2 S p τ H Y θ) a) (TC.krausOf (boxB2 S θ) b) ⊗ₖ
              (1 : CMatrix (Ref k))) *
            (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj TC.Path.zero) ⊗ₖ
              (1 : CMatrix (Ref k))))) *ᵥ basisInput S false := by
        rw [Matrix.mul_assoc (markCore S H Y), hP0]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsw, Matrix.mul_zero, Matrix.zero_mulVec]

end LCMarksAux

/-- **C36(c)** (LApp [H3], `Fideal_eq`): the ideal value of the mark test is exactly `pτ`.  Only
the marks reach `⊥` (with probability `p`); there `Σ = x̂`, `Hᵀ_R` and `Y_F` read `H_u` and
`Yᵀ_v`, and `⟨(1 + τX) X⟩ = τ` on the marks. -/
theorem mark_ideal {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) : idealFmark S hp hτ H Y θ = p * τ := by
  unfold idealFmark
  rw [ideal_expect]
  have hshift : ∀ ab : Lab2 k × Lab2 k,
      star (idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab) ⬝ᵥ
        (markObs S H Y θ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab) =
      star ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab) ⬝ᵥ
        (markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab)) := by
    intro ab
    rw [markObs, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp_rw [hshift]
  have hsum_eq : ∑ ab : Lab2 k × Lab2 k,
        star ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab) ⬝ᵥ
        (markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab)) =
      ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        star ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot)) ⬝ᵥ
        (markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot))) := by
    rw [Fintype.sum_prod_type]
    rw [Lab2.sum_univ]
    have hzero_a : ∀ a : Lab2 k, a.isMark = false →
        ∑ b : Lab2 k, star ((markCorr S θ)ᴴ *ᵥ
            idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b)) ⬝ᵥ
          (markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
            idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b))) = 0 :=
      fun a ha => Finset.sum_eq_zero fun b _ => by
        rw [LCMarksAux.markCore_ideal_zero_of_ne S p τ H Y θ a b (by simp [ha]), dotProduct_zero]
    rw [Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
        hzero_a (.ord f u v) rfl, hzero_a .bot rfl, hzero_a .unused rfl,
      zero_add, add_zero, add_zero]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single .bot]
    · intro b _ hb
      rw [LCMarksAux.markCore_ideal_zero_of_ne S p τ H Y θ (.mark f u v) b (by simp [hb]),
        dotProduct_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum_eq]
  set c₀ : ℂ := amp2 k * (Real.sqrt p : ℂ) *
    (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹
  set M : CMatrix (TC.Dat k × TC.Dat k) := (pauli H)ᵀ ⊗ₖ pauli Y
  have hM_herm : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_kronecker, (pauli_transpose_isHermitian H).eq,
      (pauli_isHermitian Y).eq]
  have hM_sq : M * M = 1 := by
    simp only [M, ← Matrix.mul_kronecker_mul, pauli_transpose_mul_self, pauli_mul_self,
      Matrix.one_kronecker_one]
  have hcard_eq : (Fintype.card (TC.Dat k × Fin 2) : ℝ) = 2 * 2 ^ k := by
    simp [mul_comm]
  have hc₀_sq : star c₀ * c₀ * 2 = (p : ℂ) / (2 * 4 ^ k) := by
    have hpos : (0 : ℝ) < 2 * 2 ^ k := by positivity
    have h1 : star (amp2 k) * amp2 k = ((2 * 2 ^ k : ℝ)⁻¹ : ℂ) := by
      simp only [amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have h2 : star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.1]
    have h3 : star ((Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹) *
        (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ = ((2 * 2 ^ k : ℝ)⁻¹ : ℂ) := by
      rw [hcard_eq, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, ← Complex.ofReal_inv]
    calc star c₀ * c₀ * 2
        = (star (amp2 k) * amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
            (star ((Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹) *
              (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹) * 2 := by
          simp only [c₀, star_mul']; ring
      _ = ((2 * 2 ^ k : ℝ)⁻¹ : ℂ) * (p : ℂ) * ((2 * 2 ^ k : ℝ)⁻¹ : ℂ) * 2 := by
          rw [h1, h2, h3]
      _ = (p : ℂ) / (2 * 4 ^ k) := by
          have h4 : (4 : ℂ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
          have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
          push_cast
          rw [h4]
          field_simp [h2ne]
  have hf_term : ∀ f : Fin 2,
      ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        star ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot)) ⬝ᵥ
        (markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot))) =
      ((p : ℂ) / (2 * 4 ^ k)) * ((flowSign f : ℂ) * M.trace + (τ : ℂ) * 4 ^ k) := by
    intro f
    set sf : ℂ := (flowSign f : ℂ)
    set A : CMatrix (TC.Dat k × TC.Dat k) :=
      ((biasCoeffs τ).1 : ℂ) • 1 + (((biasCoeffs τ).2 : ℂ) * sf) • M
    have hsf_sq : sf * sf = 1 := by
      fin_cases f <;> simp [sf, flowSign]
    have hsf_star : star sf = sf := by
      fin_cases f <;> simp [sf, flowSign]
    have hA_herm : Aᴴ = A := by
      simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hM_herm, star_mul', hsf_star, Complex.star_def, Complex.conj_ofReal]
    have hAMA : sf • (Aᴴ * M * A) = sf • M + (τ : ℂ) • 1 := by
      have e1 : ((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2 = 1 := by
        exact_mod_cast biasCoeffs_sq_add hτ
      have e2 : 2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ) = (τ : ℂ) := by
        exact_mod_cast biasCoeffs_two_mul hτ
      have hAA : A * A = 1 + ((τ : ℂ) * sf) • M := by
        calc A * A
            = (((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2 * (sf * sf)) • 1 +
              (2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ) * sf) • M := by
              simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
                Matrix.mul_one, hM_sq, smul_smul]
              module
          _ = 1 + ((τ : ℂ) * sf) • M := by rw [hsf_sq, mul_one, e1, e2, one_smul]
      have hAM : A * M = M * A := by
        simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]
      calc sf • (Aᴴ * M * A)
          = sf • (A * A * M) := by rw [hA_herm, Matrix.mul_assoc, ← hAM, ← Matrix.mul_assoc]
        _ = sf • (M + ((τ : ℂ) * sf) • 1) := by
            rw [hAA, add_mul, Matrix.one_mul, Matrix.smul_mul, hM_sq]
        _ = sf • M + (τ : ℂ) • 1 := by
            rw [smul_add, smul_smul, show sf * ((τ : ℂ) * sf) = (τ : ℂ) * (sf * sf) by ring,
              hsf_sq, mul_one]
    have hpt : ∀ u v : TC.Dat k,
        star ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot)) ⬝ᵥ
        (markCore S H Y *ᵥ ((markCorr S θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (.mark f u v, .bot))) =
        (star c₀ * c₀ * 2) * (sf • (Aᴴ * M * A)) (u, v) (u, v) := by
      intro u v
      rw [LCMarksAux.ideal_mark_branch S p τ H Y θ f u v]
      dsimp only
      rw [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, Matrix.mulVec_sum,
        star_sum, sum_dotProduct]
      simp_rw [Matrix.mulVec_smul, LCMarksAux.markCore_mulVec_markBasis]
      have hfold : ∀ r : TC.Dat k × TC.Dat k,
          ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
            (A r (u, v) * (sf * ((pauli H)ᵀ u' r.1 * pauli Y v' r.2))) •
              LCMarksAux.markBasis S f u' v' =
          ∑ q' : TC.Dat k × TC.Dat k,
            (A r (u, v) * (sf * M q' r)) • LCMarksAux.markBasis S f q'.1 q'.2 := by
        intro r
        rw [Fintype.sum_prod_type' (f := fun u' v' : TC.Dat k =>
          (A r (u, v) * (sf * M (u', v') r)) • LCMarksAux.markBasis S f u' v')]
        rfl
      have hterm_eq : ∀ r : TC.Dat k × TC.Dat k,
          A r (u, v) • sf • ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
            ((pauli H)ᵀ u' r.1 * pauli Y v' r.2) • LCMarksAux.markBasis S f u' v' =
          ∑ q' : TC.Dat k × TC.Dat k,
            (A r (u, v) * (sf * M q' r)) • LCMarksAux.markBasis S f q'.1 q'.2 := by
        intro r
        rw [Finset.smul_sum, Finset.smul_sum]
        simp_rw [Finset.smul_sum, smul_smul]
        exact hfold r
      trans star c₀ * (c₀ * ∑ q : TC.Dat k × TC.Dat k, ∑ r : TC.Dat k × TC.Dat k,
          star (A q (u, v)) * ∑ q' : TC.Dat k × TC.Dat k,
            A r (u, v) * (sf * M q' r) * (if q.1 = q'.1 ∧ q.2 = q'.2 then (2 : ℂ) else 0))
      · simp only [smul_eq_mul, ← Finset.mul_sum]
        refine congrArg (fun z : ℂ => star c₀ * (c₀ * z)) ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_smul, smul_dotProduct, dotProduct_sum, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hterm_eq r, dotProduct_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [dotProduct_smul, smul_eq_mul, LCMarksAux.markBasis_inner]
      have hinner : ∀ q : TC.Dat k × TC.Dat k,
          ∑ r : TC.Dat k × TC.Dat k,
            star (A q (u, v)) *
              ∑ q' : TC.Dat k × TC.Dat k,
                A r (u, v) * (sf * M q' r) * (if q.1 = q'.1 ∧ q.2 = q'.2 then (2 : ℂ) else 0) =
          2 * (star (A q (u, v)) * (sf * ∑ r : TC.Dat k × TC.Dat k, M q r * A r (u, v))) := by
        intro q
        have hq' : ∀ r : TC.Dat k × TC.Dat k,
            ∑ q' : TC.Dat k × TC.Dat k,
              A r (u, v) * (sf * M q' r) * (if q.1 = q'.1 ∧ q.2 = q'.2 then (2 : ℂ) else 0) =
            A r (u, v) * (sf * M q r) * 2 := by
          intro r
          rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hne
            have : ¬ (q.1 = q'.1 ∧ q.2 = q'.2) := fun hh => hne (Prod.ext hh.1.symm hh.2.symm)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ q) hm
        simp_rw [hq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hsimp : ∑ q : TC.Dat k × TC.Dat k, ∑ r : TC.Dat k × TC.Dat k,
            star (A q (u, v)) *
              ∑ q' : TC.Dat k × TC.Dat k,
                A r (u, v) * (sf * M q' r) *
                  (if q.1 = q'.1 ∧ q.2 = q'.2 then (2 : ℂ) else 0) =
          2 * (sf • (Aᴴ * M * A)) (u, v) (u, v) := by
        simp_rw [hinner, ← Finset.mul_sum]
        congr 1
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [← mul_assoc, hsimp, ← mul_assoc]
    simp_rw [hpt, ← Finset.mul_sum, hc₀_sq]
    congr 1
    rw [← Fintype.sum_prod_type' (f := fun u v : TC.Dat k => (sf • (Aᴴ * M * A)) (u, v) (u, v))]
    change (sf • (Aᴴ * M * A)).trace = _
    rw [hAMA, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, smul_eq_mul]
    have hcard : (Fintype.card (TC.Dat k × TC.Dat k) : ℂ) = 4 ^ k := by
      simp [← mul_pow]
    rw [hcard]
  simp_rw [hf_term, ← Finset.mul_sum]
  have hsum_f : ∑ f : Fin 2, ((flowSign f : ℂ) * M.trace + (τ : ℂ) * 4 ^ k) =
      2 * (τ : ℂ) * 4 ^ k := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, LCFamily2AAux.sum_flowSign, zero_mul, zero_add]
    simp
    ring
  rw [hsum_f]
  have h4ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfinal : (p : ℂ) / (2 * 4 ^ k) * (2 * (τ : ℂ) * 4 ^ k) = ((p * τ : ℝ) : ℂ) := by
    push_cast
    field_simp [h4ne]
  rw [hfinal, Complex.ofReal_re]

end MarkTest

/-! ### The circuit value of the mark test (C36(d)) -/

section MarkCircuit

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- **The mark test** (C36(c), the plan's `Fmark`): `F_{H,Y}(τ) = Re ⟨v_first(τ), (O_{H,Y} ⊗ 1)
v_first(τ)⟩`, with `v_first(τ)` the purified output of the input `ψ_first` for the boxes
`boxA2 S p τ H Y θ`, `boxB2 S θ`. -/
def Fmark (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) : ℝ :=
  (star (final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
    (outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *ᵥ
      final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false))).re

/-- The corrected purified output `w_first(τ) = (C ⊗ 1)ᴴ v_first(τ)` of the mark test (D7). -/
def markW (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    OmegaOut P (Ref k) (Lab2 k) (Lab2 k) → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (markCorr S θ))ᴴ *ᵥ
    final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)

/-- The mark test on the corrected output: `F_{H,Y}(τ) = Re ⟨w_first(τ), (Π_⊥ Σ Hᵀ_R Y_F ⊗ 1)
w_first(τ)⟩` (the form of C39). -/
theorem Fmark_eq_markW (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    Fmark P S p τ H Y θ =
      (star (markW P S p τ H Y θ) ⬝ᵥ
        (outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) *ᵥ markW P S p τ H Y θ)).re := by
  simp only [Fmark, markW, markObs, ← outRefOp_mul, ← outRefOp_conjTranspose, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- At zero bias the corrected output does not depend on the hidden Paulis `H, Y` (C39: "the
`τ = 0` output does not depend on `(H, Y)`"). -/
theorem markW_tau_zero (p : ℝ) (H Y H' Y' : PIdx k) (θ : Theta2 k) :
    markW P S p 0 H Y θ = markW P S p 0 H' Y' θ := by
  simp only [markW, boxA2_tau_zero]

variable {P} in
/-- **C36(d)** (LApp [H3], `abs_Fcirc_sub_le`): for every protocol with error at most `ε` and every
hidden parameter, the circuit value of the mark test is within `2ε` of `pτ`, for every
`τ ∈ [-1, 1]` (each `τ` gives a pair of channels, so the error hypothesis applies). -/
theorem mark_circuit [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k) :
    |Fmark P S p τ H Y θ - p * τ| ≤ 2 * ε := by
  have h := observable_test hP (refEmb S) (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ)
    (basisInput_norm S false) (markObs S H Y θ)
  have key : |Fmark P S p τ H Y θ - idealFmark S hp hτ H Y θ| ≤
      2 * ‖markObs S H Y θ‖ * ε := h
  rw [mark_ideal] at key
  have hO : ‖markObs S H Y θ‖ * ε ≤ 1 * ε :=
    mul_le_mul_of_nonneg_right (norm_markObs_le S H Y θ) hP.nonneg
  linarith

variable {P} in
/-- **C36(d) (pointwise)**: same as `mark_circuit` from the single-pair error bound on
`(boxA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem mark_circuit_of_error [NeZero D] {ε p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k)
    (hP : P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
      (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    |Fmark P S p τ H Y θ - p * τ| ≤ 2 * ε := by
  have h := observable_test_of_error (refEmb S) (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) hP
    (basisInput_norm S false) (markObs S H Y θ)
  have key : |Fmark P S p τ H Y θ - idealFmark S hp hτ H Y θ| ≤
      2 * ‖markObs S H Y θ‖ * ε := h
  rw [mark_ideal] at key
  have hO : ‖markObs S H Y θ‖ * ε ≤ 1 * ε :=
    mul_le_mul_of_nonneg_right (norm_markObs_le S H Y θ) (nonneg_of_error_le hP)
  linarith

end MarkCircuit

end

end Indefinite.LC
