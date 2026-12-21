import Indefinite.LCFamily2
import Indefinite.LCInsertions
import Indefinite.LCBackward
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Regime-2 weights, part A: layouts, averaging, `USupp` and regime-2 operators (`LCWeightsA`)

First part of `LCWeights`, split off by the size rule of Tier C outline 3.2.  Consumers
import `Indefinite.LCWeights`, which imports this file and builds `WeightData`, the regime-2
derived tests/derivatives/norms and the C40 identities on top of it.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`), Appendix E (`sections/sampling.tex`,
`app:record`) and Appendix F (`sections/unequal.tex`, "When the longer list supports sampling").

**Plan.**  Tier C outline Part 5.3 (row `LCWeights`: imports `LCFamily2`, `LCInsertions`,
`LCBackward`), Part 3.3 (registers on LC's environment type) and R28 (`WeightData` must allow
LApp's transferred-inverse weights at `B`); lower-bound outline D7, D14, C40 and §5.4
(`LCWeights`).

## Contents

* Configuration abbreviations (`Env2`, `RefEnv2`, `Omega2`, `OmegaOut2`), slot subsets (`slotsA`,
  `slotsB`, `slotsLE`), `envToRefEnv`, and the three canonical register layouts (`wtEnvRegs`,
  `wtRefEnvRegs`, `wtOutRegs`; `wtOutRegs` is definitionally equal to `LCSlope.outRegs`).
* The normalized partial trace `wtAvAt` on a register, defined by the exact operator formula of
  `TC.Regs.avAt_apply` (without importing `TCRegisterOps`), with linearity, `wtAvAt_one`,
  `wtAvAt_op1`, `wtAvAt_mul_left`/`right`, and the Pauli twirls `wtAvAt_pauli_twirl` /
  `wtAvAt_pauli_twirl_erase`.
* Single-slot environment operators `wtEnvReg`, the ordinary/mark label predicates `wtOrdPart` /
  `wtMarkPart` (`wtOrdPart` matches `LAppRecord.ordPart`), projectors `wtOrdProjReg`/`wtMarkProjReg`
  and signs `wtOrdSignReg`/`wtMarkSignReg`, and their lifts to `Env2`.
* **`USupp mask`**: operators on `Env2 L k` supported only on the `u`-registers (`slotIn j`) of
  the slots with `mask j = true`, bundled as `uSuppSubalgebra L k mask : Subalgebra ℂ _`.  This
  contains both sampled single-slot weights (`LAppRecord.Cu` at `A`) and transferred-inverse
  weights/normalizers (`LAppPermSpan.transferWeight`, `transNormalizer` at `B`, R28), and yields
  `SuppLE`, disjoint-box commutation and commutation with `slotOut`.
* Definitions of the regime-2 corrections `wtCorr` (definitionally `LCAlignmentA.alignCorr`),
  projectors `wtCtrlPathProj` (definitionally `LCAlignmentA.alignCtrlPathProj`) and
  `wtCtrlBotProj`, and box derivatives `dVA_u`, `dVB_v`, `dVA_w`, `dVA_g`, `dVB_g` at `τ = 0`.

## Conventions & name hygiene

* Every top-level name avoids clashing with sibling modules (`LCAlignmentA`, `LCAlignment`,
  `LCMarks`, `LCSlopeA`, `LCSlope`, `LCFamily1`, `LCScore`), imported alongside `LCWeights` in
  `TCInterfaces`, `LCOrders` and `TCRegimeHigh`.
* Where a definition mirrors one in a non-imported sibling (`wtCorr` ↔ `alignCorr`,
  `wtCtrlPathProj` ↔ `alignCtrlPathProj`, `wtOutRegs` ↔ `outRegs`), its body is verbatim so
  downstream modules unify them by `rfl`.
* `wtAvAt` follows the block convention of `TCRegisterOpsA`: normalized partial trace on the block
  where the register holds data, identity where absent, zero on mixed blocks.

## Proof route

* `wtAvAt_one`, `wtAvAt_op1`, `wtAvAt_mul_left`, `wtAvAt_mul_right`: identical to
  `TCRegisterOpsA` (`op1_mul`, `Matrix.single_mul_single_*`, `Matrix.sum_single_one`).
* `wtAvAt_pauli_twirl`, `wtAvAt_pauli_twirl_erase`: entrywise via `LCPauli.pauli_complete` and
  `LCPauli.pauli_transpose_sandwich`.
* `wtEnvReg_one`, `wtEnvReg_mul`, `wtEnvReg_commute_of_ne`: entrywise with `Function.update_*`
  (as `LAppRecordA.envRegOp_*`).
* `USupp.mul`, `uSupp_op1_slotIn`, `uSupp_op2_slotIn`, `USupp.suppLE_envToRefEnv`,
  `USupp.commute_of_disjoint`, `USupp.commute_op1_slotOut`: entrywise using the bijection
  `c ↔ (uSkel c, uVal c)` (`uSkel_uVal_eq_iff`) and `Finset.sum_bij` on intermediate `u`-values.

Private helpers go in the namespace `Indefinite.LC.LCWeightsAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Configurations, slot subsets, and canonical register layouts -/

/-- The regime-2 environment type `Fin L → Option (Lab2 k ⊕ Lab2 k)`. -/
abbrev Env2 (L k : ℕ) : Type := TC.Env L (Lab2 k ⊕ Lab2 k)

/-- The regime-2 reference-and-environment space `Ref k × Env2 L k`. -/
abbrev RefEnv2 (L k : ℕ) : Type := Ref k × Env2 L k

/-- The regime-2 run configuration space. -/
abbrev Omega2 {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) : Type :=
  Omega P (Ref k) (Lab2 k) (Lab2 k)

/-- The regime-2 purified output configuration space. -/
abbrev OmegaOut2 {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) : Type :=
  OmegaOut P (Ref k) (Lab2 k) (Lab2 k)

/-- The slots calling box `A` (`P.pattern s = false`). -/
def slotsA {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) : Finset (Fin P.L) :=
  Finset.univ.filter fun s : Fin P.L => P.pattern s = false

/-- The slots calling box `B` (`P.pattern t = true`). -/
def slotsB {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) : Finset (Fin P.L) :=
  Finset.univ.filter fun t : Fin P.L => P.pattern t = true

/-- The slots `j ≤ s`. -/
def slotsLE (L : ℕ) (s : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => (j : ℕ) ≤ s

/-- Lift an environment-only operator to `RefEnv2 L k = Ref k × Env2 L k`. -/
def envToRefEnv {L k : ℕ} (X : CMatrix (Env2 L k)) : CMatrix (RefEnv2 L k) :=
  (1 : CMatrix (Ref k)) ⊗ₖ X

section EnvToRefEnvLemmas

variable {L k : ℕ}

@[simp] theorem envToRefEnv_zero : envToRefEnv (L := L) (k := k) 0 = 0 := by
  simp [envToRefEnv]

theorem envToRefEnv_one : envToRefEnv (L := L) (k := k) 1 = 1 := by
  rw [envToRefEnv, Matrix.one_kronecker_one]

theorem envToRefEnv_add (X Y : CMatrix (Env2 L k)) :
    envToRefEnv (X + Y) = envToRefEnv X + envToRefEnv Y := by
  simp [envToRefEnv, Matrix.kronecker_add]

theorem envToRefEnv_smul (z : ℂ) (X : CMatrix (Env2 L k)) :
    envToRefEnv (z • X) = z • envToRefEnv X := by
  simp [envToRefEnv, Matrix.kronecker_smul]

theorem envToRefEnv_sub (X Y : CMatrix (Env2 L k)) :
    envToRefEnv (X - Y) = envToRefEnv X - envToRefEnv Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y, envToRefEnv_add, envToRefEnv_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem envToRefEnv_sum {ι : Type*} (s : Finset ι) (X : ι → CMatrix (Env2 L k)) :
    envToRefEnv (∑ i ∈ s, X i) = ∑ i ∈ s, envToRefEnv (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [envToRefEnv_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, envToRefEnv_add, ih]

theorem envToRefEnv_mul (X Y : CMatrix (Env2 L k)) :
    envToRefEnv (X * Y) = envToRefEnv X * envToRefEnv Y := by
  rw [envToRefEnv, envToRefEnv, envToRefEnv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem envToRefEnv_conjTranspose (X : CMatrix (Env2 L k)) :
    (envToRefEnv X)ᴴ = envToRefEnv Xᴴ := by
  rw [envToRefEnv, envToRefEnv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem envToRefEnv_isHermitian {X : CMatrix (Env2 L k)} (hX : X.IsHermitian) :
    (envToRefEnv X).IsHermitian := by
  show (envToRefEnv X)ᴴ = envToRefEnv X
  rw [envToRefEnv_conjTranspose, hX.eq]

theorem indepH'_envToRefEnv (X : CMatrix (Env2 L k)) : IndepH' (envToRefEnv X) := by
  have h : (1 : CMatrix (Ref k)) =
      (1 : CMatrix (Fin 2)) ⊗ₖ ((1 : CMatrix (TC.Dat k)) ⊗ₖ (1 : CMatrix (Fin 2))) := by
    simp only [Matrix.one_kronecker_one]
  rw [envToRefEnv, h]
  exact indepH'_kron 1 1 X

end EnvToRefEnvLemmas

namespace LCWeightsAAux

def envLens (L k : ℕ) : TC.Addr L → TC.Lens (Env2 L k) (TC.Dat k)
  | .out => TC.Lens.empty
  | .ref => TC.Lens.empty
  | .slotIn s => TC.slotInLens s
  | .slotOut s => TC.slotOutLens s

theorem envLens_lawful (L k : ℕ) (a : TC.Addr L) : (envLens L k a).Lawful := by
  cases a with
  | out => exact TC.Lens.Lawful.empty
  | ref => exact TC.Lens.Lawful.empty
  | slotIn s => exact TC.slotInLens_lawful s
  | slotOut s => exact TC.slotOutLens_lawful s

theorem envLens_indep (L k : ℕ) (a b : TC.Addr L) (hab : a ≠ b) :
    (envLens L k a).Indep (envLens L k b) := by
  cases a with
  | out => exact TC.Lens.indep_empty _
  | ref => exact TC.Lens.indep_empty _
  | slotIn s =>
    cases b with
    | out => exact (TC.Lens.indep_empty _).symm
    | ref => exact (TC.Lens.indep_empty _).symm
    | slotIn t => exact TC.Lens.indep_pi_of_ne (fun h => hab (congrArg TC.Addr.slotIn h)) _ _
    | slotOut t =>
      by_cases hst : s = t
      · subst hst
        exact (TC.HasData.indep (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.pi s
      · exact TC.Lens.indep_pi_of_ne hst _ _
  | slotOut s =>
    cases b with
    | out => exact (TC.Lens.indep_empty _).symm
    | ref => exact (TC.Lens.indep_empty _).symm
    | slotIn t =>
      by_cases hst : s = t
      · subst hst
        exact ((TC.HasData.indep (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.pi s).symm
      · exact TC.Lens.indep_pi_of_ne hst _ _
    | slotOut t => exact TC.Lens.indep_pi_of_ne (fun h => hab (congrArg TC.Addr.slotOut h)) _ _

end LCWeightsAAux

/-- The register layout on `Env2 L k` (`slotIn s = u_s`, `slotOut s = v_s`). -/
def wtEnvRegs (L k : ℕ) : TC.Regs (Env2 L k) L k where
  lens := LCWeightsAAux.envLens L k
  lawful := LCWeightsAAux.envLens_lawful L k
  indep := LCWeightsAAux.envLens_indep L k

/-- The reference data lens `R` on `Ref k` (definitionally `LCSlope.refDataLens k`). -/
def wtRefDataLens (k : ℕ) : TC.Lens (Ref k) (TC.Dat k) :=
  ((TC.Lens.whole : TC.Lens (TC.Dat k) (TC.Dat k)).fst (β := Fin 2)).snd (α := Fin 2)

/-- The output data lens `F` on `(Fin 2 × Fin D) × Junk` (definitionally
`LCSlope.outDataLens S`). -/
def wtOutDataLens {k D : ℕ} {Junk : Type*} (S : TC.Sectors k D) :
    TC.Lens ((Fin 2 × Fin D) × Junk) (TC.Dat k) :=
  (S.lens.snd (α := Fin 2)).fst (β := Junk)

/-- The canonical register layout on `RefEnv2 L k`: `ref` is `R`, `slotIn s` is `u_s`, `slotOut s`
is `v_s`. -/
def wtRefEnvRegs (L k : ℕ) : TC.Regs (RefEnv2 L k) L k :=
  TC.Regs.refEnv (wtRefDataLens k) TC.Lens.Lawful.whole.fst.snd

/-- The canonical register layout on `OmegaOut2 P k` (definitionally `LCSlope.outRegs P S`). -/
def wtOutRegs {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) :
    TC.Regs (OmegaOut2 P k) P.L k :=
  TC.Regs.cfg (wtOutDataLens S) (wtRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd

section RegBridges

variable {k D L : ℕ}

theorem wtRefEnvRegs_op1_slotIn (s : Fin L) (A : CMatrix (TC.Dat k)) :
    (wtRefEnvRegs L k).op1 (.slotIn s) A = envToRefEnv ((wtEnvRegs L k).op1 (.slotIn s) A) :=
  TC.Regs.refEnv_op1_slotIn (wtRefDataLens k) TC.Lens.Lawful.whole.fst.snd s A

theorem wtRefEnvRegs_op1_slotOut (s : Fin L) (A : CMatrix (TC.Dat k)) :
    (wtRefEnvRegs L k).op1 (.slotOut s) A = envToRefEnv ((wtEnvRegs L k).op1 (.slotOut s) A) :=
  TC.Regs.refEnv_op1_slotOut (wtRefDataLens k) TC.Lens.Lawful.whole.fst.snd s A

theorem wtRefEnvRegs_op1_ref_comm_envToRefEnv (A : CMatrix (TC.Dat k)) (X : CMatrix (Env2 L k)) :
    Commute ((wtRefEnvRegs L k).op1 .ref A) (envToRefEnv X) := by
  show (wtRefEnvRegs L k).op1 .ref A * envToRefEnv X = envToRefEnv X * (wtRefEnvRegs L k).op1 .ref A
  simp only [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, envToRefEnv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

theorem wtOutRegs_op1_of_ne_out (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {a : TC.Addr P.L} (ha : a ≠ .out) (A : CMatrix (TC.Dat k)) :
    (wtOutRegs P S).op1 a A = lift P ((wtRefEnvRegs P.L k).op1 a A) :=
  TC.Regs.cfg_op1_of_ne_out (wtOutDataLens S) (wtRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd ha A

theorem wtOutRegs_op2_of_ne_out (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {a b : TC.Addr P.L} (ha : a ≠ .out) (hb : b ≠ .out)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    (wtOutRegs P S).op2 a b B = lift P ((wtRefEnvRegs P.L k).op2 a b B) :=
  TC.Regs.cfg_op2_of_ne_out (wtOutDataLens S) (wtRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd ha hb B

theorem wtOutRegs_op1_out_comm_lift (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) (X : CMatrix (RefEnv2 P.L k)) :
    Commute ((wtOutRegs P S).op1 .out A) (lift P X) := by
  show (wtOutRegs P S).op1 .out A * lift P X = lift P X * (wtOutRegs P S).op1 .out A
  simp only [wtOutRegs, TC.Regs.cfg_op1_out, lift, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

end RegBridges

/-! ### Normalized partial trace `wtAvAt` (matching `TC.Regs.avAt_apply`) -/

section WtAvAt

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)

/-- Normalized partial trace on register `a`, matching `TC.Regs.avAt_apply` identically (block
convention: `I_a / 2^k ⊗ Tr_a X` where `a` holds data, identity where `a` is absent, zero on mixed
blocks). -/
def wtAvAt (a : TC.Addr L) (X : CMatrix Ω) : CMatrix Ω :=
  (2 ^ k : ℂ)⁻¹ • (∑ v : TC.Dat k, ∑ w : TC.Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) +
    (1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)

theorem wtAvAt_zero (a : TC.Addr L) : wtAvAt ℛ a 0 = 0 := by
  simp [wtAvAt]

theorem wtAvAt_add (a : TC.Addr L) (X Y : CMatrix Ω) :
    wtAvAt ℛ a (X + Y) = wtAvAt ℛ a X + wtAvAt ℛ a Y := by
  simp only [wtAvAt, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  abel

theorem wtAvAt_sub (a : TC.Addr L) (X Y : CMatrix Ω) :
    wtAvAt ℛ a (X - Y) = wtAvAt ℛ a X - wtAvAt ℛ a Y := by
  simp only [wtAvAt, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub]
  abel

theorem wtAvAt_smul (a : TC.Addr L) (z : ℂ) (X : CMatrix Ω) :
    wtAvAt ℛ a (z • X) = z • wtAvAt ℛ a X := by
  simp only [wtAvAt, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_add]
  rw [smul_comm]

theorem wtAvAt_sum {ι : Type*} (a : TC.Addr L) (s : Finset ι) (X : ι → CMatrix Ω) :
    wtAvAt ℛ a (∑ i ∈ s, X i) = ∑ i ∈ s, wtAvAt ℛ a (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wtAvAt_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, wtAvAt_add, ih]

namespace LCWeightsAAux

section AvAtHelpers

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)

private theorem P_mul (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    ℛ.op1 a 1 * ℛ.op1 a A = ℛ.op1 a A := by
  rw [← ℛ.op1_mul, Matrix.one_mul]

private theorem mul_P (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    ℛ.op1 a A * ℛ.op1 a 1 = ℛ.op1 a A := by
  rw [← ℛ.op1_mul, Matrix.mul_one]

private theorem Q_mul (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    (1 - ℛ.op1 a 1) * ℛ.op1 a A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, P_mul ℛ a A, sub_self]

private theorem mul_Q (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    ℛ.op1 a A * (1 - ℛ.op1 a 1) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_P ℛ a A, sub_self]

private theorem Q_mul_Q (a : TC.Addr L) :
    (1 - ℛ.op1 a 1) * (1 - ℛ.op1 a 1) = (1 - ℛ.op1 a 1 : CMatrix Ω) := by
  rw [Matrix.sub_mul, Matrix.one_mul, mul_Q ℛ a 1, sub_zero]

private theorem E_mul_E_same (a : TC.Addr L) (v w w' : TC.Dat k) :
    ℛ.op1 a (Matrix.single v w 1) * ℛ.op1 a (Matrix.single w w' 1) =
      ℛ.op1 a (Matrix.single v w' 1) := by
  rw [← ℛ.op1_mul, Matrix.single_mul_single_same, mul_one]

omit [Fintype Ω] in
private theorem sum_E_diag (a : TC.Addr L) :
    ∑ v : TC.Dat k, ℛ.op1 a (Matrix.single v v (1 : ℂ)) = ℛ.op1 a 1 := by
  rw [← ℛ.op1_sum a Finset.univ (fun v => Matrix.single v v (1 : ℂ)), Matrix.sum_single_one]

omit [Fintype Ω] in
private theorem op1_eq_sum (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    ℛ.op1 a A = ∑ x : TC.Dat k, ∑ y : TC.Dat k, A x y • ℛ.op1 a (Matrix.single x y 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  rw [ℛ.op1_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ℛ.op1_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← ℛ.op1_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem sum_const_dat {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : M) :
    ∑ _w : TC.Dat k, x = (2 ^ k : ℂ) • x := by
  rw [Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
    Nat.cast_ofNat]

omit [DecidableEq Ω] in
private theorem sandwich_mul_left {M B C X : CMatrix Ω} (hB : Commute M B) :
    B * (M * X) * C = M * (B * X * C) := by
  rw [← Matrix.mul_assoc B M X, ← hB.eq, Matrix.mul_assoc M B X, Matrix.mul_assoc M (B * X) C]

omit [DecidableEq Ω] in
private theorem sandwich_mul_right {M B C X : CMatrix Ω} (hC : Commute M C) :
    B * (X * M) * C = B * X * C * M := by
  rw [Matrix.mul_assoc B (X * M) C, Matrix.mul_assoc X M C, hC.eq, ← Matrix.mul_assoc X C M,
    ← Matrix.mul_assoc B (X * C) M, ← Matrix.mul_assoc B X C]

end AvAtHelpers

end LCWeightsAAux

theorem wtAvAt_one (a : TC.Addr L) : wtAvAt ℛ a 1 = 1 := by
  rw [wtAvAt, Matrix.mul_one, LCWeightsAAux.Q_mul_Q]
  simp only [Matrix.mul_one, LCWeightsAAux.E_mul_E_same, LCWeightsAAux.sum_const_dat,
    ← Finset.smul_sum, LCWeightsAAux.sum_E_diag, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul, add_sub_cancel]

theorem wtAvAt_op1 (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    wtAvAt ℛ a (ℛ.op1 a A) = (A.trace / 2 ^ k) • ℛ.op1 a 1 := by
  rw [wtAvAt, LCWeightsAAux.Q_mul, Matrix.zero_mul, add_zero]
  have hterm : ∀ v w : TC.Dat k,
      ℛ.op1 a (Matrix.single v w 1) * ℛ.op1 a A * ℛ.op1 a (Matrix.single w v 1) =
        A w w • ℛ.op1 a (Matrix.single v v 1) := by
    intro v w
    rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.single_mul_mul_single, one_mul, mul_one, ← ℛ.op1_smul,
      Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [hterm, ← Finset.sum_smul, ← Finset.smul_sum, LCWeightsAAux.sum_E_diag, smul_smul]
  rw [div_eq_inv_mul]
  rfl

theorem wtAvAt_mul_left {a : TC.Addr L} {M : CMatrix Ω} (hM : ∀ A, Commute M (ℛ.op1 a A))
    (X : CMatrix Ω) : wtAvAt ℛ a (M * X) = M * wtAvAt ℛ a X := by
  have hQ : Commute M (1 - ℛ.op1 a 1) := (Commute.one_right M).sub_right (hM 1)
  rw [wtAvAt, wtAvAt, Matrix.mul_add, Matrix.mul_smul, LCWeightsAAux.sandwich_mul_left hQ]
  simp only [Matrix.mul_sum, LCWeightsAAux.sandwich_mul_left (hM _)]

theorem wtAvAt_mul_right {a : TC.Addr L} {M : CMatrix Ω} (hM : ∀ A, Commute M (ℛ.op1 a A))
    (X : CMatrix Ω) : wtAvAt ℛ a (X * M) = wtAvAt ℛ a X * M := by
  have hQ : Commute M (1 - ℛ.op1 a 1) := (Commute.one_right M).sub_right (hM 1)
  rw [wtAvAt, wtAvAt, Matrix.add_mul, Matrix.smul_mul, LCWeightsAAux.sandwich_mul_right hQ]
  simp only [Matrix.sum_mul, LCWeightsAAux.sandwich_mul_right (hM _)]

/-- Pauli twirl on register `a`: `N⁻¹ ∑_P P_a X P_a = av_a(X) · P_a`. -/
theorem wtAvAt_pauli_twirl (a : TC.Addr L) (X : CMatrix Ω) :
    (4 ^ k : ℂ)⁻¹ • ∑ P : PIdx k, ℛ.op1 a (pauli P) * X * ℛ.op1 a (pauli P) =
      wtAvAt ℛ a X * ℛ.op1 a 1 := by
  have hL : ∑ P : PIdx k, ℛ.op1 a (pauli P) * X * ℛ.op1 a (pauli P) =
      (2 ^ k : ℂ) • ∑ v : TC.Dat k, ∑ w : TC.Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1) := by
    have hexp : ∀ P : PIdx k,
        ℛ.op1 a (pauli P) * X * ℛ.op1 a (pauli P) =
          ∑ x : TC.Dat k, ∑ y : TC.Dat k, ∑ x' : TC.Dat k, ∑ y' : TC.Dat k,
            (pauli P x y * pauli P x' y') •
              (ℛ.op1 a (Matrix.single x y 1) * X * ℛ.op1 a (Matrix.single x' y' 1)) := by
      intro P
      have hP := LCWeightsAAux.op1_eq_sum ℛ a (pauli P)
      calc ℛ.op1 a (pauli P) * X * ℛ.op1 a (pauli P)
          = (∑ x, ∑ y, pauli P x y • ℛ.op1 a (Matrix.single x y 1)) * X *
              (∑ x', ∑ y', pauli P x' y' • ℛ.op1 a (Matrix.single x' y' 1)) := by
            conv_lhs => rw [hP]
        _ = ∑ x, ∑ y, ∑ x', ∑ y',
              (pauli P x y * pauli P x' y') •
                (ℛ.op1 a (Matrix.single x y 1) * X * ℛ.op1 a (Matrix.single x' y' 1)) := by
            rw [Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [mul_comm]
    simp_rw [hexp]
    calc ∑ P : PIdx k, ∑ x : TC.Dat k, ∑ y : TC.Dat k, ∑ x' : TC.Dat k, ∑ y' : TC.Dat k,
            (pauli P x y * pauli P x' y') •
              (ℛ.op1 a (Matrix.single x y 1) * X * ℛ.op1 a (Matrix.single x' y' 1))
        = ∑ x : TC.Dat k, ∑ y : TC.Dat k, ∑ x' : TC.Dat k, ∑ y' : TC.Dat k,
            (∑ P : PIdx k, pauli P x y * pauli P x' y') •
              (ℛ.op1 a (Matrix.single x y 1) * X * ℛ.op1 a (Matrix.single x' y' 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => by rw [Finset.sum_smul]
      _ = ∑ x : TC.Dat k, ∑ y : TC.Dat k,
            (2 ^ k : ℂ) • (ℛ.op1 a (Matrix.single x y 1) * X * ℛ.op1 a (Matrix.single y x 1)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single x]
            · rw [pauli_complete]; simp
            · intro y' _ hy'
              rw [pauli_complete]; simp [Ne.symm hy']
            · intro h; exact absurd (Finset.mem_univ x) h
          · intro x' _ hx'
            refine Finset.sum_eq_zero fun y' _ => ?_
            rw [pauli_complete]; simp [Ne.symm hx']
          · intro h; exact absurd (Finset.mem_univ y) h
      _ = (2 ^ k : ℂ) • ∑ v : TC.Dat k, ∑ w : TC.Dat k,
            ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1) := by
          simp only [Finset.smul_sum]
  have hinv : (4 ^ k : ℂ)⁻¹ * 2 ^ k = (2 ^ k : ℂ)⁻¹ := by
    rw [show (4 : ℂ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num,
      mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), mul_one]
  rw [hL, smul_smul, hinv, wtAvAt, Matrix.add_mul,
    Matrix.mul_assoc _ _ (ℛ.op1 a 1), LCWeightsAAux.Q_mul, Matrix.mul_zero, add_zero,
    Matrix.smul_mul]
  refine congrArg ((2 ^ k : ℂ)⁻¹ • ·) ?_
  simp only [Matrix.sum_mul, Matrix.mul_assoc, LCWeightsAAux.mul_P]

/-- Transposed Pauli twirl over `H ≠ I` on register `a` (for `LAppCalibration` and `calib_u`):
`N⁻¹ ∑_{H ≠ I} Hᵀ_a X Hᵀ_a = av_a(X) · P_a - N⁻¹ (P_a X P_a)`. -/
theorem wtAvAt_pauli_twirl_erase (a : TC.Addr L) (X : CMatrix Ω) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        ℛ.op1 a (pauli H)ᵀ * X * ℛ.op1 a (pauli H)ᵀ =
      wtAvAt ℛ a X * ℛ.op1 a 1 - (4 ^ k : ℂ)⁻¹ • (ℛ.op1 a 1 * X * ℛ.op1 a 1) := by
  have htr : ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        ℛ.op1 a (pauli H)ᵀ * X * ℛ.op1 a (pauli H)ᵀ =
      ∑ H ∈ Finset.univ.erase (0 : PIdx k), ℛ.op1 a (pauli H) * X * ℛ.op1 a (pauli H) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    have hs : ((-1 : ℂ) ^ wt H.1 H.2) * (-1 : ℂ) ^ wt H.1 H.2 = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [pauli_transpose, ℛ.op1_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul]
  rw [htr, ← wtAvAt_pauli_twirl ℛ a X,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : PIdx k))]
  simp only [pauli_zero, smul_add, add_sub_cancel_left]

end WtAvAt

/-! ### Ordinary and mark single-slot operators -/

section SlotLabels

variable {L k : ℕ}

/-- Ordinary label extractor (matches `LAppRecord.ordPart`): `some (b, f, u, v)` for `ord f u v` of
box `A` (`false`) or `B` (`true`), `none` otherwise. -/
def wtOrdPart : Option (Lab2 k ⊕ Lab2 k) → Option (Bool × Fin 2 × TC.Dat k × TC.Dat k)
  | some (Sum.inl (.ord f u v)) => some (false, f, u, v)
  | some (Sum.inr (.ord f u v)) => some (true, f, u, v)
  | _ => none

/-- Mark label extractor (matches `LCMarks.isMarkReg`): `some (f, u, v)` for `A`'s mark
`Sum.inl (.mark f u v)`, `none` otherwise. -/
def wtMarkPart : Option (Lab2 k ⊕ Lab2 k) → Option (Fin 2 × TC.Dat k × TC.Dat k)
  | some (Sum.inl (.mark f u v)) => some (f, u, v)
  | _ => none

variable (k) in
/-- Single-register projector onto the ordinary labels (matches `LAppRecord.ordProj k`). -/
def wtOrdProjReg : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun c => if (wtOrdPart c).isSome then 1 else 0

variable (k) in
/-- Single-register projector onto the mark labels of box `A`. -/
def wtMarkProjReg : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun c => if (wtMarkPart c).isSome then 1 else 0

variable (k) in
/-- Single-register flip sign on ordinary labels (`x_s` at `A`, `y_t` at `B`; `0` off ordinary
labels). -/
def wtOrdSignReg : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun c =>
    match wtOrdPart c with
    | some (_, f, _, _) => (flowSign f : ℂ)
    | none => 0

variable (k) in
/-- Single-register flip sign on mark labels (`Π^mark x_s`; `0` off mark labels). -/
def wtMarkSignReg : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun c =>
    match wtMarkPart c with
    | some (f, _, _) => (flowSign f : ℂ)
    | none => 0

theorem wtOrdProjReg_isHermitian : (wtOrdProjReg k).IsHermitian := by
  show (wtOrdProjReg k)ᴴ = wtOrdProjReg k
  rw [wtOrdProjReg, Matrix.diagonal_conjTranspose]
  congr 1; funext c; simp only [Pi.star_apply]; split_ifs <;> simp

theorem wtOrdProjReg_mul_self : wtOrdProjReg k * wtOrdProjReg k = wtOrdProjReg k := by
  rw [wtOrdProjReg, Matrix.diagonal_mul_diagonal]
  congr 1; funext c; split_ifs <;> simp

theorem wtMarkProjReg_isHermitian : (wtMarkProjReg k).IsHermitian := by
  show (wtMarkProjReg k)ᴴ = wtMarkProjReg k
  rw [wtMarkProjReg, Matrix.diagonal_conjTranspose]
  congr 1; funext c; simp only [Pi.star_apply]; split_ifs <;> simp

theorem wtMarkProjReg_mul_self : wtMarkProjReg k * wtMarkProjReg k = wtMarkProjReg k := by
  rw [wtMarkProjReg, Matrix.diagonal_mul_diagonal]
  congr 1; funext c; split_ifs <;> simp

theorem wtOrdProjReg_mul_wtMarkProjReg : wtOrdProjReg k * wtMarkProjReg k = 0 := by
  rw [wtOrdProjReg, wtMarkProjReg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; funext c
  rcases c with _ | l
  · simp [wtOrdPart, wtMarkPart]
  · rcases l with l | l <;> cases l <;> simp [wtOrdPart, wtMarkPart]

theorem wtOrdSignReg_isHermitian : (wtOrdSignReg k).IsHermitian := by
  show (wtOrdSignReg k)ᴴ = wtOrdSignReg k
  rw [wtOrdSignReg, Matrix.diagonal_conjTranspose]
  congr 1; funext c; simp only [Pi.star_apply]
  cases wtOrdPart c <;> simp

theorem wtOrdSignReg_mul_self : wtOrdSignReg k * wtOrdSignReg k = wtOrdProjReg k := by
  rw [wtOrdSignReg, wtOrdProjReg, Matrix.diagonal_mul_diagonal]
  congr 1; funext c
  cases h : wtOrdPart c with
  | none => simp
  | some q =>
    simp only [Option.isSome_some, ↓reduceIte]
    exact_mod_cast flowSign_mul_self q.2.1

theorem wtMarkSignReg_isHermitian : (wtMarkSignReg k).IsHermitian := by
  show (wtMarkSignReg k)ᴴ = wtMarkSignReg k
  rw [wtMarkSignReg, Matrix.diagonal_conjTranspose]
  congr 1; funext c; simp only [Pi.star_apply]
  cases wtMarkPart c <;> simp

theorem wtMarkSignReg_mul_self : wtMarkSignReg k * wtMarkSignReg k = wtMarkProjReg k := by
  rw [wtMarkSignReg, wtMarkProjReg, Matrix.diagonal_mul_diagonal]
  congr 1; funext c
  cases h : wtMarkPart c with
  | none => simp
  | some q =>
    simp only [Option.isSome_some, ↓reduceIte]
    exact_mod_cast flowSign_mul_self q.1

/-- Apply a single-slot matrix `M` on environment register `j` of `Env2 L k` (identity on all
other slots). -/
def wtEnvReg (j : Fin L) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) : CMatrix (Env2 L k) :=
  Matrix.of fun κ' κ =>
    if Function.update κ' j none = Function.update κ j none then M (κ' j) (κ j) else 0

theorem wtEnvReg_apply (j : Fin L) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) (κ' κ : Env2 L k) :
    wtEnvReg j M κ' κ =
      if Function.update κ' j none = Function.update κ j none then M (κ' j) (κ j) else 0 :=
  rfl

namespace LCWeightsAAux

private theorem eq_iff_update_none_and_apply {L k : ℕ} {j : Fin L} {κ' κ : Env2 L k} :
    (Function.update κ' j none = Function.update κ j none ∧ κ' j = κ j) ↔ κ' = κ := by
  constructor
  · rintro ⟨hu, hj⟩
    funext i
    by_cases hi : i = j
    · subst hi; exact hj
    · have := congrFun hu i
      simpa [Function.update_of_ne hi] using this
  · rintro rfl; exact ⟨rfl, rfl⟩

private theorem update_none_update_eq {L k : ℕ} (j : Fin L) (κ : Env2 L k)
    (c : Option (Lab2 k ⊕ Lab2 k)) :
    Function.update (Function.update κ j c) j none = Function.update κ j none := by
  simp [Function.update_idem]

private theorem update_none_eq_iff_eq_update {L k : ℕ} {j : Fin L} {κ κ' : Env2 L k} :
    Function.update κ' j none = Function.update κ j none ↔ κ' = Function.update κ j (κ' j) := by
  constructor
  · intro h
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · have := congrFun h i
      simpa [Function.update_of_ne hi] using this
  · intro h
    rw [h, update_none_update_eq]

end LCWeightsAAux

theorem wtEnvReg_one (j : Fin L) : wtEnvReg (L := L) (k := k) j 1 = 1 := by
  ext κ' κ
  rw [wtEnvReg_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : Function.update κ' j none = Function.update κ j none
  · rw [if_pos h]
    have hiff : κ' j = κ j ↔ κ' = κ := by
      rw [← LCWeightsAAux.eq_iff_update_none_and_apply (j := j)]
      exact ⟨fun hj => ⟨h, hj⟩, And.right⟩
    simp only [hiff]
  · rw [if_neg h, if_neg (fun heq => h (by rw [heq]))]

theorem wtEnvReg_mul (j : Fin L) (M N : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    wtEnvReg (L := L) j (M * N) = wtEnvReg j M * wtEnvReg j N := by
  ext κ' κ
  rw [wtEnvReg_apply, Matrix.mul_apply]
  by_cases h : Function.update κ' j none = Function.update κ j none
  · rw [if_pos h, Matrix.mul_apply]
    refine Fintype.sum_of_injective
      (fun c : Option (Lab2 k ⊕ Lab2 k) => Function.update κ j c) ?_
      (fun c => M (κ' j) c * N c (κ j))
      (fun κ'' => wtEnvReg j M κ' κ'' * wtEnvReg j N κ'' κ) ?_ ?_
    · intro c₁ c₂ heq
      have := congrFun heq j
      simpa using this
    · intro κ'' hnot
      have hne : Function.update κ'' j none ≠ Function.update κ j none := by
        intro heq
        apply hnot
        exact ⟨κ'' j, (LCWeightsAAux.update_none_eq_iff_eq_update.mp heq).symm⟩
      dsimp only
      rw [wtEnvReg_apply, wtEnvReg_apply, if_neg hne, mul_zero]
    · intro c
      dsimp only
      rw [wtEnvReg_apply, wtEnvReg_apply, LCWeightsAAux.update_none_update_eq, if_pos h,
        if_pos rfl, Function.update_self]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun κ'' _ => ?_).symm
    dsimp only
    rw [wtEnvReg_apply, wtEnvReg_apply]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) h
    · simp
    · simp
    · simp

theorem wtEnvReg_conjTranspose (j : Fin L) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    (wtEnvReg (L := L) j M)ᴴ = wtEnvReg j Mᴴ := by
  ext κ' κ
  simp only [Matrix.conjTranspose_apply, wtEnvReg_apply]
  have hiff : (Function.update κ j none = Function.update κ' j none) ↔
      (Function.update κ' j none = Function.update κ j none) := eq_comm
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

theorem wtEnvReg_commute_of_ne {j j' : Fin L} (h : j ≠ j')
    (M N : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    Commute (wtEnvReg (L := L) j M) (wtEnvReg j' N) := by
  show wtEnvReg j M * wtEnvReg j' N = wtEnvReg j' N * wtEnvReg j M
  have hprod : ∀ {a b : Fin L} (_ : a ≠ b) (A B : CMatrix (Option (Lab2 k ⊕ Lab2 k)))
      (κ' κ : Env2 L k),
      (wtEnvReg a A * wtEnvReg b B) κ' κ =
        if ∀ i, i ≠ a → i ≠ b → κ' i = κ i then A (κ' a) (κ a) * B (κ' b) (κ b) else 0 := by
    intro a b hab A B κ' κ
    rw [Matrix.mul_apply]
    by_cases hrest : ∀ i, i ≠ a → i ≠ b → κ' i = κ i
    · rw [if_pos hrest, Finset.sum_eq_single (Function.update κ' a (κ a))]
      · rw [wtEnvReg_apply, wtEnvReg_apply, LCWeightsAAux.update_none_update_eq, if_pos rfl]
        have h2 : Function.update (Function.update κ' a (κ a)) b none = Function.update κ b none := by
          funext i
          by_cases hib : i = b
          · subst hib; simp
          · by_cases hia : i = a
            · subst hia; simp [Function.update_of_ne hab]
            · simp [Function.update_of_ne hib, Function.update_of_ne hia, hrest i hia hib]
        rw [if_pos h2, Function.update_self, Function.update_of_ne (Ne.symm hab)]
      · intro κ'' _ hne
        rw [wtEnvReg_apply, wtEnvReg_apply]
        split_ifs with h1 h2
        · exfalso; apply hne; funext i
          by_cases hia : i = a
          · subst hia
            have := congrFun h2 i
            simpa [Function.update_of_ne hab] using this
          · have := congrFun h1 i
            simpa [Function.update_of_ne hia] using this.symm
        · simp
        · simp
        · simp
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · rw [if_neg hrest]
      refine Finset.sum_eq_zero fun κ'' _ => ?_
      rw [wtEnvReg_apply, wtEnvReg_apply]
      split_ifs with h1 h2
      · exfalso; apply hrest; intro i hia hib
        have e1 := congrFun h1 i
        have e2 := congrFun h2 i
        simp only [Function.update_of_ne hia] at e1
        simp only [Function.update_of_ne hib] at e2
        exact e1.trans e2
      · simp
      · simp
      · simp
  ext κ' κ
  rw [hprod h M N κ' κ, hprod (Ne.symm h) N M κ' κ]
  by_cases hrest : ∀ i, i ≠ j → i ≠ j' → κ' i = κ i
  · rw [if_pos hrest, if_pos (fun i h1 h2 => hrest i h2 h1), mul_comm]
  · rw [if_neg hrest, if_neg (fun h' => hrest (fun i h1 h2 => h' i h2 h1))]

/-- Ordinary-label projector at slot `j` on `Env2 L k`. -/
def wtOrdProjEnv (j : Fin L) : CMatrix (Env2 L k) := wtEnvReg j (wtOrdProjReg k)

/-- Mark-label projector at slot `j` on `Env2 L k`. -/
def wtMarkProjEnv (j : Fin L) : CMatrix (Env2 L k) := wtEnvReg j (wtMarkProjReg k)

/-- Ordinary-label flip sign (`x_s` at `A`, `y_t` at `B`) at slot `j` on `Env2 L k`. -/
def wtOrdSignEnv (j : Fin L) : CMatrix (Env2 L k) := wtEnvReg j (wtOrdSignReg k)

/-- Mark-label flip sign (`Π^mark x_s`) at slot `j` on `Env2 L k`. -/
def wtMarkSignEnv (j : Fin L) : CMatrix (Env2 L k) := wtEnvReg j (wtMarkSignReg k)

theorem wtOrdProjEnv_isHermitian (j : Fin L) : (wtOrdProjEnv (L := L) (k := k) j).IsHermitian := by
  show (wtEnvReg j (wtOrdProjReg k))ᴴ = wtEnvReg j (wtOrdProjReg k)
  rw [wtEnvReg_conjTranspose, wtOrdProjReg_isHermitian.eq]

theorem wtMarkProjEnv_isHermitian (j : Fin L) :
    (wtMarkProjEnv (L := L) (k := k) j).IsHermitian := by
  show (wtEnvReg j (wtMarkProjReg k))ᴴ = wtEnvReg j (wtMarkProjReg k)
  rw [wtEnvReg_conjTranspose, wtMarkProjReg_isHermitian.eq]

theorem wtOrdSignEnv_isHermitian (j : Fin L) : (wtOrdSignEnv (L := L) (k := k) j).IsHermitian := by
  show (wtEnvReg j (wtOrdSignReg k))ᴴ = wtEnvReg j (wtOrdSignReg k)
  rw [wtEnvReg_conjTranspose, wtOrdSignReg_isHermitian.eq]

theorem wtMarkSignEnv_isHermitian (j : Fin L) :
    (wtMarkSignEnv (L := L) (k := k) j).IsHermitian := by
  show (wtEnvReg j (wtMarkSignReg k))ᴴ = wtEnvReg j (wtMarkSignReg k)
  rw [wtEnvReg_conjTranspose, wtMarkSignReg_isHermitian.eq]

end SlotLabels

/-! ### `USupp`: input-register support on a subset of slots (R28) -/

section USuppSec

variable {L k : ℕ}

/-- Everything in a single-slot configuration except the `u`-register value (keeps `none`,
`inl`/`inr`, `ord`/`mark`/`bot`/`unused`, flip bit `f`, and `v`-register value). -/
def uSkel : Option (Lab2 k ⊕ Lab2 k) → Option (Lab2 k ⊕ Lab2 k)
  | some (Sum.inl (.ord f _ v)) => some (Sum.inl (.ord f 0 v))
  | some (Sum.inl (.mark f _ v)) => some (Sum.inl (.mark f 0 v))
  | some (Sum.inr (.ord f _ v)) => some (Sum.inr (.ord f 0 v))
  | some (Sum.inr (.mark f _ v)) => some (Sum.inr (.mark f 0 v))
  | c => c

/-- The `u`-register value of a single-slot configuration (`none` on blank, `bot`, `unused`). -/
def uVal : Option (Lab2 k ⊕ Lab2 k) → Option (TC.Dat k)
  | some (Sum.inl (.ord _ u _)) => some u
  | some (Sum.inl (.mark _ u _)) => some u
  | some (Sum.inr (.ord _ u _)) => some u
  | some (Sum.inr (.mark _ u _)) => some u
  | _ => none

theorem uSkel_uVal_eq_iff (c c' : Option (Lab2 k ⊕ Lab2 k)) :
    (uSkel c = uSkel c' ∧ uVal c = uVal c') ↔ c = c' := by
  constructor
  · rintro ⟨hs, hv⟩
    rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
    · rfl
    · cases l' <;> simp_all [uSkel]
    · cases l' <;> simp_all [uSkel]
    · cases l <;> simp_all [uSkel]
    · cases l <;> cases l' <;> simp_all [uSkel, uVal]
    · cases l <;> cases l' <;> simp_all [uSkel]
    · cases l <;> simp_all [uSkel]
    · cases l <;> cases l' <;> simp_all [uSkel]
    · cases l <;> cases l' <;> simp_all [uSkel, uVal]
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- The mask of slots `j ≤ i` calling the same box as slot `i`. -/
def boxMask {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (i : Fin P.L) : Fin P.L → Bool :=
  fun j => decide ((j : ℕ) ≤ i ∧ P.pattern j = P.pattern i)

/-- **Input-register support on `mask`** (R28): `X : CMatrix (Env2 L k)` acts as the identity off
`mask`, preserves the non-`u` skeleton (`uSkel`) on `mask`, and depends only on the `u`-values
(`uVal`) at the slots with `mask j = true`.  This subalgebra contains both single-slot sampled
weights (`LAppRecord.Cu`) and transferred-inverse weights/normalizers (`LAppPermSpan.transferWeight`,
`transNormalizer`). -/
structure USupp (mask : Fin L → Bool) (X : CMatrix (Env2 L k)) : Prop where
  preserve : ∀ κ κ', X κ κ' ≠ 0 →
    (∀ j, mask j = false → κ j = κ' j) ∧
    (∀ j, mask j = true → uSkel (κ j) = uSkel (κ' j))
  dependsOnlyU : ∀ κ₁ κ₁' κ₂ κ₂',
    (∀ j, mask j = false → κ₁ j = κ₁' j ∧ κ₂ j = κ₂' j) →
    (∀ j, mask j = true →
      uSkel (κ₁ j) = uSkel (κ₁' j) ∧ uSkel (κ₂ j) = uSkel (κ₂' j) ∧
      uVal (κ₁ j) = uVal (κ₂ j) ∧ uVal (κ₁' j) = uVal (κ₂' j)) →
    X κ₁ κ₁' = X κ₂ κ₂'

theorem uSupp_zero (mask : Fin L → Bool) : USupp mask (0 : CMatrix (Env2 L k)) where
  preserve _ _ h := absurd rfl h
  dependsOnlyU _ _ _ _ _ _ := rfl

theorem uSupp_one (mask : Fin L → Bool) : USupp mask (1 : CMatrix (Env2 L k)) where
  preserve κ κ' h := by
    have heq : κ = κ' := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    subst heq
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT := by
    have hiff : κ₁ = κ₁' ↔ κ₂ = κ₂' := by
      constructor <;> intro h <;> funext j <;> cases hm : mask j
      · exact (hF j hm).2
      · have h1 := congrFun h j
        rw [← uSkel_uVal_eq_iff]
        have ht := hT j hm
        refine ⟨ht.2.1, ?_⟩
        rw [← ht.2.2.1, ← ht.2.2.2, h1]
      · exact (hF j hm).1
      · have h2 := congrFun h j
        rw [← uSkel_uVal_eq_iff]
        have ht := hT j hm
        refine ⟨ht.1, ?_⟩
        rw [ht.2.2.1, ht.2.2.2, h2]
    simp only [Matrix.one_apply, hiff]

theorem USupp.add {mask : Fin L → Bool} {X Y : CMatrix (Env2 L k)} (hX : USupp mask X)
    (hY : USupp mask Y) : USupp mask (X + Y) where
  preserve κ κ' h := by
    by_cases hx : X κ κ' = 0
    · exact hY.preserve κ κ' (by simpa [hx] using h)
    · exact hX.preserve κ κ' hx
  dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT := by
    simp only [Matrix.add_apply, hX.dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT,
      hY.dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT]

theorem USupp.smul {mask : Fin L → Bool} {X : CMatrix (Env2 L k)} (hX : USupp mask X) (z : ℂ) :
    USupp mask (z • X) where
  preserve κ κ' h := hX.preserve κ κ' (right_ne_zero_of_mul h)
  dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT := by
    simp only [Matrix.smul_apply, smul_eq_mul, hX.dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT]

theorem USupp.sub {mask : Fin L → Bool} {X Y : CMatrix (Env2 L k)} (hX : USupp mask X)
    (hY : USupp mask Y) : USupp mask (X - Y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y]
  exact hX.add (hY.smul (-1))

theorem USupp.sum {ι : Type*} {mask : Fin L → Bool} (s : Finset ι)
    {X : ι → CMatrix (Env2 L k)} (hX : ∀ i ∈ s, USupp mask (X i)) :
    USupp mask (∑ i ∈ s, X i) :=
  Finset.sum_induction X (USupp mask) (fun _ _ => USupp.add) (uSupp_zero mask) hX

theorem USupp.conjTranspose {mask : Fin L → Bool} {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    USupp mask Xᴴ where
  preserve κ κ' h := by
    have h' : X κ' κ ≠ 0 := by simpa [Matrix.conjTranspose_apply] using h
    have hp := hX.preserve κ' κ h'
    exact ⟨fun j hj => (hp.1 j hj).symm, fun j hj => (hp.2 j hj).symm⟩
  dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT := by
    simp only [Matrix.conjTranspose_apply]
    congr 1
    exact hX.dependsOnlyU κ₁' κ₁ κ₂' κ₂
      (fun j hj => ⟨(hF j hj).1.symm, (hF j hj).2.symm⟩)
      (fun j hj =>
        let t := hT j hj
        ⟨t.1.symm, t.2.1.symm, t.2.2.2, t.2.2.1⟩)

namespace LCWeightsAAux

private def setUOpt {k : ℕ} :
    Option (Lab2 k ⊕ Lab2 k) → Option (TC.Dat k) → Option (Lab2 k ⊕ Lab2 k)
  | some (Sum.inl (.ord f _ v)), some u => some (Sum.inl (.ord f u v))
  | some (Sum.inl (.mark f _ v)), some u => some (Sum.inl (.mark f u v))
  | some (Sum.inr (.ord f _ v)), some u => some (Sum.inr (.ord f u v))
  | some (Sum.inr (.mark f _ v)), some u => some (Sum.inr (.mark f u v))
  | c, _ => c

private theorem uSkel_setUOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) (o : Option (TC.Dat k)) :
    uSkel (setUOpt c o) = uSkel c := by
  rcases c with _ | (l | l) <;> cases o <;> try rfl
  all_goals cases l <;> rfl

private theorem uVal_isSome_of_uSkel_eq {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    (h : uSkel c = uSkel c') : (uVal c).isSome = (uVal c').isSome := by
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · rfl
  · cases l' <;> simp_all [uSkel]
  · cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, uVal]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, uVal]

private theorem uVal_setUOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) (o : Option (TC.Dat k))
    (h : (uVal c).isSome = o.isSome) : uVal (setUOpt c o) = o := by
  rcases c with _ | (l | l) <;> cases o
  · rfl
  · simp [uVal] at h
  · cases l <;> first | rfl | (simp [uVal] at h)
  · cases l <;> first | rfl | (simp [uVal] at h)
  · cases l <;> first | rfl | (simp [uVal] at h)
  · cases l <;> first | rfl | (simp [uVal] at h)

private theorem setUOpt_uVal_of_uSkel_eq {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    (h : uSkel c = uSkel c') : setUOpt c (uVal c') = c' := by
  rw [← uSkel_uVal_eq_iff]
  exact ⟨(uSkel_setUOpt c _).trans h, uVal_setUOpt c _ (uVal_isSome_of_uSkel_eq h)⟩

private theorem inField_option_get_eq_uVal {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.get c = uVal c := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem inField_option_set_eq_setUOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k))
    (u : TC.Dat k) :
    (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c u = setUOpt c (some u) := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem inField_option_link_eq {k : ℕ} (c c' : Option (Lab2 k ⊕ Lab2 k)) :
    (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.link c c' =
      if uSkel c = uSkel c' then
        match uVal c, uVal c' with
        | some u, some u' => some (u, u')
        | _, _ => none
      else none := by
  set ℓ := (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  unfold TC.Lens.link
  cases hv : ℓ.get c with
  | none =>
    have hvu : uVal c = none := by rw [← inField_option_get_eq_uVal]; exact hv
    simp [hvu]
  | some u =>
    have hvu : uVal c = some u := by rw [← inField_option_get_eq_uVal]; exact hv
    cases hv' : ℓ.get c' with
    | none =>
      have hvu' : uVal c' = none := by rw [← inField_option_get_eq_uVal]; exact hv'
      simp [hvu, hvu']
    | some u' =>
      have hvu' : uVal c' = some u' := by rw [← inField_option_get_eq_uVal]; exact hv'
      have hiff : ℓ.set c u' = c' ↔ uSkel c = uSkel c' := by
        rw [show ℓ.set c u' = setUOpt c (some u') from inField_option_set_eq_setUOpt c u',
          ← uSkel_uVal_eq_iff, uSkel_setUOpt,
          uVal_setUOpt c (some u') (by rw [hvu]; rfl), hvu']
        simp
      simp [hvu, hvu', hiff]

private theorem slotIn_link_eq {L k : ℕ} (j : Fin L) (κ κ' : Env2 L k) :
    (TC.slotInLens j).link κ κ' =
      if ∀ i : Fin L, i ≠ j → κ i = κ' i then
        (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.link (κ j) (κ' j)
      else none := by
  set ℓ := (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  unfold TC.Lens.link TC.slotInLens TC.Lens.pi
  by_cases hrest : ∀ i : Fin L, i ≠ j → κ i = κ' i
  · rw [if_pos hrest]
    dsimp only
    cases ℓ.get (κ j) with
    | none => rfl
    | some v =>
      cases ℓ.get (κ' j) with
      | none => rfl
      | some v' =>
        have hiff : Function.update κ j (ℓ.set (κ j) v') = κ' ↔ ℓ.set (κ j) v' = κ' j := by
          constructor
          · intro h; have := congrFun h j; simpa using this
          · intro h; funext i
            by_cases hi : i = j
            · subst hi; simpa using h
            · simpa [Function.update_of_ne hi] using hrest i hi
        exact if_congr hiff rfl rfl
  · rw [if_neg hrest]
    dsimp only
    cases ℓ.get (κ j) with
    | none => rfl
    | some v =>
      cases ℓ.get (κ' j) with
      | none => rfl
      | some v' =>
        dsimp only
        rw [if_neg]
        intro h; apply hrest; intro i hi
        have := congrFun h i
        simpa [Function.update_of_ne hi] using this

private def outSetOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) (v : TC.Dat k) :
    Option (Lab2 k ⊕ Lab2 k) :=
  (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c v

private def outGetOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) : Option (TC.Dat k) :=
  (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.get c

private def uSkelEraseV {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) : Option (Lab2 k ⊕ Lab2 k) :=
  uSkel (outSetOpt c 0)

private theorem uSkel_eq_iff_eraseV_and_outGet {k : ℕ} (c c' : Option (Lab2 k ⊕ Lab2 k)) :
    uSkel c = uSkel c' ↔ uSkelEraseV c = uSkelEraseV c' ∧ outGetOpt c = outGetOpt c' := by
  have h1 : ∀ (x : Option (Lab2 k ⊕ Lab2 k)), uSkelEraseV x =
      match x with
      | some (Sum.inl (.ord f _ _)) => some (Sum.inl (.ord f 0 0))
      | some (Sum.inl (.mark f _ _)) => some (Sum.inl (.mark f 0 0))
      | some (Sum.inr (.ord f _ _)) => some (Sum.inr (.ord f 0 0))
      | some (Sum.inr (.mark f _ _)) => some (Sum.inr (.mark f 0 0))
      | y => y := fun x => by
    rcases x with _ | (l | l)
    · rfl
    · cases l <;> rfl
    · cases l <;> rfl
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · simp [h1, outGetOpt, TC.Lens.option]
  · cases l' <;> simp [h1, uSkel, outGetOpt, TC.Lens.option]
  · cases l' <;> simp [h1, uSkel, outGetOpt, TC.Lens.option]
  · cases l <;> simp [h1, uSkel, outGetOpt, TC.Lens.option]
  · cases l <;> cases l' <;>
      simp [h1, uSkel, outGetOpt, TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
  · cases l <;> cases l' <;>
      simp [h1, uSkel, outGetOpt, TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
  · cases l <;> simp [h1, uSkel, outGetOpt, TC.Lens.option]
  · cases l <;> cases l' <;>
      simp [h1, uSkel, outGetOpt, TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
  · cases l <;> cases l' <;>
      simp [h1, uSkel, outGetOpt, TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField]

private theorem uSkelEraseV_outSetOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) (v : TC.Dat k) :
    uSkelEraseV (outSetOpt c v) = uSkelEraseV c := by
  have hℓ : (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.Lawful :=
    (TC.HasData.outField_lawful (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  simp only [uSkelEraseV, outSetOpt, hℓ.set_set]

private theorem uVal_outSetOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) (v : TC.Dat k) :
    uVal (outSetOpt c v) = uVal c := by
  rw [← inField_option_get_eq_uVal, ← inField_option_get_eq_uVal]
  exact ((TC.HasData.indep (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).get_left_set_right c v

private theorem outGetOpt_eq_of_uSkel_eq {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    (h : uSkel c = uSkel c') : outGetOpt c = outGetOpt c' :=
  ((uSkel_eq_iff_eraseV_and_outGet c c').mp h).2

private theorem outGetOpt_eq_of_eq_outSetOpt {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    {v v' : TC.Dat k} (h' : outGetOpt c' = some v') (heq : c = outSetOpt c' v) :
    outGetOpt c = some v := by
  have hℓ : (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.Lawful :=
    (TC.HasData.outField_lawful (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  rw [heq]
  have hgs := hℓ.get_set c' v
  change outGetOpt (outSetOpt c' v) = (outGetOpt c').map fun _ => v at hgs
  rw [hgs, h', Option.map_some]

private theorem uSkel_outSetOpt_eq_iff {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    {v₀ v' : TC.Dat k} (h0 : outGetOpt c = some v₀) (h' : outGetOpt c' = some v') :
    uSkel (outSetOpt c v') = uSkel c' ↔ uSkel c = uSkel (outSetOpt c' v₀) := by
  rw [uSkel_eq_iff_eraseV_and_outGet, uSkel_eq_iff_eraseV_and_outGet,
    uSkelEraseV_outSetOpt, uSkelEraseV_outSetOpt,
    outGetOpt_eq_of_eq_outSetOpt h0 rfl, h',
    h0, outGetOpt_eq_of_eq_outSetOpt h' rfl]
  simp

private theorem outSetOpt_eq_of_uSkel_eq {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    {v₀ v' : TC.Dat k} (h0 : outGetOpt c = some v₀) (h' : outGetOpt c' = some v')
    (hs : uSkel c = uSkel (outSetOpt c' v₀)) :
    uSkel (outSetOpt c v') = uSkel c' :=
  (uSkel_outSetOpt_eq_iff h0 h').2 hs

private theorem eq_outSetOpt_of_outGetOpt {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    {v₀ v' : TC.Dat k} (h' : outGetOpt c' = some v')
    (heq : c = outSetOpt c' v₀) : c' = outSetOpt c v' := by
  have hℓ : (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.Lawful :=
    (TC.HasData.outField_lawful (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  rw [heq, outSetOpt, outSetOpt, hℓ.set_set, hℓ.set_get _ _ h']

private theorem slotOut_get_eq {L k : ℕ} (j : Fin L) (κ : Env2 L k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).get κ = outGetOpt (κ j) := rfl

private theorem slotOut_set_self {L k : ℕ} (j : Fin L) (κ : Env2 L k) (v : TC.Dat k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).set κ v j = outSetOpt (κ j) v :=
  Function.update_self j _ κ

private theorem slotOut_set_ne {L k : ℕ} {i j : Fin L} (hij : i ≠ j) (κ : Env2 L k) (v : TC.Dat k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).set κ v i = κ i :=
  Function.update_of_ne hij _ κ

end LCWeightsAAux

theorem USupp.mul {mask : Fin L → Bool} {X Y : CMatrix (Env2 L k)} (hX : USupp mask X)
    (hY : USupp mask Y) : USupp mask (X * Y) where
  preserve κ κ' h := by
    rw [Matrix.mul_apply] at h
    obtain ⟨κ'', _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hx := hX.preserve κ κ'' (left_ne_zero_of_mul hne)
    have hy := hY.preserve κ'' κ' (right_ne_zero_of_mul hne)
    exact ⟨fun j hj => (hx.1 j hj).trans (hy.1 j hj),
      fun j hj => (hx.2 j hj).trans (hy.2 j hj)⟩
  dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT := by
    let S (κ : Env2 L k) : Finset (Env2 L k) :=
      Finset.univ.filter fun κ'' =>
        (∀ j, mask j = false → κ'' j = κ j) ∧
        (∀ j, mask j = true → uSkel (κ'' j) = uSkel (κ j))
    let φ (base κ'' : Env2 L k) : Env2 L k :=
      fun j => if mask j = true then LCWeightsAAux.setUOpt (base j) (uVal (κ'' j)) else base j
    have hfilt : ∀ κ κ', (X * Y) κ κ' = ∑ κ'' ∈ S κ, X κ κ'' * Y κ'' κ' := by
      intro κ κ'
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (S κ))]
      intro κ'' _ hnot
      have hzero : X κ κ'' = 0 := by
        by_contra hx
        have hp := hX.preserve κ κ'' hx
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun j hj => (hp.1 j hj).symm, fun j hj => (hp.2 j hj).symm⟩⟩)
      rw [hzero, zero_mul]
    rw [hfilt κ₁ κ₁', hfilt κ₂ κ₂']
    refine Finset.sum_bij (fun κ'' _ => φ κ₂ κ'') ?_ ?_ ?_ ?_
    · intro κ'' hmem
      have hm := (Finset.mem_filter.mp hmem).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
      · simp [φ, hj]
      · simp [φ, hj, LCWeightsAAux.uSkel_setUOpt]
    · intro a ha b hb hab
      have hma := (Finset.mem_filter.mp ha).2
      have hmb := (Finset.mem_filter.mp hb).2
      funext j
      cases hj : mask j
      · exact (hma.1 j hj).trans (hmb.1 j hj).symm
      · have heq := congrFun hab j
        simp only [φ, hj, ↓reduceIte] at heq
        have hv1 : uVal (LCWeightsAAux.setUOpt (κ₂ j) (uVal (a j))) = uVal (a j) :=
          LCWeightsAAux.uVal_setUOpt _ _ (by
            have := LCWeightsAAux.uVal_isSome_of_uSkel_eq (hma.2 j hj)
            rw [(hT j hj).2.2.1] at this
            exact this.symm)
        have hv2 : uVal (LCWeightsAAux.setUOpt (κ₂ j) (uVal (b j))) = uVal (b j) :=
          LCWeightsAAux.uVal_setUOpt _ _ (by
            have := LCWeightsAAux.uVal_isSome_of_uSkel_eq (hmb.2 j hj)
            rw [(hT j hj).2.2.1] at this
            exact this.symm)
        have hv : uVal (a j) = uVal (b j) := by rw [← hv1, ← hv2, heq]
        exact (uSkel_uVal_eq_iff (a j) (b j)).mp
          ⟨(hma.2 j hj).trans (hmb.2 j hj).symm, hv⟩
    · intro b hb
      have hmb := (Finset.mem_filter.mp hb).2
      refine ⟨φ κ₁ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun j hj => by simp [φ, hj],
         fun j hj => by simp [φ, hj, LCWeightsAAux.uSkel_setUOpt]⟩⟩, ?_⟩
      funext j
      cases hj : mask j
      · simp [φ, hj, hmb.1 j hj]
      · simp only [φ, hj, ↓reduceIte]
        have hv : uVal (LCWeightsAAux.setUOpt (κ₁ j) (uVal (b j))) = uVal (b j) :=
          LCWeightsAAux.uVal_setUOpt _ _ (by
            have := LCWeightsAAux.uVal_isSome_of_uSkel_eq (hmb.2 j hj)
            rw [← (hT j hj).2.2.1] at this
            exact this.symm)
        rw [hv, LCWeightsAAux.setUOpt_uVal_of_uSkel_eq (hmb.2 j hj).symm]
    · intro κ'' hmem
      have hm := (Finset.mem_filter.mp hmem).2
      have hvu : ∀ j, mask j = true →
          uVal (φ κ₂ κ'' j) = uVal (κ'' j) ∧ uSkel (φ κ₂ κ'' j) = uSkel (κ₂ j) := fun j hj => by
        refine ⟨?_, by simp [φ, hj, LCWeightsAAux.uSkel_setUOpt]⟩
        simp only [φ, hj, ↓reduceIte]
        exact LCWeightsAAux.uVal_setUOpt _ _ (by
          have := LCWeightsAAux.uVal_isSome_of_uSkel_eq (hm.2 j hj)
          rw [(hT j hj).2.2.1] at this
          exact this.symm)
      have hx := hX.dependsOnlyU κ₁ κ'' κ₂ (φ κ₂ κ'')
        (fun j hj => ⟨(hm.1 j hj).symm, by simp [φ, hj]⟩)
        (fun j hj => ⟨(hm.2 j hj).symm, (hvu j hj).2.symm, (hT j hj).2.2.1, (hvu j hj).1.symm⟩)
      have hy := hY.dependsOnlyU κ'' κ₁' (φ κ₂ κ'') κ₂'
        (fun j hj => ⟨(hm.1 j hj).trans (hF j hj).1, by simp [φ, hj, (hF j hj).2]⟩)
        (fun j hj => ⟨(hm.2 j hj).trans (hT j hj).1, (hvu j hj).2.trans (hT j hj).2.1,
          (hvu j hj).1.symm, (hT j hj).2.2.2⟩)
      rw [hx, hy]

/-- `USupp mask` as a `Subalgebra ℂ (CMatrix (Env2 L k))` (enables Cayley–Hamilton closure under
matrix inversion via `nonsing_inv_mem_subalgebra` for `LAppPermSpan.transferWeight` and
`transNormalizer`). -/
def uSuppSubalgebra (L k : ℕ) (mask : Fin L → Bool) : Subalgebra ℂ (CMatrix (Env2 L k)) where
  carrier := {X | USupp mask X}
  mul_mem' hX hY := hX.mul hY
  one_mem' := uSupp_one mask
  add_mem' hX hY := hX.add hY
  zero_mem' := uSupp_zero mask
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (uSupp_one mask).smul z

theorem uSupp_op1_slotIn {mask : Fin L → Bool} {j : Fin L} (hj : mask j = true)
    (A : CMatrix (TC.Dat k)) : USupp mask ((wtEnvRegs L k).op1 (.slotIn j) A) where
  preserve κ κ' h := by
    change (TC.slotInLens j).op A κ κ' ≠ 0 at h
    rw [TC.Lens.op_apply, LCWeightsAAux.slotIn_link_eq] at h
    by_cases hrest : ∀ i : Fin L, i ≠ j → κ i = κ' i
    · rw [if_pos hrest, LCWeightsAAux.inField_option_link_eq] at h
      by_cases hs : uSkel (κ j) = uSkel (κ' j)
      · exact ⟨fun i hi => hrest i (fun hij => by subst hij; simp_all),
          fun i _ => if hij : i = j then hij ▸ hs else congrArg uSkel (hrest i hij)⟩
      · simp [hs] at h
    · simp [hrest] at h
  dependsOnlyU κ₁ κ₁' κ₂ κ₂' hF hT := by
    change (TC.slotInLens j).op A κ₁ κ₁' = (TC.slotInLens j).op A κ₂ κ₂'
    simp only [TC.Lens.op_apply, LCWeightsAAux.slotIn_link_eq]
    have hrest_iff : (∀ i : Fin L, i ≠ j → κ₁ i = κ₁' i) ↔ (∀ i : Fin L, i ≠ j → κ₂ i = κ₂' i) := by
      constructor <;> intro hr i hi <;> cases hm : mask i
      · exact (hF i hm).2
      · exact (uSkel_uVal_eq_iff _ _).mp
          ⟨(hT i hm).2.1, by rw [← (hT i hm).2.2.1, ← (hT i hm).2.2.2, hr i hi]⟩
      · exact (hF i hm).1
      · exact (uSkel_uVal_eq_iff _ _).mp
          ⟨(hT i hm).1, by rw [(hT i hm).2.2.1, (hT i hm).2.2.2, hr i hi]⟩
    by_cases hrest : ∀ i : Fin L, i ≠ j → κ₁ i = κ₁' i
    · rw [if_pos hrest, if_pos (hrest_iff.mp hrest),
        LCWeightsAAux.inField_option_link_eq, LCWeightsAAux.inField_option_link_eq,
        if_pos (hT j hj).1, if_pos (hT j hj).2.1, (hT j hj).2.2.1, (hT j hj).2.2.2]
    · rw [if_neg hrest, if_neg (mt hrest_iff.mpr hrest)]

theorem uSupp_op2_slotIn {mask : Fin L → Bool} {j j' : Fin L} (hjj' : j ≠ j')
    (hj : mask j = true) (hj' : mask j' = true) (B : CMatrix (TC.Dat k × TC.Dat k)) :
    USupp mask ((wtEnvRegs L k).op2 (.slotIn j) (.slotIn j') B) := by
  have hB : B = ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
      B p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single (x₁, x₂)]
    · rw [Finset.sum_eq_single (y₁, y₂)]
      · simp
      · intro q _ hq
        have : ¬ (q.1 = y₁ ∧ q.2 = y₂) := fun h => hq (Prod.ext h.1 h.2)
        by_cases h1 : q.1 = y₁
        · have h2 : q.2 ≠ y₂ := fun h2 => this ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      have : ¬ (p.1 = x₁ ∧ p.2 = x₂) := fun h => hp (Prod.ext h.1 h.2)
      by_cases h1 : p.1 = x₁
      · have h2 : p.2 ≠ x₂ := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hB, (wtEnvRegs L k).op2_sum]
  refine USupp.sum _ fun p _ => ?_
  rw [(wtEnvRegs L k).op2_sum]
  refine USupp.sum _ fun q _ => ?_
  rw [(wtEnvRegs L k).op2_smul,
    ← (wtEnvRegs L k).op1_mul_op1 (fun h => hjj' (TC.Addr.slotIn.inj h))]
  exact ((uSupp_op1_slotIn hj _).mul (uSupp_op1_slotIn hj' _)).smul _

theorem USupp.wtAvAt_slotIn {mask : Fin L → Bool} {j : Fin L} (hj : mask j = true)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    USupp mask (wtAvAt (wtEnvRegs L k) (.slotIn j) X) := by
  unfold wtAvAt
  have h1 : USupp mask (1 - (wtEnvRegs L k).op1 (.slotIn j) 1) :=
    (uSupp_one mask).sub (uSupp_op1_slotIn hj 1)
  refine (USupp.smul (USupp.sum _ fun v _ => USupp.sum _ fun w _ => ?_) _).add
    ((h1.mul hX).mul h1)
  exact ((uSupp_op1_slotIn hj _).mul hX).mul (uSupp_op1_slotIn hj _)

theorem USupp.suppLE_envToRefEnv {mask : Fin L → Bool} {t : Fin L}
    (ht : ∀ j : Fin L, (t : ℕ) < j → mask j = false) {X : CMatrix (Env2 L k)}
    (hX : USupp mask X) : SuppLE (t : ℕ) (envToRefEnv X) := by
  intro r r' κ κ'
  simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  by_cases hrr : r = r'
  · subst hrr
    simp only [↓reduceIte]
    by_cases htail : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos htail]
      by_cases hp :
          (∀ j : Fin L, mask j = false → κ j = κ' j) ∧
          (∀ j : Fin L, mask j = true → uSkel (κ j) = uSkel (κ' j))
      · exact hX.dependsOnlyU κ κ' (cutEnv ((t : ℕ) + 1) κ) (cutEnv ((t : ℕ) + 1) κ')
          (fun j hj => by
            refine ⟨hp.1 j hj, ?_⟩
            simp only [cutEnv_apply]
            split_ifs
            · exact hp.1 j hj
            · rfl)
          (fun j hj => by
            have hlt : (j : ℕ) < (t : ℕ) + 1 := by
              by_contra hge
              have hfm := ht j (by omega)
              simp [hfm] at hj
            simp only [cutEnv_apply, if_pos hlt]
            exact ⟨hp.2 j hj, hp.2 j hj, trivial, trivial⟩)
      · have hzero1 : X κ κ' = 0 := by
          by_contra hx; exact hp (hX.preserve κ κ' hx)
        have hzero2 : X (cutEnv ((t : ℕ) + 1) κ) (cutEnv ((t : ℕ) + 1) κ') = 0 := by
          by_contra hx
          have hpx := hX.preserve _ _ hx
          apply hp
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · by_cases hlt : (j : ℕ) < (t : ℕ) + 1
            · have := hpx.1 j hj
              simpa only [cutEnv_apply, if_pos hlt] using this
            · exact htail j (not_lt.mp hlt)
          · have hlt : (j : ℕ) < (t : ℕ) + 1 := by
              by_contra hge
              have hfm := ht j (by omega)
              simp [hfm] at hj
            have := hpx.2 j hj
            simpa only [cutEnv_apply, if_pos hlt] using this
        rw [hzero1, hzero2]
    · rw [if_neg htail]
      by_contra hx
      apply htail; intro j hj
      exact (hX.preserve κ κ' hx).1 j (ht j (by omega))
  · simp [hrr]

theorem USupp.commute_of_disjoint {m₁ m₂ : Fin L → Bool}
    (hdisj : ∀ j, ¬(m₁ j = true ∧ m₂ j = true)) {X Y : CMatrix (Env2 L k)}
    (hX : USupp m₁ X) (hY : USupp m₂ Y) : Commute X Y := by
  show X * Y = Y * X
  ext κ κ'
  let P (κ κ' : Env2 L k) : Prop :=
    (∀ j, m₁ j = false → m₂ j = false → κ j = κ' j) ∧
    (∀ j, m₁ j = true ∨ m₂ j = true → uSkel (κ j) = uSkel (κ' j))
  by_cases hP : P κ κ'
  · let κ₁ : Env2 L k := fun j => if m₁ j = true then κ' j else κ j
    let κ₂ : Env2 L k := fun j => if m₂ j = true then κ' j else κ j
    have hL : (X * Y) κ κ' = X κ κ₁ * Y κ₁ κ' := by
      rw [Matrix.mul_apply, Finset.sum_eq_single κ₁]
      · intro κ'' _ hne
        by_contra hmul
        have hx := hX.preserve κ κ'' (left_ne_zero_of_mul hmul)
        have hy := hY.preserve κ'' κ' (right_ne_zero_of_mul hmul)
        apply hne; funext j
        cases h1 : m₁ j
        · simp only [κ₁, h1, Bool.false_eq_true, ↓reduceIte]
          exact (hx.1 j h1).symm
        · simp only [κ₁, h1, ↓reduceIte]
          have h2 : m₂ j = false := by
            cases h2' : m₂ j
            · rfl
            · exact absurd ⟨h1, h2'⟩ (hdisj j)
          exact hy.1 j h2
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (Y * X) κ κ' = Y κ κ₂ * X κ₂ κ' := by
      rw [Matrix.mul_apply, Finset.sum_eq_single κ₂]
      · intro κ'' _ hne
        by_contra hmul
        have hy := hY.preserve κ κ'' (left_ne_zero_of_mul hmul)
        have hx := hX.preserve κ'' κ' (right_ne_zero_of_mul hmul)
        apply hne; funext j
        cases h2 : m₂ j
        · simp only [κ₂, h2, Bool.false_eq_true, ↓reduceIte]
          exact (hy.1 j h2).symm
        · simp only [κ₂, h2, ↓reduceIte]
          have h1 : m₁ j = false := by
            cases h1' : m₁ j
            · rfl
            · exact absurd ⟨h1', h2⟩ (hdisj j)
          exact hx.1 j h1
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    have hx := hX.dependsOnlyU κ κ₁ κ₂ κ'
      (fun j h1 => by
        refine ⟨by simp [κ₁, h1], ?_⟩
        cases h2 : m₂ j
        · simp [κ₂, h2, hP.1 j h1 h2]
        · simp [κ₂, h2])
      (fun j h1 => by
        have h2 : m₂ j = false := by
          cases h2' : m₂ j
          · rfl
          · exact absurd ⟨h1, h2'⟩ (hdisj j)
        simp only [κ₁, κ₂, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hP.2 j (Or.inl h1), hP.2 j (Or.inl h1), trivial, trivial⟩)
    have hy := hY.dependsOnlyU κ₁ κ' κ κ₂
      (fun j h2 => by
        refine ⟨?_, by simp [κ₂, h2]⟩
        cases h1 : m₁ j
        · simp [κ₁, h1, hP.1 j h1 h2]
        · simp [κ₁, h1])
      (fun j h2 => by
        have h1 : m₁ j = false := by
          cases h1' : m₁ j
          · rfl
          · exact absurd ⟨h1', h2⟩ (hdisj j)
        simp only [κ₁, κ₂, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hP.2 j (Or.inr h2), hP.2 j (Or.inr h2), trivial, trivial⟩)
    rw [hx, hy, mul_comm]
  · have hL : (X * Y) κ κ' = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun κ'' _ => ?_
      by_contra hmul
      have hx := hX.preserve κ κ'' (left_ne_zero_of_mul hmul)
      have hy := hY.preserve κ'' κ' (right_ne_zero_of_mul hmul)
      apply hP
      refine ⟨fun j h1 h2 => (hx.1 j h1).trans (hy.1 j h2), fun j hor => ?_⟩
      rcases hor with h1 | h2
      · have h2 : m₂ j = false := by
          cases h2' : m₂ j
          · rfl
          · exact absurd ⟨h1, h2'⟩ (hdisj j)
        exact (hx.2 j h1).trans (congrArg uSkel (hy.1 j h2))
      · have h1 : m₁ j = false := by
          cases h1' : m₁ j
          · rfl
          · exact absurd ⟨h1', h2⟩ (hdisj j)
        exact (congrArg uSkel (hx.1 j h1)).trans (hy.2 j h2)
    have hR : (Y * X) κ κ' = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun κ'' _ => ?_
      by_contra hmul
      have hy := hY.preserve κ κ'' (left_ne_zero_of_mul hmul)
      have hx := hX.preserve κ'' κ' (right_ne_zero_of_mul hmul)
      apply hP
      refine ⟨fun j h1 h2 => (hy.1 j h2).trans (hx.1 j h1), fun j hor => ?_⟩
      rcases hor with h1 | h2
      · have h2 : m₂ j = false := by
          cases h2' : m₂ j
          · rfl
          · exact absurd ⟨h1, h2'⟩ (hdisj j)
        exact (congrArg uSkel (hy.1 j h2)).trans (hx.2 j h1)
      · have h1 : m₁ j = false := by
          cases h1' : m₁ j
          · rfl
          · exact absurd ⟨h1', h2⟩ (hdisj j)
        exact (hy.2 j h2).trans (congrArg uSkel (hx.1 j h1))
    rw [hL, hR]

theorem USupp.commute_op1_slotOut {mask : Fin L → Bool} {X : CMatrix (Env2 L k)}
    (hX : USupp mask X) (j : Fin L) (A : CMatrix (TC.Dat k)) :
    Commute X ((wtEnvRegs L k).op1 (.slotOut j) A) := by
  show X * (TC.slotOutLens j).op A = (TC.slotOutLens j).op A * X
  have hℓ : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).Lawful :=
    TC.slotOutLens_lawful j
  ext κ κ'
  cases h0 : LCWeightsAAux.outGetOpt (κ j) with
  | none =>
    have hg0 : (TC.slotOutLens j).get κ = none := h0
    rw [TC.Lens.op_mul_apply_of_get_eq_none hg0]
    cases h' : LCWeightsAAux.outGetOpt (κ' j) with
    | none =>
      have hg' : (TC.slotOutLens j).get κ' = none := h'
      exact TC.Lens.mul_op_apply_of_get_eq_none hg' A X κ
    | some v' =>
      have hg' : (TC.slotOutLens j).get κ' = some v' := h'
      rw [TC.Lens.mul_op_apply_of_get hℓ hg' A X κ]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hzero : X κ ((TC.slotOutLens j).set κ' v) = 0 := by
        by_contra hx
        have hp := hX.preserve _ _ hx
        have hgv : LCWeightsAAux.outGetOpt (((TC.slotOutLens j).set κ' v) j) = some v := by
          rw [LCWeightsAAux.slotOut_set_self]
          exact LCWeightsAAux.outGetOpt_eq_of_eq_outSetOpt h' rfl
        cases hm : mask j
        · rw [hp.1 j hm] at h0; simp [h0] at hgv
        · have := LCWeightsAAux.outGetOpt_eq_of_uSkel_eq (hp.2 j hm)
          rw [h0, hgv] at this; simp at this
      rw [hzero, zero_mul]
  | some v₀ =>
    have hg0 : (TC.slotOutLens j).get κ = some v₀ := h0
    cases h' : LCWeightsAAux.outGetOpt (κ' j) with
    | none =>
      have hg' : (TC.slotOutLens j).get κ' = none := h'
      rw [TC.Lens.mul_op_apply_of_get_eq_none hg', TC.Lens.op_mul_apply_of_get hℓ hg0 A X κ']
      refine (Finset.sum_eq_zero fun v _ => ?_).symm
      have hzero : X ((TC.slotOutLens j).set κ v) κ' = 0 := by
        by_contra hx
        have hp := hX.preserve _ _ hx
        have hgv : LCWeightsAAux.outGetOpt (((TC.slotOutLens j).set κ v) j) = some v := by
          rw [LCWeightsAAux.slotOut_set_self]
          exact LCWeightsAAux.outGetOpt_eq_of_eq_outSetOpt h0 rfl
        cases hm : mask j
        · rw [← hp.1 j hm] at h'; simp [h'] at hgv
        · have := LCWeightsAAux.outGetOpt_eq_of_uSkel_eq (hp.2 j hm)
          rw [hgv, h'] at this; simp at this
      rw [hzero, mul_zero]
    | some v' =>
      have hg' : (TC.slotOutLens j).get κ' = some v' := h'
      rw [TC.Lens.mul_op_apply_of_get hℓ hg' A X κ, TC.Lens.op_mul_apply_of_get hℓ hg0 A X κ']
      rw [Finset.sum_eq_single v₀, Finset.sum_eq_single v']
      · rw [mul_comm (A v₀ v')]
        congr 1
        by_cases hbase :
            (∀ i, i ≠ j → mask i = false → κ i = κ' i) ∧
            (∀ i, i ≠ j → mask i = true → uSkel (κ i) = uSkel (κ' i)) ∧
            (mask j = false → κ j = LCWeightsAAux.outSetOpt (κ' j) v₀) ∧
            (mask j = true → uSkel (κ j) = uSkel (LCWeightsAAux.outSetOpt (κ' j) v₀))
        · exact hX.dependsOnlyU κ ((TC.slotOutLens j).set κ' v₀)
            ((TC.slotOutLens j).set κ v') κ'
            (fun i hi => by
              by_cases hij : i = j
              · subst hij
                simp only [LCWeightsAAux.slotOut_set_self]
                exact ⟨hbase.2.2.1 hi,
                  (LCWeightsAAux.eq_outSetOpt_of_outGetOpt h' (hbase.2.2.1 hi)).symm⟩
              · simp [LCWeightsAAux.slotOut_set_ne hij, hbase.1 i hij hi])
            (fun i hi => by
              by_cases hij : i = j
              · subst hij
                simp only [LCWeightsAAux.slotOut_set_self]
                have hsk1 : uSkel (κ i) = uSkel (LCWeightsAAux.outSetOpt (κ' i) v₀) :=
                  hbase.2.2.2 hi
                have hsk2 : uSkel (LCWeightsAAux.outSetOpt (κ i) v') = uSkel (κ' i) :=
                  LCWeightsAAux.outSetOpt_eq_of_uSkel_eq h0 h' hsk1
                exact ⟨hsk1, hsk2, (LCWeightsAAux.uVal_outSetOpt _ _).symm,
                  LCWeightsAAux.uVal_outSetOpt _ _⟩
              · simp only [LCWeightsAAux.slotOut_set_ne hij]
                exact ⟨hbase.2.1 i hij hi, hbase.2.1 i hij hi, trivial, trivial⟩)
        · have hz1 : X κ ((TC.slotOutLens j).set κ' v₀) = 0 := by
            by_contra hx
            have hp := hX.preserve _ _ hx
            exact hbase
              ⟨fun i hij hi => by
                  have := hp.1 i hi
                  rwa [LCWeightsAAux.slotOut_set_ne hij] at this,
               fun i hij hi => by
                  have := hp.2 i hi
                  rwa [LCWeightsAAux.slotOut_set_ne hij] at this,
               fun hi => by
                  have := hp.1 j hi
                  rwa [LCWeightsAAux.slotOut_set_self] at this,
               fun hi => by
                  have := hp.2 j hi
                  rwa [LCWeightsAAux.slotOut_set_self] at this⟩
          have hz2 : X ((TC.slotOutLens j).set κ v') κ' = 0 := by
            by_contra hx
            have hp := hX.preserve _ _ hx
            exact hbase
              ⟨fun i hij hi => by
                  have := hp.1 i hi
                  rwa [LCWeightsAAux.slotOut_set_ne hij] at this,
               fun i hij hi => by
                  have := hp.2 i hi
                  rwa [LCWeightsAAux.slotOut_set_ne hij] at this,
               fun hi => by
                  have heq := hp.1 j hi
                  rw [LCWeightsAAux.slotOut_set_self] at heq
                  exact LCWeightsAAux.eq_outSetOpt_of_outGetOpt h0 heq.symm,
               fun hi => by
                  have hsk := hp.2 j hi
                  rw [LCWeightsAAux.slotOut_set_self] at hsk
                  exact (LCWeightsAAux.uSkel_outSetOpt_eq_iff h0 h').1 hsk⟩
          rw [hz1, hz2]
      · intro v _ hv
        have hzero : X ((TC.slotOutLens j).set κ v) κ' = 0 := by
          by_contra hx
          have hp := hX.preserve _ _ hx
          have hgv : LCWeightsAAux.outGetOpt (((TC.slotOutLens j).set κ v) j) = some v := by
            rw [LCWeightsAAux.slotOut_set_self]
            exact LCWeightsAAux.outGetOpt_eq_of_eq_outSetOpt h0 rfl
          cases hm : mask j
          · rw [← hp.1 j hm] at h'; rw [hgv] at h'; exact hv (Option.some.inj h')
          · have := LCWeightsAAux.outGetOpt_eq_of_uSkel_eq (hp.2 j hm)
            rw [hgv, h'] at this; exact hv (Option.some.inj this)
        rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro v _ hv
        have hzero : X κ ((TC.slotOutLens j).set κ' v) = 0 := by
          by_contra hx
          have hp := hX.preserve _ _ hx
          have hgv : LCWeightsAAux.outGetOpt (((TC.slotOutLens j).set κ' v) j) = some v := by
            rw [LCWeightsAAux.slotOut_set_self]
            exact LCWeightsAAux.outGetOpt_eq_of_eq_outSetOpt h' rfl
          cases hm : mask j
          · rw [hp.1 j hm] at h0; rw [hgv] at h0; exact hv (Option.some.inj h0)
          · have := LCWeightsAAux.outGetOpt_eq_of_uSkel_eq (hp.2 j hm)
            rw [h0, hgv] at this; exact hv (Option.some.inj this).symm
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

end USuppSec

/-! ### Regime-2 corrections, projectors and box derivatives (definitions only) -/

section CorrectionsAndDerivs

variable {k D : ℕ}

/-- Rotation `∑_h |x, h⟩⟨x, h| ⊗ R_h` on path `x` (definitionally `LCAlignmentA.alignRot`). -/
def wtRot (S : TC.Sectors k D) (x : TC.Path) (R : Fin 2 → CMatrix (TC.Dat k)) : CMatrix (Fin D) :=
  ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (R h)

/-- Target part of the correction `C_π` (definitionally `LCAlignmentA.alignCorrTarget`). -/
def wtCorrTarget (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) : CMatrix (Fin D) :=
  match π with
  | false => wtRot S .zero (gate2 θ.V) + wtRot S .bot (gate2 θ.W) +
      (1 - S.pathProj .zero - S.pathProj .bot)
  | true => wtRot S .zero (gate2 θ.U) + (1 - S.pathProj .zero)

/-- `|c⟩⟨c|_C ⊗ T + (1 - |c⟩⟨c|_C) ⊗ 1` (definitionally `LCAlignmentA.alignAtCtrl`). -/
def wtAtCtrl (c : Fin 2) (T : CMatrix (Fin D)) : CMatrix (Fin 2 × Fin D) :=
  (Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ T +
    (1 - Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))

/-- `C_π` on control ⊗ target (definitionally `LCAlignmentA.alignCorrOut`). -/
def wtCorrOut (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) : CMatrix (Fin 2 × Fin D) :=
  wtAtCtrl (orderCtrl π) (wtCorrTarget S π θ)

/-- **The correction `C_π`** on output ⊗ reference (definitionally `LCAlignmentA.alignCorr`). -/
def wtCorr (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  wtCorrOut S π θ ⊗ₖ (1 : CMatrix (Ref k))

/-- `Π^C_c Π_0` on output ⊗ reference (definitionally `LCAlignmentA.alignCtrlPathProj`). -/
def wtCtrlPathProj (S : TC.Sectors k D) (c : Fin 2) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (Ref k))

/-- `Π^C_c Π_⊥` on output ⊗ reference (for `M_W`). -/
def wtCtrlBotProj (S : TC.Sectors k D) (c : Fin 2) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (Ref k))

/-- Derivative of `boxA2 S p 0 0 0` along `uFlow2 L` at `t = 0`. -/
def dVA_u (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k) :
    Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  (rotGen S .zero (gate2 θ.U) (pauli L) ⊗ₖ (1 : CMatrix (Lab2 k))) * boxA2 S p 0 0 0 θ

/-- Derivative of `boxB2 S` along `vFlow2 L` at `t = 0`. -/
def dVB_v (S : TC.Sectors k D) (L : PIdx k) (θ : Theta2 k) :
    Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  (rotGen S .zero (gate2 θ.V) (pauli L) ⊗ₖ (1 : CMatrix (Lab2 k))) * boxB2 S θ

/-- Derivative of `boxA2 S p 0 0 0` along `wFlow2 L` at `t = 0`. -/
def dVA_w (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k) :
    Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  (rotGen S .bot (gate2 θ.W) (pauli L) ⊗ₖ markProj k) * boxA2 S p 0 0 0 θ

/-- Derivative of `boxA2 S p 0 0 0` along `gFlow2 L` at `t = 0`. -/
def dVA_g (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k) :
    Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  -((rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ ⊗ₖ (1 : CMatrix (Lab2 k)))) *
    boxA2 S p 0 0 0 θ

/-- Derivative of `boxB2 S` along `gFlow2 L` at `t = 0`. -/
def dVB_g (S : TC.Sectors k D) (L : PIdx k) (θ : Theta2 k) :
    Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  boxB2 S θ * rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ

end CorrectionsAndDerivs

end

end Indefinite.LC
