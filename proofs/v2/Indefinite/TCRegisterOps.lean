import Indefinite.TCRegisterOpsA
import Indefinite.LCBell
import QIT.Util.Matrix

/-!
# Tier C shared layer: Bell pairs, swaps and the register maps (`TCRegisterOps`)

**Paper.** Section 3: `sec:paths` (a box Bell-pairs a fresh register with its output, the
reference is Bell-paired with the input) and `sec:causal` (the test of three Bell pairs and the
Pauli expansion `Φ_{Fu} - I/N = N⁻¹ ∑_{H ≠ I} H_F H_uᵀ`, eq. `(paulis)`).  Appendix C
(`app:locations`): Bell pairs sharing a register (`app:port`) and products of Bell pairs with a
common center; a partial transpose costs at most `n` in norm (`app:sequences`).  Appendix D
(`app:weights`, subsection `app:symbols` "Bell pairs with weights"): `K Φ_{Yj} K =
R' Φ_{Yj} R'`, eq. `(transfer)` with the normalized partial trace `av_Y` and the partial
transpose `T_Y`, and the average `av_{O_t}` over a fresh register.

**Plan.** Tier C outline 3.3 ("Registers": the operators `op1`, `op2`, `bellAt`,
`swapAt`, `avAt`, `ptAt` of LApp §5.1 `LAppRegisters`, `LAppRegisterOps`), 5.1 (row
`TCRegisterOps`: `bellAt`, `swapAt`, `avAt`, `ptAt`; `bell_transfer`, `avAt_bell`,
`bell_contract`, `ptAt_bell`, `norm_ptAt_le`) and resolution R6 (one configuration type for LC
and LApp).  Source: lower-bound appendix outline 5.1 (`LAppRegisterOps`).  Consumers:
`LAppTransfer`, `LAppBellWords`, `LAppSymSectors`, `LAppTestsLow` (and through them the rest of
LApp).

The register maps `avAt`, `ptAt` and their generic lemmas (including `norm_ptAt_le`) are in
`TCRegisterOpsA`, which this file re-exports; consumers import this file only.

## Contents

For a register layout `ℛ : Regs Ω L k` (`TCRegisters`), `n = 2 ^ k`, `N = 4 ^ k`:

* `ℛ.bellAt a b = ℛ.op2 a b (LC.bellProj (Dat k))`, the Bell projector `Φ_{ab}`, and
  `ℛ.swapAt a b = ℛ.op2 a b (LC.swapMatrix (Dat k))`, the swap `SWAP_{ab}` of the two
  registers; symmetry (`bellAt_comm`, `swapAt_comm`), `bellAt_isHermitian`, `bellAt_mul_self`,
  `swapAt_isHermitian`, `swapAt_mul_self`, `swapAt_mul_op1` (`SWAP A_a = A_b SWAP`).
* `bellAt_eq_sum_pauli`: `Φ_{ab} = N⁻¹ ∑_P (P)_a (Pᵀ)_b` (eq. `(paulis)`, from
  `LC.bell_expansion`).
* **Transfer** `bell_transfer : Φ_{ab} A_a = Φ_{ab} (Aᵀ)_b` and `bell_transfer_left :
  A_a Φ_{ab} = (Aᵀ)_b Φ_{ab}`.
* `bellAt_mul_op1_mul_bellAt_right/left`: `Φ_{ab} M_b Φ_{ab} = (Tr M / n) Φ_{ab}` (and with
  `M_a`).
* **Contraction** `bell_contract : Φ_{ab} Φ_{bc} Φ_{ab} = N⁻¹ Φ_{ab} P_c` for distinct
  `a, b, c`, where `P_c = op1 c 1`.
* Maps on a pair operator: `ptAt_op2 : (B_{ab})^{T_a} = (B^{T_A})_{ab}`,
  `ptAt_op2_right` (`T_b`, `B^{T_B}`), `avAt_op2 : av_a B_{ab} = n⁻¹ (I ⊗ Tr_A B)_{ab}`,
  `avAt_op2_right` (`n⁻¹ (Tr_B B ⊗ I)_{ab}`), with QIT's `partialTransposeA/B`,
  `partialTraceA/B`.
* **Bell pairs** `avAt_bell : av_a Φ_{ab} = N⁻¹ (I)_{ab}` and `avAt_bell_right` (averaging
  over `b`), `ptAt_bell : Φ_{ab}^{T_a} = n⁻¹ SWAP_{ab}` and `ptAt_bell_right`.
* (In `TCRegisterOpsA`.) `avAt`, `ptAt`, their entries, algebra, positivity and the norm bounds
  `norm_avAt_le`, `norm_ptAt_le : ‖X^{T_a}‖ ≤ n ‖X‖`.

## Conventions

* `n = (2 ^ k : ℂ)`, `N = (4 ^ k : ℂ)` (as in `LCPauli`); `Fintype.card (Dat k) = 2 ^ k` is
  `TC.card_dat`.  `LC.bellProj ι` (`LCPauli`) has entries `[x.1 = x.2 ∧ y.1 = y.2] / card ι`;
  `LC.swapMatrix ι` (`LCBellA`) has entries `[x.1 = y.2 ∧ x.2 = y.1]`.
* **Zero convention** (`TCRegisters`): `op2 a b B` is `0` on the configurations where `a` or `b`
  holds no data.  Hence an identity whose left side involves a register that its right side does
  not carries the presence projector on the right: the source plan's `avAt_bell` (right side
  `N⁻¹ • 1`) is stated with `op2 a b 1 = op1 a 1 * op1 b 1` (the projector onto the
  configurations carrying both registers) in place of `1`, and the source plan's
  `bell_contract` (right side `N⁻¹ • Φ_{ab}`) with `Φ_{ab} * op1 c 1`.  Where every
  configuration under consideration carries the registers, these projectors act as `1`.
* **Block convention** of `avAt a`, `ptAt a` (`TCRegisterOpsA`): `av_a`, `T_a` on the block where
  `a` is present, the identity where `a` is absent, mixed blocks dropped.  So
  `avAt_one`, `ptAt_one` hold, and `avAt a (op1 a A) = (Tr A / n) • op1 a 1`.
* `op2 a a B` is not meaningful: every statement about a pair `(a, b)` assumes `a ≠ b`.
* No relabelling map is defined here: LApp's `relabel Y j X` (`X_{Y → j}`) is conjugation by
  `swapAt Y j` on the configurations carrying both registers, which the consumer defines
  (`swapAt_mul_op1`, `swapAt_mul_self`), or the consumer builds its operator at the target
  register directly (for example `ptAt j (1 + θ • ∑ i, bellAt j i)⁻¹`).

## Proof route

* `bell_transfer`, `bell_transfer_left`, `bellAt_comm`, `swapAt_comm`, `bellAt_mul_self`,
  `swapAt_mul_self`, `swapAt_mul_op1`, `bellAt_eq_sum_pauli`, `bellAt_mul_op1_mul_bellAt_left`,
  `ptAt_bell`, `ptAt_bell_right`, `avAt_bell`, `avAt_bell_right` are proved from the mixed
  products of `TCRegisters` (`op2_mul_op1_left/right`, `op1_mul_op2_left/right`, `op2_mul`,
  `op2_swap`), the matrix identities of `LCBellA`/`LCPauli` (`bellProj_mul_kronecker_one`,
  `kronecker_one_mul_bellProj`, `partialTransposeA_bellProj`, `partialTraceA_bellProj`,
  `swapMatrix_mul_kronecker_mul_swapMatrix`, `bell_expansion`) and the open lemmas below.
* `bellAt_mul_op1_mul_bellAt_right`: `op2_mul_op1_right`, `op2_mul` reduce it to the matrix
  identity `Φ (1 ⊗ M) Φ = (Tr M / n) • Φ` (entrywise from `LC.bellProj_apply`:
  `(Φ (1 ⊗ M) Φ) x y = [x.1 = x.2 ∧ y.1 = y.2] n⁻² ∑_i M i i`), then `card_dat`.
* `bell_contract`: expand `Φ_{bc} = N⁻¹ ∑_P P_b (Pᵀ)_c` (`bellAt_eq_sum_pauli`); `(Pᵀ)_c`
  commutes with `Φ_{ab}` (`op1_op2_commute`, `c ∉ {a, b}`), so each term is
  `Φ_{ab} P_b Φ_{ab} (Pᵀ)_c = (Tr P / n) Φ_{ab} (Pᵀ)_c`
  (`bellAt_mul_op1_mul_bellAt_right`); `LC.trace_pauli` leaves only `P = 0`
  (`LC.pauli_zero`, `Tr I = n`), giving `N⁻¹ Φ_{ab} (I)_c`.
* `ptAt_op2`: by `ptAt_apply`, `op1_mul_op2_left` and `op2_mul_op1_left` each term is
  `op2 a b ((E_{vw} ⊗ 1) B (E_{vw} ⊗ 1))`, the `Q` term vanishes (`op1 a 1 * op2 a b B =
  op2 a b B`), and `∑_{v,w} (E_{vw} ⊗ 1) B (E_{vw} ⊗ 1) = QIT.partialTransposeA B` entrywise
  (`Matrix.single_apply`, `Matrix.kronecker_apply`).  `avAt_op2` the same with
  `∑_{v,w} (E_{vw} ⊗ 1) B (E_{wv} ⊗ 1) = 1 ⊗ QIT.partialTraceA B`.  The `_right` versions
  by `op2_swap` (or the same computation with `op1_mul_op2_right`, `op2_mul_op1_right`).
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix

namespace Indefinite.TC

noncomputable section

namespace Regs

section Defs

variable {Ω : Type*} [DecidableEq Ω] {L k : ℕ} (ℛ : Regs Ω L k)

/-- The **Bell projector** `Φ_{ab}` on the registers `a`, `b` (meaningful for `a ≠ b`):
`LC.bellProj` on the pair, `0` where `a` or `b` holds no data. -/
def bellAt (a b : Addr L) : Matrix Ω Ω ℂ :=
  ℛ.op2 a b (LC.bellProj (Dat k))

/-- The **swap** `SWAP_{ab}` of the registers `a`, `b` (meaningful for `a ≠ b`): `LC.swapMatrix`
on the pair, `0` where `a` or `b` holds no data. -/
def swapAt (a b : Addr L) : Matrix Ω Ω ℂ :=
  ℛ.op2 a b (LC.swapMatrix (Dat k))

/-- `Φ_{ba} = Φ_{ab}`. -/
theorem bellAt_comm {a b : Addr L} (hab : a ≠ b) : ℛ.bellAt b a = ℛ.bellAt a b := by
  simp only [bellAt]
  rw [ℛ.op2_swap hab]
  congr 1
  ext x y
  rw [submatrix_apply, LC.bellProj_apply, LC.bellProj_apply]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- `SWAP_{ba} = SWAP_{ab}`. -/
theorem swapAt_comm {a b : Addr L} (hab : a ≠ b) : ℛ.swapAt b a = ℛ.swapAt a b := by
  simp only [swapAt]
  rw [ℛ.op2_swap hab]
  congr 1
  ext x y
  rw [submatrix_apply, LC.swapMatrix_apply, LC.swapMatrix_apply]
  exact if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl

theorem bellAt_isHermitian {a b : Addr L} (hab : a ≠ b) : (ℛ.bellAt a b).IsHermitian :=
  ℛ.op2_isHermitian hab LC.bellProj_isHermitian

theorem swapAt_isHermitian {a b : Addr L} (hab : a ≠ b) : (ℛ.swapAt a b).IsHermitian :=
  ℛ.op2_isHermitian hab LC.swapMatrix_isHermitian

end Defs

section Fin

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : Regs Ω L k)

/-! ### Bell projectors and swaps -/

/-- `Φ_{ab}` is a projector. -/
theorem bellAt_mul_self {a b : Addr L} (hab : a ≠ b) :
    ℛ.bellAt a b * ℛ.bellAt a b = ℛ.bellAt a b := by
  rw [bellAt, ← ℛ.op2_mul hab, LC.bellProj_mul_self]

/-- `SWAP_{ab}² = P_a P_b` (the projector onto the configurations carrying both registers,
`op2_one`). -/
theorem swapAt_mul_self {a b : Addr L} (hab : a ≠ b) :
    ℛ.swapAt a b * ℛ.swapAt a b = ℛ.op2 a b 1 := by
  rw [swapAt, ← ℛ.op2_mul hab, LC.swapMatrix_mul_self]

/-- The swap moves an operator from register `a` to register `b`:
`SWAP_{ab} A_a = A_b SWAP_{ab}`. -/
theorem swapAt_mul_op1 {a b : Addr L} (hab : a ≠ b) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.swapAt a b * ℛ.op1 a A = ℛ.op1 b A * ℛ.swapAt a b := by
  rw [swapAt, ℛ.op2_mul_op1_left hab, ℛ.op1_mul_op2_right hab,
    ← LC.swapMatrix_mul_kronecker_mul_swapMatrix A 1]
  simp only [Matrix.mul_assoc, LC.swapMatrix_mul_self, Matrix.mul_one]

/-- The Pauli expansion of a Bell pair (paper eq. `(paulis)`): `Φ_{ab} = N⁻¹ ∑_P P_a (Pᵀ)_b`. -/
theorem bellAt_eq_sum_pauli {a b : Addr L} (hab : a ≠ b) :
    ℛ.bellAt a b =
      (4 ^ k : ℂ)⁻¹ • ∑ P : LC.PIdx k, ℛ.op1 a (LC.pauli P) * ℛ.op1 b (LC.pauli P)ᵀ := by
  rw [bellAt, LC.bell_expansion, ℛ.op2_smul, ℛ.op2_sum]
  congr 1
  exact Finset.sum_congr rfl fun P _ => (ℛ.op1_mul_op1 hab _ _).symm

/-! ### Transfer and contraction -/

/-- **Bell transfer**: `Φ_{ab} A_a = Φ_{ab} (Aᵀ)_b`. -/
theorem bell_transfer {a b : Addr L} (hab : a ≠ b) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.bellAt a b * ℛ.op1 a A = ℛ.bellAt a b * ℛ.op1 b Aᵀ := by
  rw [bellAt, ℛ.op2_mul_op1_left hab, ℛ.op2_mul_op1_right hab, LC.bellProj_mul_kronecker_one]

/-- Bell transfer on the left: `A_a Φ_{ab} = (Aᵀ)_b Φ_{ab}`. -/
theorem bell_transfer_left {a b : Addr L} (hab : a ≠ b) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a A * ℛ.bellAt a b = ℛ.op1 b Aᵀ * ℛ.bellAt a b := by
  rw [bellAt, ℛ.op1_mul_op2_left hab, ℛ.op1_mul_op2_right hab, LC.kronecker_one_mul_bellProj]

private theorem bellProj_mul_apply (M : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ)
    (x y : Dat k × Dat k) :
    (LC.bellProj (Dat k) * M) x y =
      if x.1 = x.2 then (2 ^ k : ℂ)⁻¹ * ∑ i : Dat k, M (i, i) y else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hx : x.1 = x.2
  · simp only [LC.bellProj_apply, hx, true_and, if_true, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, Finset.mul_sum, card_dat, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [LC.bellProj_apply, hx, false_and, if_false, zero_mul, Finset.sum_const_zero]

private theorem mul_bellProj_apply (M : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ)
    (x y : Dat k × Dat k) :
    (M * LC.bellProj (Dat k)) x y =
      if y.1 = y.2 then (∑ i : Dat k, M x (i, i)) * (2 ^ k : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hy : y.1 = y.2
  · simp only [LC.bellProj_apply, hy, and_true, if_true, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, Finset.sum_mul, card_dat, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [LC.bellProj_apply, hy, and_false, if_false, mul_zero, Finset.sum_const_zero]

/-- `Φ_{ab} M_b Φ_{ab} = (Tr M / n) Φ_{ab}`. -/
theorem bellAt_mul_op1_mul_bellAt_right {a b : Addr L} (hab : a ≠ b)
    (M : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.bellAt a b * ℛ.op1 b M * ℛ.bellAt a b = (M.trace / 2 ^ k) • ℛ.bellAt a b := by
  rw [bellAt, ℛ.op2_mul_op1_right hab, ← ℛ.op2_mul hab, ← ℛ.op2_smul]
  refine congrArg (ℛ.op2 a b) ?_
  ext x y
  rw [mul_bellProj_apply, Matrix.smul_apply, smul_eq_mul, LC.bellProj_apply]
  have hrow : ∀ j : Dat k,
      (LC.bellProj (Dat k) * ((1 : Matrix (Dat k) (Dat k) ℂ) ⊗ₖ M)) x (j, j) =
        if x.1 = x.2 then (2 ^ k : ℂ)⁻¹ * M j j else 0 := by
    intro j
    rw [bellProj_mul_apply]
    by_cases hx : x.1 = x.2
    · rw [if_pos hx, if_pos hx]
      congr 1
      simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg hx, if_neg hx]
  by_cases hy : y.1 = y.2
  · rw [if_pos hy]
    by_cases hx : x.1 = x.2
    · rw [if_pos (show x.1 = x.2 ∧ y.1 = y.2 from ⟨hx, hy⟩)]
      simp only [hrow, hx, if_true, ← Finset.mul_sum, card_dat, Nat.cast_pow, Nat.cast_ofNat,
        div_eq_mul_inv]
      change (2 ^ k : ℂ)⁻¹ * M.trace * (2 ^ k : ℂ)⁻¹ = M.trace * (2 ^ k : ℂ)⁻¹ * (2 ^ k : ℂ)⁻¹
      ring
    · rw [if_neg (show ¬(x.1 = x.2 ∧ y.1 = y.2) from fun h => hx h.1)]
      simp only [hrow, hx, if_false, Finset.sum_const_zero, zero_mul, mul_zero]
  · rw [if_neg hy, if_neg (show ¬(x.1 = x.2 ∧ y.1 = y.2) from fun h => hy h.2), mul_zero]

/-- `Φ_{ab} M_a Φ_{ab} = (Tr M / n) Φ_{ab}`. -/
theorem bellAt_mul_op1_mul_bellAt_left {a b : Addr L} (hab : a ≠ b)
    (M : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.bellAt a b * ℛ.op1 a M * ℛ.bellAt a b = (M.trace / 2 ^ k) • ℛ.bellAt a b := by
  rw [ℛ.bell_transfer hab M, ℛ.bellAt_mul_op1_mul_bellAt_right hab Mᵀ, Matrix.trace_transpose]

/-- **Bell contraction**: for distinct registers `a, b, c`,
`Φ_{ab} Φ_{bc} Φ_{ab} = N⁻¹ Φ_{ab} P_c` with `P_c = op1 c 1` (the source plan's
`N⁻¹ Φ_{ab}`, with the presence projector of `c` required by the zero convention). -/
theorem bell_contract {a b c : Addr L} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ℛ.bellAt a b * ℛ.bellAt b c * ℛ.bellAt a b =
      (4 ^ k : ℂ)⁻¹ • (ℛ.bellAt a b * ℛ.op1 c 1) := by
  rw [ℛ.bellAt_eq_sum_pauli hbc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) ?_
  rw [Finset.sum_eq_single (0 : LC.PIdx k)]
  · have hcomm : Commute (ℛ.op1 c (1 : Matrix (Dat k) (Dat k) ℂ)) (ℛ.bellAt a b) :=
      ℛ.op1_op2_commute hab hac.symm hbc.symm 1 (LC.bellProj (Dat k))
    calc ℛ.bellAt a b * (ℛ.op1 b (LC.pauli 0) * ℛ.op1 c (LC.pauli 0)ᵀ) * ℛ.bellAt a b
        = (ℛ.bellAt a b * ℛ.op1 b 1) * (ℛ.op1 c 1 * ℛ.bellAt a b) := by
          simp only [LC.pauli_zero, Matrix.transpose_one, Matrix.mul_assoc]
      _ = (ℛ.bellAt a b * ℛ.op1 b 1 * ℛ.bellAt a b) * ℛ.op1 c 1 := by
          rw [hcomm.eq]; simp only [Matrix.mul_assoc]
      _ = ℛ.bellAt a b * ℛ.op1 c 1 := by
          rw [ℛ.bellAt_mul_op1_mul_bellAt_right hab 1, Matrix.trace_one, card_dat, Nat.cast_pow,
            Nat.cast_ofNat, div_self (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul]
  · intro P _ hP
    have hcomm : Commute (ℛ.op1 c (LC.pauli P)ᵀ) (ℛ.bellAt a b) :=
      ℛ.op1_op2_commute hab hac.symm hbc.symm (LC.pauli P)ᵀ (LC.bellProj (Dat k))
    calc ℛ.bellAt a b * (ℛ.op1 b (LC.pauli P) * ℛ.op1 c (LC.pauli P)ᵀ) * ℛ.bellAt a b
        = (ℛ.bellAt a b * ℛ.op1 b (LC.pauli P)) * (ℛ.op1 c (LC.pauli P)ᵀ * ℛ.bellAt a b) := by
          simp only [Matrix.mul_assoc]
      _ = (ℛ.bellAt a b * ℛ.op1 b (LC.pauli P) * ℛ.bellAt a b) * ℛ.op1 c (LC.pauli P)ᵀ := by
          rw [hcomm.eq]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [ℛ.bellAt_mul_op1_mul_bellAt_right hab, LC.trace_pauli, if_neg hP, zero_div,
            zero_smul, Matrix.zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-! ### Averages and partial transposes of pair operators -/

private theorem Q_mul_op2_left {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    (1 - ℛ.op1 a 1) * ℛ.op2 a b B = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, ℛ.op1_mul_op2_left hab, one_kronecker_one, Matrix.one_mul,
    sub_self]

private theorem kron_one_mul_apply (A : Matrix (Dat k) (Dat k) ℂ)
    (Y : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) (i j : Dat k) (y : Dat k × Dat k) :
    ((A ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ)) * Y) (i, j) y = ∑ p : Dat k, A i p * Y (p, j) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem mul_kron_one_apply (Y : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) (x : Dat k × Dat k) (i' j' : Dat k) :
    (Y * (A ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ))) x (i', j') =
      ∑ q : Dat k, Y x (q, j') * A q i' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem single_kron_one_sandwich_apply (v w v' w' : Dat k)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) (i j i' j' : Dat k) :
    ((Matrix.single v w (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ)) * B *
        (Matrix.single v' w' (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ))) (i, j) (i', j') =
      if v = i ∧ w' = i' then B (w, j) (v', j') else 0 := by
  rw [mul_kron_one_apply]
  have hinner : ∀ q : Dat k,
      ((Matrix.single v w (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ)) * B) (i, j) (q, j') =
        if v = i then B (w, j) (q, j') else 0 := by
    intro q
    rw [kron_one_mul_apply]
    by_cases hvi : v = i
    · rw [if_pos hvi, Finset.sum_eq_single w]
      · rw [Matrix.single_apply, if_pos ⟨hvi, rfl⟩, one_mul]
      · intro p _ hp
        rw [Matrix.single_apply, if_neg fun h => hp h.2.symm, zero_mul]
      · intro hw
        exact absurd (Finset.mem_univ w) hw
    · rw [if_neg hvi]
      exact Finset.sum_eq_zero fun p _ => by
        rw [Matrix.single_apply, if_neg fun h => hvi h.1, zero_mul]
  simp only [hinner]
  by_cases hvi : v = i
  · by_cases hwi : w' = i'
    · simp only [if_pos hvi, if_pos (show v = i ∧ w' = i' from ⟨hvi, hwi⟩)]
      rw [Finset.sum_eq_single v']
      · rw [Matrix.single_apply, if_pos ⟨rfl, hwi⟩, mul_one]
      · intro q _ hq
        rw [Matrix.single_apply, if_neg fun h => hq h.1.symm, mul_zero]
      · intro hv'
        exact absurd (Finset.mem_univ v') hv'
    · simp only [if_pos hvi, if_neg (show ¬(v = i ∧ w' = i') from fun h => hwi h.2)]
      exact Finset.sum_eq_zero fun q _ => by
        rw [Matrix.single_apply, if_neg fun h => hwi h.2, mul_zero]
  · simp only [if_neg hvi, if_neg (show ¬(v = i ∧ w' = i') from fun h => hvi h.1), zero_mul,
      Finset.sum_const_zero]

/-- `(B_{ab})^{T_a} = (B^{T_A})_{ab}`. -/
theorem ptAt_op2 {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.ptAt a (ℛ.op2 a b B) = ℛ.op2 a b (QIT.partialTransposeA B) := by
  rw [ℛ.ptAt_apply, Q_mul_op2_left ℛ hab, Matrix.zero_mul, add_zero]
  have hterm : ∀ v w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * ℛ.op2 a b B * ℛ.op1 a (Matrix.single v w 1) =
        ℛ.op2 a b ((Matrix.single v w (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ)) * B *
          (Matrix.single v w (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ))) := by
    intro v w
    rw [ℛ.op1_mul_op2_left hab, ℛ.op2_mul_op1_left hab]
  simp only [hterm, ← ℛ.op2_sum]
  refine congrArg (ℛ.op2 a b) ?_
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.sum_apply, single_kron_one_sandwich_apply, QIT.partialTransposeA_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i']
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro w _ hw
      rw [if_neg fun h => hw h.2]
    · intro hi'
      exact absurd (Finset.mem_univ i') hi'
  · intro v _ hv
    exact Finset.sum_eq_zero fun w _ => if_neg fun h => hv h.1
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `(B_{ab})^{T_b} = (B^{T_B})_{ab}`. -/
theorem ptAt_op2_right {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.ptAt b (ℛ.op2 a b B) = ℛ.op2 a b (QIT.partialTransposeB B) := by
  have hswap : ℛ.op2 a b B = ℛ.op2 b a (B.submatrix Prod.swap Prod.swap) := by
    rw [ℛ.op2_swap hab]
    refine congrArg (ℛ.op2 a b) ?_
    ext ⟨i, j⟩ ⟨i', j'⟩
    rfl
  rw [hswap, ℛ.ptAt_op2 hab.symm, ℛ.op2_swap hab]
  refine congrArg (ℛ.op2 a b) ?_
  ext ⟨i, j⟩ ⟨i', j'⟩
  rfl

/-- `av_a B_{ab} = n⁻¹ (I ⊗ Tr_A B)_{ab}`. -/
theorem avAt_op2 {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.avAt a (ℛ.op2 a b B) = (2 ^ k : ℂ)⁻¹ • ℛ.op2 a b (1 ⊗ₖ QIT.partialTraceA B) := by
  rw [ℛ.avAt_apply, Q_mul_op2_left ℛ hab, Matrix.zero_mul, add_zero]
  have hterm : ∀ v w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * ℛ.op2 a b B * ℛ.op1 a (Matrix.single w v 1) =
        ℛ.op2 a b ((Matrix.single v w (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ)) * B *
          (Matrix.single w v (1 : ℂ) ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ))) := by
    intro v w
    rw [ℛ.op1_mul_op2_left hab, ℛ.op2_mul_op1_left hab]
  simp only [hterm, ← ℛ.op2_sum]
  refine congrArg (fun M => (2 ^ k : ℂ)⁻¹ • ℛ.op2 a b M) ?_
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.sum_apply, single_kron_one_sandwich_apply, Matrix.kronecker_apply,
    Matrix.one_apply, QIT.partialTraceA]
  by_cases hi : i = i'
  · rw [if_pos hi, one_mul, Finset.sum_eq_single i]
    · simp only [hi, and_self, if_true]
    · intro v _ hv
      exact Finset.sum_eq_zero fun w _ => if_neg fun h => hv h.1
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · rw [if_neg hi, zero_mul]
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ =>
      if_neg fun h => hi (h.1.symm.trans h.2)

/-- `av_b B_{ab} = n⁻¹ (Tr_B B ⊗ I)_{ab}`. -/
theorem avAt_op2_right {a b : Addr L} (hab : a ≠ b)
    (B : Matrix (Dat k × Dat k) (Dat k × Dat k) ℂ) :
    ℛ.avAt b (ℛ.op2 a b B) = (2 ^ k : ℂ)⁻¹ • ℛ.op2 a b (QIT.partialTraceB B ⊗ₖ 1) := by
  have hswap : ℛ.op2 a b B = ℛ.op2 b a (B.submatrix Prod.swap Prod.swap) := by
    rw [ℛ.op2_swap hab]
    refine congrArg (ℛ.op2 a b) ?_
    ext ⟨i, j⟩ ⟨i', j'⟩
    rfl
  rw [hswap, ℛ.avAt_op2 hab.symm, ℛ.op2_swap hab]
  refine congrArg (fun M => (2 ^ k : ℂ)⁻¹ • ℛ.op2 a b M) ?_
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.kronecker_apply, QIT.partialTraceA,
    QIT.partialTraceB]
  rw [mul_comm]

/-! ### Bell pairs under `ptAt` and `avAt` -/

/-- **The partial transpose of a Bell pair** is the scaled swap: `Φ_{ab}^{T_a} = n⁻¹ SWAP_{ab}`. -/
theorem ptAt_bell {a b : Addr L} (hab : a ≠ b) :
    ℛ.ptAt a (ℛ.bellAt a b) = (2 ^ k : ℂ)⁻¹ • ℛ.swapAt a b := by
  rw [bellAt, swapAt, ℛ.ptAt_op2 hab, LC.partialTransposeA_bellProj, ℛ.op2_smul, card_dat,
    Nat.cast_pow, Nat.cast_ofNat]

/-- `Φ_{ab}^{T_b} = n⁻¹ SWAP_{ab}`. -/
theorem ptAt_bell_right {a b : Addr L} (hab : a ≠ b) :
    ℛ.ptAt b (ℛ.bellAt a b) = (2 ^ k : ℂ)⁻¹ • ℛ.swapAt a b := by
  rw [← ℛ.bellAt_comm hab, ℛ.ptAt_bell hab.symm, ℛ.swapAt_comm hab]

/-- **Averaging one half of a Bell pair**: `av_a Φ_{ab} = N⁻¹ P_a P_b` (the source plan's
`N⁻¹ • 1`, with the presence projector `op2 a b 1 = op1 a 1 * op1 b 1` required by the zero
convention). -/
theorem avAt_bell {a b : Addr L} (hab : a ≠ b) :
    ℛ.avAt a (ℛ.bellAt a b) = (4 ^ k : ℂ)⁻¹ • ℛ.op2 a b 1 := by
  rw [bellAt, ℛ.avAt_op2 hab, LC.partialTraceA_bellProj, kronecker_smul, one_kronecker_one,
    ℛ.op2_smul, smul_smul, card_dat, Nat.cast_pow, Nat.cast_ofNat,
    show (4 : ℂ) = 2 * 2 by norm_num, mul_pow, mul_inv]

/-- `av_b Φ_{ab} = N⁻¹ P_a P_b`. -/
theorem avAt_bell_right {a b : Addr L} (hab : a ≠ b) :
    ℛ.avAt b (ℛ.bellAt a b) = (4 ^ k : ℂ)⁻¹ • ℛ.op2 a b 1 := by
  rw [← ℛ.bellAt_comm hab, ℛ.avAt_bell hab.symm, ℛ.op2_one hab.symm, ℛ.op2_one hab,
    (ℛ.op1_commute hab.symm 1 1).eq]

end Fin

end Regs

end

end Indefinite.TC
