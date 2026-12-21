import Indefinite.TCRegisters
import Indefinite.LCPauli
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tier C shared layer: averaging and partial transpose on a register (`TCRegisterOpsA`)

**Paper.** Appendix D (`app:weights`), subsection `app:symbols` ("Bell pairs with weights"):
the weights `R_s` of eq. `(weightsE)` are partial transposes on the common center `Y`,
`R_s = [(I + λ ∑_{i<s} Φ_{Y I_i})⁻¹]^{T_Y}_{Y → I_s}`; eq. `(transfer)`
`K^{T_Y} = (I + θ av_Y K)[I + θ(I + S^{T_Y})]⁻¹` uses the normalized partial trace
`av_Y X = I_Y / n ⊗ Tr_Y X` (the `\av` of the paper), as does the average `av_{O_t} E_{st}` over
a fresh register later in Appendix D.  Appendix C (`app:locations`, subsection
`app:sequences`): a partial transpose has norm cost at most `n` ("bound the `n`-by-`n` block
matrix by its blocks").

**Plan.** Tier C outline 3.3 ("Registers": the operators `avAt`, `ptAt` of LApp §5.1
`LAppRegisterOps`), 5.1 (row `TCRegisterOps`) and resolution R6 (the register operators act on
LC's configuration type).  Source: lower-bound appendix outline 5.1 (`LAppRegisterOps`: `avAt`
"normalized partial trace ⊗ I/n", `ptAt` "partial transpose", `norm_ptAt_le`).

This file is the first, self-contained part of `TCRegisterOps`: the two register maps and their
generic lemmas.  `TCRegisterOps` imports it and adds the Bell projectors `bellAt` and the swaps
`swapAt`; consumers (`LAppTransfer`, `LAppBellWords`, `LAppSymSectors`, `LAppTestsLow`, ...)
import `TCRegisterOps` only.

## Contents

For a register layout `ℛ : Regs Ω L k` on a finite configuration type `Ω` (`n = 2^k` levels,
`Dat k = Fin k → Fin 2`), a register `a`, `P = op1 a 1` (the configurations where `a` holds
data) and `Q = 1 - P`:

* `ℛ.avAt a : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ`, the normalized partial trace on `a`,
  `avAt a X = n⁻¹ ∑_{v,w} E_{vw} X E_{wv} + Q X Q` with `E_{vw} = op1 a (single v w 1)`
  (`avAt_apply`): on the block where `a` is present it is `I_a / n ⊗ Tr_a X`.
* `ℛ.ptAt a : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ`, the partial transpose on `a`,
  `ptAt a X = ∑_{v,w} E_{vw} X E_{vw} + Q X Q` (`ptAt_apply`): on the block where `a` is
  present it is `X^{T_a}`.
* Entries: `avAt_apply_of_get`, `ptAt_apply_of_get` (both configurations carry `a`, with values
  `u`, `u'`: `avAt a X ω ω' = [u = u'] n⁻¹ ∑_v X (set ω v) (set ω' v)` and
  `ptAt a X ω ω' = X (set ω u') (set ω' u)`), and `*_of_get_eq_none_left/right` (one of them
  does not: the entry is `X ω ω'` if neither carries `a`, else `0`).
* `avAt`: `avAt_one`, `avAt_op1` (`avAt a (op1 a A) = (Tr A / n) • op1 a 1`), `avAt_mul_left`,
  `avAt_mul_right`, `avAt_of_commute` (operators commuting with every `op1 a A` factor out),
  `avAt_mul_op1_comm` (cyclicity on `a`), `avAt_commute_op1`, `avAt_conjTranspose`,
  `trace_avAt`, `avAt_posSemidef`, `norm_avAt_le` (`‖avAt a X‖ ≤ ‖X‖`).
* `ptAt`: `ptAt_one`, `ptAt_op1` (`ptAt a (op1 a A) = op1 a Aᵀ`), `ptAt_mul_op1`
  (`(X A_a)^{T_a} = Aᵀ_a X^{T_a}`), `ptAt_op1_mul`, `ptAt_mul_left`, `ptAt_mul_right`,
  `ptAt_of_commute`, `ptAt_conjTranspose`, and the main estimate `norm_ptAt_le`
  (`‖ptAt a X‖ ≤ n ‖X‖`).

## Conventions

* `n = 2 ^ k` is written `(2 ^ k : ℂ)` (or `(2 : ℝ) ^ k` in norm bounds), as in `TCRegisters`
  and `LCPauli`; `Fintype.card (Dat k) = 2 ^ k` is `TC.card_dat`.
* **Block convention.**  Register `a` is a *partial* field: it is absent at some configurations
  (a blank slot, a label without data; zero convention of `TCRegisters`).  Both maps act on the
  block `P · P` as the paper's `av_a` and `T_a`, act as the **identity on the block `Q · Q`**
  where `a` is absent, and **drop the off-diagonal blocks** `P · Q`, `Q · P` (where `a` is
  present at one configuration but not the other, so neither operation is meaningful).  This is
  the choice under which the paper's identities hold verbatim on all of `Ω`:
  - `avAt_one`, `ptAt_one` (`av_Y I = I`, `I^{T_Y} = I`), so eq. `(transfer)` and the bound
    `(1 - λ) I ≤ av K` hold on the configurations without `Y` as well (with the zero convention,
    `avAt a 1 = op1 a 1`, they would fail there);
  - `ptAt_mul_op1` and `ptAt_op1_mul` hold without a presence hypothesis (keeping the
    off-diagonal blocks would break them);
  - `avAt` is the trace-preserving conditional expectation onto the commutant of
    `{op1 a A}`: unital, positive (`avAt_posSemidef`) and contractive (`norm_avAt_le`); and
    `ptAt` costs at most `n` in norm (`norm_ptAt_le`), because both are of the form
    `∑_i A_i X B_i` with `∑ A_i A_iᴴ, ∑ B_iᴴ B_i ≤ n` (resp. `= 1`).
  Operators built from registers other than `a` (`op1 b B`, `op2 b c B`, sums and products of
  those) commute with every `op1 a A` and pass through both maps (`avAt_mul_left`, ...).
* Norms: `open scoped Matrix.Norms.L2Operator` (the operator norm of Mathlib, the same scope
  that `TCOpNorm` uses); positivity: `Matrix.PosSemidef` with `open scoped ComplexOrder`.

## Proof route

* `avAt_apply`, `ptAt_apply` are proved (unfold, `LinearMap.sum_apply`,
  `LinearMap.mulLeftRight_apply`).
* Algebra of the matrix units: `op1_mul` with `Matrix.single_mul_single_same`,
  `single_mul_single_of_ne`, `single_mul_mul_single` (`single v w 1 * A * single v' w' 1 =
  A w v' • single v w'`), `Matrix.sum_single_one` (`∑ v, single v v 1 = 1`, so
  `∑ v, op1 a (single v v 1) = P`) and `Matrix.matrix_eq_sum_single`.  `P` is idempotent and
  `P * op1 a A = op1 a A = op1 a A * P` (`op1_mul`, `one_mul`), hence `Q * op1 a A = 0 =
  op1 a A * Q`; this kills the `Q X Q` term in `avAt_op1`, `ptAt_op1`, `ptAt_mul_op1`, ...
* `avAt_one`: `∑_{v,w} E_{vw} E_{wv} = n P`; `ptAt_one`: `∑_{v,w} E_{vw} E_{vw} = P`;
  `P + Q Q = 1`.
* `avAt_mul_left/right`, `ptAt_mul_left/right`: the hypothesis gives `Commute M E_{vw}` and
  `Commute M Q`; push `M` out of every term.
* `ptAt_mul_op1`: `op1 a A * E_{vw} = ∑_z A z v • E_{zw}` and
  `op1 a Aᵀ * E_{vw} = ∑_z A v z • E_{zw}`; reindex.  `ptAt_op1_mul` symmetric (or by
  `ptAt_conjTranspose`, `op1_conjTranspose`).
* `avAt_conjTranspose`, `ptAt_conjTranspose`: `(E_{vw})ᴴ = E_{wv}` (`op1_conjTranspose`,
  `Matrix.conjTranspose_single`), `Qᴴ = Q`, reindex the double sum.
* `avAt_posSemidef`: each term is `B X Bᴴ` (`B = E_{vw}` or `Q`),
  `Matrix.PosSemidef.mul_mul_conjTranspose_same`, `posSemidef_sum`, `PosSemidef.add`,
  `PosSemidef.smul` (`0 ≤ (2 ^ k : ℂ)⁻¹`).
* The entry lemmas: `Lens.op_mul_apply_of_get`, `Lens.mul_op_apply_of_get`,
  `Lens.op_apply_set`, `Lens.link_of_get` and the lens laws (`(ℛ.lawful a).get_set`,
  `set_set`, `set_get`); on the configurations without `a` use
  `Lens.op_mul_apply_of_get_eq_none`, `Lens.mul_op_apply_of_get_eq_none` (`P` vanishes there,
  so `Q` is the identity there).
* `avAt_mul_op1_comm`, `avAt_commute_op1`, `trace_avAt`: entrywise, or from the operator
  formula with `Matrix.trace_mul_comm`.
* `norm_ptAt_le`, `norm_avAt_le` (this module may not import `TCOpNorm`): the elementary
  operator bound `‖∑_i A_i X B_i‖ ≤ ‖∑_i A_i A_iᴴ‖^{1/2} ‖X‖ ‖∑_i B_iᴴ B_i‖^{1/2}`, proved by
  Cauchy–Schwarz on vectors (`Matrix.l2_opNorm_def`, `ContinuousLinearMap.opNorm_le_bound`):
  `|⟪x, ∑ A_i X B_i y⟫| ≤ ‖X‖ (∑ ‖A_iᴴ x‖²)^{1/2} (∑ ‖B_i y‖²)^{1/2}`.  For `ptAt`,
  `∑ A_i A_iᴴ = ∑ B_iᴴ B_i = n P + Q ≤ n` (as `n ≥ 1`); for `avAt` (weights `n^{-1/2}`) both are
  `P + Q = 1`.  Alternatively: both maps are block diagonal (`P`-block and `Q`-block); on the
  `P`-block, `ptAt` is the partial transpose of an `n × n` block matrix, whose norm is at most
  `n` times the largest block norm.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder
open Matrix

namespace Indefinite.TC

noncomputable section

namespace Regs

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : Regs Ω L k)

/-! ### The two register maps -/

/-- The **normalized partial trace** on register `a` (the paper's `av_a`):
`avAt a X = n⁻¹ ∑_{v,w} E_{vw} X E_{wv} + Q X Q`, where `E_{vw} = op1 a (single v w 1)` are the
matrix units on `a` and `Q = 1 - op1 a 1` projects onto the configurations without `a`.  On the
block where `a` is present this is `I_a / n ⊗ Tr_a X`; it is the identity on the block where `a`
is absent, and drops the two mixed blocks (block convention of the module docstring). -/
def avAt (a : Addr L) : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ :=
  (2 ^ k : ℂ)⁻¹ • (∑ v : Dat k, ∑ w : Dat k,
      LinearMap.mulLeftRight ℂ
        (ℛ.op1 a (Matrix.single v w (1 : ℂ)), ℛ.op1 a (Matrix.single w v (1 : ℂ)))) +
    LinearMap.mulLeftRight ℂ (1 - ℛ.op1 a 1, 1 - ℛ.op1 a 1)

/-- The **partial transpose** on register `a` (the paper's `X^{T_a}`):
`ptAt a X = ∑_{v,w} E_{vw} X E_{vw} + Q X Q`, with `E_{vw} = op1 a (single v w 1)` and
`Q = 1 - op1 a 1`.  On the block where `a` is present this is the transpose of the `a` indices;
it is the identity on the block where `a` is absent, and drops the two mixed blocks (block
convention of the module docstring). -/
def ptAt (a : Addr L) : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ :=
  (∑ v : Dat k, ∑ w : Dat k,
      LinearMap.mulLeftRight ℂ
        (ℛ.op1 a (Matrix.single v w (1 : ℂ)), ℛ.op1 a (Matrix.single v w (1 : ℂ)))) +
    LinearMap.mulLeftRight ℂ (1 - ℛ.op1 a 1, 1 - ℛ.op1 a 1)

/-- The operator formula for `avAt`. -/
theorem avAt_apply (a : Addr L) (X : Matrix Ω Ω ℂ) :
    ℛ.avAt a X =
      (2 ^ k : ℂ)⁻¹ • (∑ v : Dat k, ∑ w : Dat k,
          ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) +
        (1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1) := by
  simp only [avAt, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.mulLeftRight_apply]

/-- The operator formula for `ptAt`. -/
theorem ptAt_apply (a : Addr L) (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a X =
      (∑ v : Dat k, ∑ w : Dat k,
          ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) +
        (1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1) := by
  simp only [ptAt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.mulLeftRight_apply]

/-! ### Private helpers: the matrix units `E_{vw}`, `P` and `Q` -/

private theorem P_mul (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a 1 * ℛ.op1 a A = ℛ.op1 a A := by
  rw [← ℛ.op1_mul, Matrix.one_mul]

private theorem mul_P (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a A * ℛ.op1 a 1 = ℛ.op1 a A := by
  rw [← ℛ.op1_mul, Matrix.mul_one]

private theorem Q_mul (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    (1 - ℛ.op1 a 1) * ℛ.op1 a A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, P_mul ℛ a A, sub_self]

private theorem mul_Q (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a A * (1 - ℛ.op1 a 1) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_P ℛ a A, sub_self]

private theorem Q_mul_Q (a : Addr L) :
    (1 - ℛ.op1 a 1) * (1 - ℛ.op1 a 1) = (1 - ℛ.op1 a 1 : Matrix Ω Ω ℂ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, mul_Q ℛ a 1, sub_zero]

private theorem Q_conjTranspose (a : Addr L) :
    (1 - ℛ.op1 a 1)ᴴ = (1 - ℛ.op1 a 1 : Matrix Ω Ω ℂ) := by
  rw [conjTranspose_sub, conjTranspose_one, ℛ.op1_conjTranspose, conjTranspose_one]

private theorem E_mul_E_same (a : Addr L) (v w w' : Dat k) :
    ℛ.op1 a (Matrix.single v w 1) * ℛ.op1 a (Matrix.single w w' 1) =
      ℛ.op1 a (Matrix.single v w' 1) := by
  rw [← ℛ.op1_mul, single_mul_single_same, mul_one]

private theorem E_mul_E_ne (a : Addr L) {v w v' w' : Dat k} (h : w ≠ v') :
    ℛ.op1 a (Matrix.single v w 1) * ℛ.op1 a (Matrix.single v' w' 1) = 0 := by
  rw [← ℛ.op1_mul, Matrix.single_mul_single_of_ne (h := h), ℛ.op1_zero]

private theorem E_conjTranspose (a : Addr L) (v w : Dat k) :
    (ℛ.op1 a (Matrix.single v w (1 : ℂ)))ᴴ = ℛ.op1 a (Matrix.single w v 1) := by
  rw [ℛ.op1_conjTranspose, conjTranspose_single, star_one]

private theorem sum_E_diag (a : Addr L) :
    ∑ v : Dat k, ℛ.op1 a (Matrix.single v v (1 : ℂ)) = ℛ.op1 a 1 := by
  rw [← ℛ.op1_sum a Finset.univ (fun v => Matrix.single v v (1 : ℂ)), sum_single_one]

private theorem op1_eq_sum (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.op1 a A = ∑ x : Dat k, ∑ y : Dat k, A x y • ℛ.op1 a (Matrix.single x y 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  rw [ℛ.op1_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ℛ.op1_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← ℛ.op1_smul, smul_single, smul_eq_mul, mul_one]

private theorem op1_mul_E (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) (w v : Dat k) :
    ℛ.op1 a A * ℛ.op1 a (Matrix.single w v 1) =
      ∑ x : Dat k, A x w • ℛ.op1 a (Matrix.single x v 1) := by
  rw [op1_eq_sum ℛ a A, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_mul, Finset.sum_eq_single w]
  · rw [Matrix.smul_mul, E_mul_E_same]
  · intro y _ hy
    rw [Matrix.smul_mul, E_mul_E_ne ℛ a hy, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ w) h

private theorem E_mul_op1 (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) (v w : Dat k) :
    ℛ.op1 a (Matrix.single v w 1) * ℛ.op1 a A =
      ∑ y : Dat k, A w y • ℛ.op1 a (Matrix.single v y 1) := by
  rw [op1_eq_sum ℛ a A, Matrix.mul_sum, Finset.sum_eq_single w]
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, E_mul_E_same]
  · intro x _ hx
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.mul_smul, E_mul_E_ne ℛ a (Ne.symm hx), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ w) h

private theorem sum_const_dat {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : M) :
    ∑ _w : Dat k, x = (2 ^ k : ℂ) • x := by
  rw [Finset.sum_const, Finset.card_univ, card_dat, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem sum_const_pidx {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : M) :
    ∑ _P : LC.PIdx k, x = (4 ^ k : ℂ) • x := by
  rw [Finset.sum_const, Finset.card_univ, LC.card_pidx, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem sandwich_mul_left {M B C X : Matrix Ω Ω ℂ} (hB : Commute M B) :
    B * (M * X) * C = M * (B * X * C) := by
  rw [← Matrix.mul_assoc B M X, ← hB.eq, Matrix.mul_assoc M B X, Matrix.mul_assoc M (B * X) C]

private theorem sandwich_mul_right {M B C X : Matrix Ω Ω ℂ} (hC : Commute M C) :
    B * (X * M) * C = B * X * C * M := by
  rw [Matrix.mul_assoc B (X * M) C, Matrix.mul_assoc X M C, hC.eq, ← Matrix.mul_assoc X C M,
    ← Matrix.mul_assoc B (X * C) M, ← Matrix.mul_assoc B X C]

/-! ### Private helpers: entries -/

private theorem E_mul_apply {a : Addr L} {ω : Ω} {u : Dat k} (hω : (ℛ.lens a).get ω = some u)
    (v w : Dat k) (M : Matrix Ω Ω ℂ) (ω'' : Ω) :
    (ℛ.op1 a (Matrix.single v w 1) * M) ω ω'' =
      if u = v then M ((ℛ.lens a).set ω w) ω'' else 0 := by
  refine (Lens.op_mul_apply_of_get (ℛ.lawful a) hω (Matrix.single v w 1) M ω'').trans ?_
  by_cases huv : u = v
  · rw [if_pos huv, Finset.sum_eq_single w]
    · rw [single_apply, if_pos (show v = u ∧ w = w from ⟨huv.symm, rfl⟩), one_mul]
    · intro y _ hy
      rw [single_apply, if_neg (show ¬(v = u ∧ w = y) from fun h => hy h.2.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ w) h
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [single_apply, if_neg (show ¬(v = u ∧ w = y) from fun h => huv h.1.symm), zero_mul]

private theorem mul_E_apply {a : Addr L} {ω' : Ω} {u' : Dat k}
    (hω' : (ℛ.lens a).get ω' = some u') (v w : Dat k) (M : Matrix Ω Ω ℂ) (ω : Ω) :
    (M * ℛ.op1 a (Matrix.single v w 1)) ω ω' =
      if u' = w then M ω ((ℛ.lens a).set ω' v) else 0 := by
  refine (Lens.mul_op_apply_of_get (ℛ.lawful a) hω' (Matrix.single v w 1) M ω).trans ?_
  by_cases huw : u' = w
  · rw [if_pos huw, Finset.sum_eq_single v]
    · rw [single_apply, if_pos (show v = v ∧ w = u' from ⟨rfl, huw.symm⟩), mul_one]
    · intro y _ hy
      rw [single_apply, if_neg (show ¬(v = y ∧ w = u') from fun h => hy h.1.symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ v) h
  · rw [if_neg huw]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [single_apply, if_neg (show ¬(v = y ∧ w = u') from fun h => huw h.2.symm), mul_zero]

private theorem P_mul_apply_of_get {a : Addr L} {ω : Ω} {u : Dat k}
    (hω : (ℛ.lens a).get ω = some u) (M : Matrix Ω Ω ℂ) (ω'' : Ω) :
    (ℛ.op1 a 1 * M) ω ω'' = M ω ω'' := by
  refine (Lens.op_mul_apply_of_get (ℛ.lawful a) hω (1 : Matrix (Dat k) (Dat k) ℂ) M ω'').trans ?_
  rw [Finset.sum_eq_single u]
  · rw [one_apply_eq, one_mul, (ℛ.lawful a).set_get ω u hω]
  · intro y _ hy
    rw [one_apply_ne (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ u) h

private theorem mul_P_apply_of_get {a : Addr L} {ω' : Ω} {u' : Dat k}
    (hω' : (ℛ.lens a).get ω' = some u') (M : Matrix Ω Ω ℂ) (ω : Ω) :
    (M * ℛ.op1 a 1) ω ω' = M ω ω' := by
  refine (Lens.mul_op_apply_of_get (ℛ.lawful a) hω' (1 : Matrix (Dat k) (Dat k) ℂ) M ω).trans ?_
  rw [Finset.sum_eq_single u']
  · rw [one_apply_eq, mul_one, (ℛ.lawful a).set_get ω' u' hω']
  · intro y _ hy
    rw [one_apply_ne hy, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ u') h

private theorem Q_mul_apply_of_get {a : Addr L} {ω : Ω} {u : Dat k}
    (hω : (ℛ.lens a).get ω = some u) (M : Matrix Ω Ω ℂ) (ω'' : Ω) :
    ((1 - ℛ.op1 a 1) * M) ω ω'' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, P_mul_apply_of_get ℛ hω, sub_self]

private theorem mul_Q_apply_of_get {a : Addr L} {ω' : Ω} {u' : Dat k}
    (hω' : (ℛ.lens a).get ω' = some u') (M : Matrix Ω Ω ℂ) (ω : Ω) :
    (M * (1 - ℛ.op1 a 1)) ω ω' = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_P_apply_of_get ℛ hω', sub_self]

private theorem op1_mul_apply_none {a : Addr L} {ω : Ω} (hω : (ℛ.lens a).get ω = none)
    (A : Matrix (Dat k) (Dat k) ℂ) (M : Matrix Ω Ω ℂ) (ω'' : Ω) :
    (ℛ.op1 a A * M) ω ω'' = 0 :=
  Lens.op_mul_apply_of_get_eq_none hω A M ω''

private theorem mul_op1_apply_none {a : Addr L} {ω' : Ω} (hω' : (ℛ.lens a).get ω' = none)
    (A : Matrix (Dat k) (Dat k) ℂ) (M : Matrix Ω Ω ℂ) (ω : Ω) :
    (M * ℛ.op1 a A) ω ω' = 0 :=
  Lens.mul_op_apply_of_get_eq_none hω' A M ω

private theorem Q_mul_apply_of_get_eq_none {a : Addr L} {ω : Ω}
    (hω : (ℛ.lens a).get ω = none) (M : Matrix Ω Ω ℂ) (ω'' : Ω) :
    ((1 - ℛ.op1 a 1) * M) ω ω'' = M ω ω'' := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, op1_mul_apply_none ℛ hω, sub_zero]

private theorem mul_Q_apply_of_get_eq_none {a : Addr L} {ω' : Ω}
    (hω' : (ℛ.lens a).get ω' = none) (M : Matrix Ω Ω ℂ) (ω : Ω) :
    (M * (1 - ℛ.op1 a 1)) ω ω' = M ω ω' := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_op1_apply_none ℛ hω', sub_zero]

private theorem E_mul_mul_E_apply {a : Addr L} {ω ω' : Ω} {u u' : Dat k}
    (hω : (ℛ.lens a).get ω = some u) (hω' : (ℛ.lens a).get ω' = some u')
    (v w v' w' : Dat k) (X : Matrix Ω Ω ℂ) :
    (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v' w' 1)) ω ω' =
      if u = v ∧ u' = w' then X ((ℛ.lens a).set ω w) ((ℛ.lens a).set ω' v') else 0 := by
  rw [mul_E_apply ℛ hω' v' w' _ ω, E_mul_apply ℛ hω v w X]
  by_cases h1 : u = v
  · by_cases h2 : u' = w'
    · rw [if_pos h2, if_pos h1, if_pos (And.intro h1 h2)]
    · rw [if_neg h2, if_neg (show ¬(u = v ∧ u' = w') from fun h => h2 h.2)]
  · rw [if_neg (show ¬(u = v ∧ u' = w') from fun h => h1 h.1), if_neg h1, ite_self]

/-! ### Private helpers: the averaging sum -/

private theorem S_mul_E (a : Addr L) (X : Matrix Ω Ω ℂ) (p q : Dat k) :
    (∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) *
        ℛ.op1 a (Matrix.single p q 1) =
      ∑ w : Dat k, ℛ.op1 a (Matrix.single p w 1) * X * ℛ.op1 a (Matrix.single w q 1) := by
  rw [Matrix.sum_mul, Finset.sum_eq_single p]
  · rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_assoc, E_mul_E_same]
  · intro v _ hv
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Matrix.mul_assoc, E_mul_E_ne ℛ a hv, Matrix.mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

private theorem E_mul_S (a : Addr L) (X : Matrix Ω Ω ℂ) (p q : Dat k) :
    ℛ.op1 a (Matrix.single p q 1) *
        (∑ v : Dat k, ∑ w : Dat k,
          ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) =
      ∑ w : Dat k, ℛ.op1 a (Matrix.single p w 1) * X * ℛ.op1 a (Matrix.single w q 1) := by
  rw [Matrix.mul_sum, Finset.sum_eq_single q]
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, E_mul_E_same]
  · intro v _ hv
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, E_mul_E_ne ℛ a (Ne.symm hv), Matrix.zero_mul,
      Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-! ### Private helpers: norm estimates via `toEuclideanCLM` -/

section NormHelpers

open scoped Matrix.Norms.L2Operator

private theorem cauchy_schwarz_sum {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := by
  have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i : ι, ∑ j : ι, (f i * g j - f j * g i) ^ 2 =
        2 * ((∑ i, f i ^ 2) * (∑ i, g i ^ 2) - (∑ i, f i * g i) ^ 2) := by
    have hterm : ∀ i j : ι,
        (f i * g j - f j * g i) ^ 2 =
          f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private theorem toEuclideanCLM_conjTranspose (A : Matrix Ω Ω ℂ) :
    Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Aᴴ =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) A) := by
  rw [← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]

private theorem norm_sq_toEuclideanCLM_apply (A : Matrix Ω Ω ℂ) (x : EuclideanSpace ℂ Ω) :
    ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) A x‖ ^ 2 =
      (inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (Aᴴ * A) x)).re := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (𝕜 := ℂ),
    ← toEuclideanCLM_conjTranspose, RCLike.re_to_complex, map_mul]
  rfl

private theorem norm_sq_P_add_Q (a : Addr L) (x : EuclideanSpace ℂ Ω) :
    ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2 +
      ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_toEuclideanCLM_apply, norm_sq_toEuclideanCLM_apply, ℛ.op1_conjTranspose,
    conjTranspose_one, P_mul, Q_conjTranspose, Q_mul_Q, ← Complex.add_re, ← inner_add_right,
    ← ContinuousLinearMap.add_apply, ← map_add, add_sub_cancel, map_one,
    ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

private theorem P_Q_cauchy (a : Addr L) (x y : EuclideanSpace ℂ Ω) :
    ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ +
      ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖ ≤
      ‖x‖ * ‖y‖ := by
  set px := ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖
  set py := ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖
  set qx := ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖
  set qy := ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖
  have hx := norm_sq_P_add_Q ℛ a x
  have hy := norm_sq_P_add_Q ℛ a y
  have hsq : (px * py + qx * qy) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    nlinarith [sq_nonneg (px * qy - qx * py)]
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mp hsq

private theorem sum_norm_sq_E_right (a : Addr L) (x : EuclideanSpace ℂ Ω) :
    ∑ v : Dat k, ∑ w : Dat k,
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single v w 1)) x‖ ^ 2 =
      (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2 := by
  simp only [norm_sq_toEuclideanCLM_apply, E_conjTranspose, E_mul_E_same, ← Complex.re_sum,
    ← inner_sum, ← ContinuousLinearMap.sum_apply, ← map_sum, sum_E_diag, sum_const_dat]
  rw [map_smul, ContinuousLinearMap.smul_apply, inner_smul_right, ℛ.op1_conjTranspose,
    conjTranspose_one, P_mul]
  have h2 : ((2 ^ k : ℂ) * inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x)).re =
      (2 : ℝ) ^ k * (inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x)).re := by
    have hc : (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]
  exact h2

private theorem sum_norm_sq_E_left (a : Addr L) (x : EuclideanSpace ℂ Ω) :
    ∑ v : Dat k, ∑ w : Dat k,
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single w v 1)) x‖ ^ 2 =
      (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2 := by
  rw [Finset.sum_comm]
  exact sum_norm_sq_E_right ℛ a x

private theorem norm_inner_sandwich_le (A X B : Matrix Ω Ω ℂ) (x y : EuclideanSpace ℂ Ω) :
    ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (A * X * B) y)‖ ≤
      ‖X‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Aᴴ x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) B y‖) := by
  have hT : Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (A * X * B) y =
      Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) A
        (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) X
          (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) B y)) := by
    simp only [map_mul, ContinuousLinearMap.mul_apply]
  rw [hT, ← ContinuousLinearMap.adjoint_inner_left, ← toEuclideanCLM_conjTranspose]
  calc ‖inner ℂ (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Aᴴ x)
          (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) X
            (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) B y))‖
      ≤ ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Aᴴ x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) X
            (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) B y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Aᴴ x‖ *
          (‖X‖ * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) B y‖) := by
        gcongr
        exact (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) X).le_opNorm _
    _ = ‖X‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Aᴴ x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) B y‖) := by ring

private theorem norm_le_of_inner_bound {M : Matrix Ω Ω ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : EuclideanSpace ℂ Ω,
      ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) M y)‖ ≤ c * ‖x‖ * ‖y‖) :
    ‖M‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y => ?_
  set x := Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) M y
  have hsq : ‖x‖ ^ 2 ≤ c * ‖x‖ * ‖y‖ := by
    calc ‖x‖ ^ 2 = (inner ℂ x x).re := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
      _ ≤ ‖inner ℂ x x‖ := Complex.re_le_norm _
      _ ≤ c * ‖x‖ * ‖y‖ := h x y
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact mul_nonneg hc (norm_nonneg y)
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hsq' : ‖x‖ * ‖x‖ ≤ (c * ‖y‖) * ‖x‖ := by
      rw [← sq]
      linarith
    exact le_of_mul_le_mul_right hsq' hpos

end NormHelpers

/-! ### Entries -/

/-- Entries of `avAt a X` between two configurations that carry register `a` (values `u`, `u'`):
`[u = u'] n⁻¹ ∑_v X (set ω v) (set ω' v)`. -/
theorem avAt_apply_of_get {a : Addr L} {ω ω' : Ω} {u u' : Dat k}
    (hω : (ℛ.lens a).get ω = some u) (hω' : (ℛ.lens a).get ω' = some u')
    (X : Matrix Ω Ω ℂ) :
    ℛ.avAt a X ω ω' =
      if u = u' then
        (2 ^ k : ℂ)⁻¹ * ∑ v : Dat k, X ((ℛ.lens a).set ω v) ((ℛ.lens a).set ω' v)
      else 0 := by
  rw [avAt_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_Q_apply_of_get ℛ hω',
    add_zero]
  simp only [Matrix.sum_apply, E_mul_mul_E_apply ℛ hω hω']
  by_cases h : u = u'
  · rw [if_pos h, Finset.sum_eq_single u]
    · simp only [h, and_self, if_true]
    · intro v _ hv
      exact Finset.sum_eq_zero fun w _ => if_neg fun hh => hv hh.1.symm
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  · rw [if_neg h]
    have hz : ∑ v : Dat k, ∑ w : Dat k,
        (if u = v ∧ u' = v then X ((ℛ.lens a).set ω w) ((ℛ.lens a).set ω' w) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ =>
        if_neg fun hh => h (hh.1.trans hh.2.symm)
    rw [hz, mul_zero]

/-- Entries of `avAt a X` in a row without register `a`: `X ω ω'` if `ω'` has no register `a`
either, `0` otherwise. -/
theorem avAt_apply_of_get_eq_none_left {a : Addr L} {ω : Ω} (hω : (ℛ.lens a).get ω = none)
    (ω' : Ω) (X : Matrix Ω Ω ℂ) :
    ℛ.avAt a X ω ω' = if (ℛ.lens a).get ω' = none then X ω ω' else 0 := by
  rw [avAt_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : (∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) ω ω' = 0 := by
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by
      rw [Matrix.mul_assoc, op1_mul_apply_none ℛ hω]
  rw [hs, mul_zero, zero_add]
  cases hω' : (ℛ.lens a).get ω' with
  | none =>
    rw [if_pos rfl, mul_Q_apply_of_get_eq_none ℛ hω', Q_mul_apply_of_get_eq_none ℛ hω]
  | some u' =>
    rw [if_neg (by simp), mul_Q_apply_of_get ℛ hω']

/-- Entries of `avAt a X` in a column without register `a`. -/
theorem avAt_apply_of_get_eq_none_right {a : Addr L} {ω' : Ω} (hω' : (ℛ.lens a).get ω' = none)
    (ω : Ω) (X : Matrix Ω Ω ℂ) :
    ℛ.avAt a X ω ω' = if (ℛ.lens a).get ω = none then X ω ω' else 0 := by
  rw [avAt_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : (∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) ω ω' = 0 := by
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ =>
      mul_op1_apply_none ℛ hω' _ _ _
  rw [hs, mul_zero, zero_add, mul_Q_apply_of_get_eq_none ℛ hω']
  cases hω : (ℛ.lens a).get ω with
  | none => rw [if_pos rfl, Q_mul_apply_of_get_eq_none ℛ hω]
  | some u => rw [if_neg (by simp), Q_mul_apply_of_get ℛ hω]

/-- Entries of `ptAt a X` between two configurations that carry register `a` (values `u`, `u'`):
the values of `a` are exchanged, `X (set ω u') (set ω' u)`. -/
theorem ptAt_apply_of_get {a : Addr L} {ω ω' : Ω} {u u' : Dat k}
    (hω : (ℛ.lens a).get ω = some u) (hω' : (ℛ.lens a).get ω' = some u')
    (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a X ω ω' = X ((ℛ.lens a).set ω u') ((ℛ.lens a).set ω' u) := by
  rw [ptAt_apply, Matrix.add_apply, mul_Q_apply_of_get ℛ hω', add_zero]
  simp only [Matrix.sum_apply, E_mul_mul_E_apply ℛ hω hω']
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single u']
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro w _ hw
      rw [if_neg fun h => hw h.2.symm]
    · intro hu'
      exact absurd (Finset.mem_univ u') hu'
  · intro v _ hv
    exact Finset.sum_eq_zero fun w _ => if_neg fun h => hv h.1.symm
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- Entries of `ptAt a X` in a row without register `a`: `X ω ω'` if `ω'` has no register `a`
either, `0` otherwise. -/
theorem ptAt_apply_of_get_eq_none_left {a : Addr L} {ω : Ω} (hω : (ℛ.lens a).get ω = none)
    (ω' : Ω) (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a X ω ω' = if (ℛ.lens a).get ω' = none then X ω ω' else 0 := by
  rw [ptAt_apply, Matrix.add_apply]
  have hs : (∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) ω ω' = 0 := by
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by
      rw [Matrix.mul_assoc, op1_mul_apply_none ℛ hω]
  rw [hs, zero_add]
  cases hω' : (ℛ.lens a).get ω' with
  | none =>
    rw [if_pos rfl, mul_Q_apply_of_get_eq_none ℛ hω', Q_mul_apply_of_get_eq_none ℛ hω]
  | some u' =>
    rw [if_neg (by simp), mul_Q_apply_of_get ℛ hω']

/-- Entries of `ptAt a X` in a column without register `a`. -/
theorem ptAt_apply_of_get_eq_none_right {a : Addr L} {ω' : Ω} (hω' : (ℛ.lens a).get ω' = none)
    (ω : Ω) (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a X ω ω' = if (ℛ.lens a).get ω = none then X ω ω' else 0 := by
  rw [ptAt_apply, Matrix.add_apply]
  have hs : (∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) ω ω' = 0 := by
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ =>
      mul_op1_apply_none ℛ hω' _ _ _
  rw [hs, zero_add, mul_Q_apply_of_get_eq_none ℛ hω']
  cases hω : (ℛ.lens a).get ω with
  | none => rw [if_pos rfl, Q_mul_apply_of_get_eq_none ℛ hω]
  | some u => rw [if_neg (by simp), Q_mul_apply_of_get ℛ hω]

/-! ### The normalized partial trace `avAt` -/

/-- `av_a I = I`. -/
theorem avAt_one (a : Addr L) : ℛ.avAt a 1 = 1 := by
  rw [avAt_apply, Matrix.mul_one, Q_mul_Q]
  simp only [Matrix.mul_one, E_mul_E_same, sum_const_dat, ← Finset.smul_sum, sum_E_diag,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul,
    add_sub_cancel]

/-- `av_a A_a = (Tr A / n) P_a`. -/
theorem avAt_op1 (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.avAt a (ℛ.op1 a A) = (A.trace / 2 ^ k) • ℛ.op1 a 1 := by
  rw [avAt_apply, Q_mul, Matrix.zero_mul, add_zero]
  have hterm : ∀ v w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * ℛ.op1 a A * ℛ.op1 a (Matrix.single w v 1) =
        A w w • ℛ.op1 a (Matrix.single v v 1) := by
    intro v w
    rw [← ℛ.op1_mul, ← ℛ.op1_mul, single_mul_mul_single, one_mul, mul_one, ← ℛ.op1_smul,
      smul_single, smul_eq_mul, mul_one]
  simp only [hterm, ← Finset.sum_smul, ← Finset.smul_sum, sum_E_diag, smul_smul]
  rw [div_eq_inv_mul]
  rfl

/-- An operator commuting with every operator on register `a` factors out on the left. -/
theorem avAt_mul_left {a : Addr L} {M : Matrix Ω Ω ℂ} (hM : ∀ A, Commute M (ℛ.op1 a A))
    (X : Matrix Ω Ω ℂ) : ℛ.avAt a (M * X) = M * ℛ.avAt a X := by
  have hQ : Commute M (1 - ℛ.op1 a 1) := (Commute.one_right M).sub_right (hM 1)
  rw [avAt_apply, avAt_apply, Matrix.mul_add, Matrix.mul_smul, sandwich_mul_left hQ]
  simp only [Matrix.mul_sum, sandwich_mul_left (hM _)]

/-- An operator commuting with every operator on register `a` factors out on the right. -/
theorem avAt_mul_right {a : Addr L} {M : Matrix Ω Ω ℂ} (hM : ∀ A, Commute M (ℛ.op1 a A))
    (X : Matrix Ω Ω ℂ) : ℛ.avAt a (X * M) = ℛ.avAt a X * M := by
  have hQ : Commute M (1 - ℛ.op1 a 1) := (Commute.one_right M).sub_right (hM 1)
  rw [avAt_apply, avAt_apply, Matrix.add_mul, Matrix.smul_mul, sandwich_mul_right hQ]
  simp only [Matrix.sum_mul, sandwich_mul_right (hM _)]

/-- An operator commuting with every operator on register `a` is fixed by `avAt a`. -/
theorem avAt_of_commute {a : Addr L} {M : Matrix Ω Ω ℂ} (hM : ∀ A, Commute M (ℛ.op1 a A)) :
    ℛ.avAt a M = M := by
  conv_lhs => rw [← Matrix.mul_one M]
  rw [ℛ.avAt_mul_left hM, ℛ.avAt_one, Matrix.mul_one]

/-- Cyclicity on register `a`: `av_a (X A_a) = av_a (A_a X)`. -/
theorem avAt_mul_op1_comm (a : Addr L) (X : Matrix Ω Ω ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.avAt a (X * ℛ.op1 a A) = ℛ.avAt a (ℛ.op1 a A * X) := by
  rw [avAt_apply, avAt_apply]
  have hQ1 : (1 - ℛ.op1 a 1) * (X * ℛ.op1 a A) * (1 - ℛ.op1 a 1) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_Q, Matrix.mul_zero, Matrix.mul_zero]
  have hQ2 : (1 - ℛ.op1 a 1) * (ℛ.op1 a A * X) * (1 - ℛ.op1 a 1) = 0 := by
    rw [← Matrix.mul_assoc (1 - ℛ.op1 a 1), Q_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [hQ1, hQ2, add_zero, add_zero]
  refine congrArg ((2 ^ k : ℂ)⁻¹ • ·) ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  calc ∑ w : Dat k, ℛ.op1 a (Matrix.single v w 1) * (X * ℛ.op1 a A) *
            ℛ.op1 a (Matrix.single w v 1)
      = ∑ w : Dat k, ∑ x : Dat k,
          A x w • (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single x v 1)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Matrix.mul_assoc (ℛ.op1 a (Matrix.single v w 1)) X, Matrix.mul_assoc _ (ℛ.op1 a A),
          op1_mul_E, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul]
    _ = ∑ x : Dat k, ∑ w : Dat k,
          A x w • (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single x v 1)) :=
        Finset.sum_comm
    _ = ∑ x : Dat k, ℛ.op1 a (Matrix.single v x 1) * (ℛ.op1 a A * X) *
            ℛ.op1 a (Matrix.single x v 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Matrix.mul_assoc (ℛ.op1 a (Matrix.single v x 1)) (ℛ.op1 a A), E_mul_op1,
          Matrix.sum_mul, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by rw [Matrix.smul_mul, Matrix.smul_mul]

/-- The average over `a` commutes with every operator on `a`. -/
theorem avAt_commute_op1 (a : Addr L) (X : Matrix Ω Ω ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    Commute (ℛ.avAt a X) (ℛ.op1 a A) := by
  have hE : ∀ p q : Dat k, Commute (ℛ.avAt a X) (ℛ.op1 a (Matrix.single p q 1)) := by
    intro p q
    rw [avAt_apply]
    have hS : Commute
        (∑ v : Dat k, ∑ w : Dat k,
          ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1))
        (ℛ.op1 a (Matrix.single p q 1)) :=
      (S_mul_E ℛ a X p q).trans (E_mul_S ℛ a X p q).symm
    have hQ : Commute ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) (ℛ.op1 a (Matrix.single p q 1)) := by
      show ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) * ℛ.op1 a (Matrix.single p q 1) =
        ℛ.op1 a (Matrix.single p q 1) * ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1))
      rw [Matrix.mul_assoc ((1 - ℛ.op1 a 1) * X), Q_mul, Matrix.mul_zero,
        ← Matrix.mul_assoc (ℛ.op1 a (Matrix.single p q 1)),
        ← Matrix.mul_assoc (ℛ.op1 a (Matrix.single p q 1)), mul_Q, Matrix.zero_mul,
        Matrix.zero_mul]
    exact (hS.smul_left _).add_left hQ
  rw [op1_eq_sum ℛ a A]
  exact Commute.sum_right _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
    (hE p q).smul_right _

theorem avAt_conjTranspose (a : Addr L) (X : Matrix Ω Ω ℂ) :
    ℛ.avAt a Xᴴ = (ℛ.avAt a X)ᴴ := by
  rw [avAt_apply, avAt_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hc : star ((2 ^ k : ℂ)⁻¹) = (2 ^ k : ℂ)⁻¹ := by simp
  rw [hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_conjTranspose, Matrix.mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, E_conjTranspose, E_conjTranspose,
    Matrix.mul_assoc]

/-- `avAt a` preserves the trace. -/
theorem trace_avAt (a : Addr L) (X : Matrix Ω Ω ℂ) : (ℛ.avAt a X).trace = X.trace := by
  rw [avAt_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  have hS : (∑ v : Dat k, (∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)).trace) =
      (2 ^ k : ℂ) • (ℛ.op1 a 1 * X).trace := by
    have hinner : ∀ v : Dat k,
        (∑ w : Dat k, ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)).trace =
          (ℛ.op1 a 1 * X).trace := by
      intro v
      rw [Matrix.trace_sum]
      calc ∑ w : Dat k, (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)).trace
          = ∑ w : Dat k, (ℛ.op1 a (Matrix.single w w 1) * X).trace := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, E_mul_E_same]
        _ = (∑ w : Dat k, ℛ.op1 a (Matrix.single w w 1) * X).trace := (Matrix.trace_sum _ _).symm
        _ = (ℛ.op1 a 1 * X).trace := by rw [← Matrix.sum_mul, sum_E_diag]
    simp only [hinner, sum_const_dat]
  have hQ : ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)).trace = ((1 - ℛ.op1 a 1) * X).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Q_mul_Q]
  rw [hS, hQ, smul_smul, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul,
    ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

/-- `avAt a` is positive. -/
theorem avAt_posSemidef (a : Addr L) {X : Matrix Ω Ω ℂ} (hX : X.PosSemidef) :
    (ℛ.avAt a X).PosSemidef := by
  rw [avAt_apply]
  have hsum : (∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun v _ =>
      Matrix.posSemidef_sum Finset.univ fun w _ => ?_
    rw [← E_conjTranspose ℛ a v w]
    exact hX.mul_mul_conjTranspose_same _
  have hQ : ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)).PosSemidef := by
    nth_rw 2 [← Q_conjTranspose ℛ a]
    exact hX.mul_mul_conjTranspose_same _
  have hsmul : ((2 ^ k : ℂ)⁻¹ • ∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)).PosSemidef := by
    have hcoe : (2 ^ k : ℂ)⁻¹ • (∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) =
        (((2 : ℝ) ^ k)⁻¹ : ℝ) • (∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) := by
      ext i j
      simp [Complex.real_smul]
    rw [hcoe]
    exact hsum.smul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹)
  exact hsmul.add hQ

open scoped Matrix.Norms.L2Operator in
/-- `avAt a` is a contraction in operator norm. -/
theorem norm_avAt_le (a : Addr L) (X : Matrix Ω Ω ℂ) : ‖ℛ.avAt a X‖ ≤ ‖X‖ := by
  refine norm_le_of_inner_bound (norm_nonneg X) fun x y => ?_
  rw [avAt_apply, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right]
  have hS : ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
      (∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) y)‖ ≤
      ‖X‖ * ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖) := by
    simp only [map_sum, ContinuousLinearMap.sum_apply, inner_sum]
    have h1 : ‖∑ v : Dat k, ∑ w : Dat k,
        inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
          (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) y)‖ ≤
        ‖X‖ * ∑ p : Dat k × Dat k,
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) y‖ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      simpa only [E_conjTranspose] using
        norm_inner_sandwich_le (ℛ.op1 a (Matrix.single v w 1)) X
          (ℛ.op1 a (Matrix.single w v 1)) x y
    have hcs : ∑ p : Dat k × Dat k,
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) y‖ ≤
        (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ := by
      have hsq := cauchy_schwarz_sum
        (fun p : Dat k × Dat k =>
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖)
        (fun p : Dat k × Dat k =>
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) y‖)
      have hxsq : ∑ p : Dat k × Dat k,
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖ ^ 2 =
          (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2 :=
        (Fintype.sum_prod_type _).trans (sum_norm_sq_E_left ℛ a x)
      have hysq : ∑ p : Dat k × Dat k,
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) y‖ ^ 2 =
          (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ ^ 2 :=
        (Fintype.sum_prod_type _).trans (sum_norm_sq_E_left ℛ a y)
      rw [hxsq, hysq] at hsq
      have hrhs : ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2) *
          ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ ^ 2) =
          ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
            ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖) ^ 2 := by ring
      rw [hrhs] at hsq
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by positivity)).mp hsq
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (norm_nonneg X))
  have hQ : ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
      ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖ ≤
      ‖X‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖) := by
    have hQ0 := norm_inner_sandwich_le (1 - ℛ.op1 a 1) X (1 - ℛ.op1 a 1) x y
    rwa [Q_conjTranspose ℛ a] at hQ0
  have h2 : ‖(2 ^ k : ℂ)⁻¹‖ = ((2 : ℝ) ^ k)⁻¹ := by simp
  have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  calc ‖(2 ^ k : ℂ)⁻¹ * inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
          (∑ v : Dat k, ∑ w : Dat k,
            ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) y) +
          inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
            ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖
      ≤ ‖(2 ^ k : ℂ)⁻¹‖ * ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
          (∑ v : Dat k, ∑ w : Dat k,
            ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1)) y)‖ +
          ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
            ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖ := by
        rw [← norm_mul]
        exact norm_add_le _ _
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * (‖X‖ * ((2 : ℝ) ^ k *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖)) +
          ‖X‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
            ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖) := by
        rw [h2]
        exact add_le_add (mul_le_mul_of_nonneg_left hS (by positivity)) hQ
    _ = ‖X‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ +
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖) := by
        field_simp [h2ne]
    _ ≤ ‖X‖ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (P_Q_cauchy ℛ a x y) (norm_nonneg X)
    _ = ‖X‖ * ‖x‖ * ‖y‖ := by ring

/-! ### The partial transpose `ptAt` -/

/-- `I^{T_a} = I`. -/
theorem ptAt_one (a : Addr L) : ℛ.ptAt a 1 = 1 := by
  rw [ptAt_apply, Matrix.mul_one, Q_mul_Q]
  have hS : ∑ v : Dat k, ∑ w : Dat k,
      ℛ.op1 a (Matrix.single v w 1) * 1 * ℛ.op1 a (Matrix.single v w 1) = ℛ.op1 a 1 := by
    rw [← sum_E_diag ℛ a]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Matrix.mul_one, E_mul_E_same]
    · intro w _ hw
      rw [Matrix.mul_one, E_mul_E_ne ℛ a hw]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  rw [hS, add_sub_cancel]

/-- `(A_a)^{T_a} = (Aᵀ)_a`. -/
theorem ptAt_op1 (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.ptAt a (ℛ.op1 a A) = ℛ.op1 a Aᵀ := by
  rw [ptAt_apply, Q_mul, Matrix.zero_mul, add_zero, op1_eq_sum ℛ a Aᵀ]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← ℛ.op1_mul, ← ℛ.op1_mul, single_mul_mul_single, one_mul, mul_one, Matrix.transpose_apply,
    ← ℛ.op1_smul, smul_single, smul_eq_mul, mul_one]

/-- `(X A_a)^{T_a} = (Aᵀ)_a X^{T_a}`. -/
theorem ptAt_mul_op1 (a : Addr L) (X : Matrix Ω Ω ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    ℛ.ptAt a (X * ℛ.op1 a A) = ℛ.op1 a Aᵀ * ℛ.ptAt a X := by
  rw [ptAt_apply, ptAt_apply, Matrix.mul_add]
  have hQ1 : (1 - ℛ.op1 a 1) * (X * ℛ.op1 a A) * (1 - ℛ.op1 a 1) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_Q, Matrix.mul_zero, Matrix.mul_zero]
  have hQ2 : ℛ.op1 a Aᵀ * ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_Q, Matrix.zero_mul, Matrix.zero_mul]
  rw [hQ1, hQ2, add_zero, add_zero, Matrix.mul_sum]
  calc ∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * (X * ℛ.op1 a A) * ℛ.op1 a (Matrix.single v w 1)
      = ∑ v : Dat k, ∑ w : Dat k, ∑ x : Dat k,
          A x v • (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single x w 1)) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [← Matrix.mul_assoc (ℛ.op1 a (Matrix.single v w 1)) X, Matrix.mul_assoc _ (ℛ.op1 a A),
          op1_mul_E, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul]
    _ = ∑ w : Dat k, ∑ v : Dat k, ∑ x : Dat k,
          A x v • (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single x w 1)) :=
        Finset.sum_comm
    _ = ∑ w : Dat k, ∑ x : Dat k, ∑ v : Dat k,
          A x v • (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single x w 1)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Dat k, ∑ w : Dat k, ∑ v : Dat k,
          A x v • (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single x w 1)) :=
        Finset.sum_comm
    _ = ∑ x : Dat k, ℛ.op1 a Aᵀ * ∑ w : Dat k,
          ℛ.op1 a (Matrix.single x w 1) * X * ℛ.op1 a (Matrix.single x w 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Matrix.mul_assoc (ℛ.op1 a Aᵀ), ← Matrix.mul_assoc (ℛ.op1 a Aᵀ), op1_mul_E,
          Matrix.sum_mul, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by
          rw [Matrix.transpose_apply, Matrix.smul_mul, Matrix.smul_mul]

/-- `(A_a X)^{T_a} = X^{T_a} (Aᵀ)_a`. -/
theorem ptAt_op1_mul (a : Addr L) (A : Matrix (Dat k) (Dat k) ℂ) (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a (ℛ.op1 a A * X) = ℛ.ptAt a X * ℛ.op1 a Aᵀ := by
  rw [ptAt_apply, ptAt_apply, Matrix.add_mul]
  have hQ1 : (1 - ℛ.op1 a 1) * (ℛ.op1 a A * X) * (1 - ℛ.op1 a 1) = 0 := by
    rw [← Matrix.mul_assoc (1 - ℛ.op1 a 1), Q_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hQ2 : (1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1) * ℛ.op1 a Aᵀ = 0 := by
    rw [Matrix.mul_assoc ((1 - ℛ.op1 a 1) * X), Q_mul, Matrix.mul_zero]
  rw [hQ1, hQ2, add_zero, add_zero, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc ∑ w : Dat k, ℛ.op1 a (Matrix.single v w 1) * (ℛ.op1 a A * X) *
            ℛ.op1 a (Matrix.single v w 1)
      = ∑ w : Dat k, ∑ y : Dat k,
          A w y • (ℛ.op1 a (Matrix.single v y 1) * X * ℛ.op1 a (Matrix.single v w 1)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Matrix.mul_assoc (ℛ.op1 a (Matrix.single v w 1)) (ℛ.op1 a A), E_mul_op1,
          Matrix.sum_mul, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by rw [Matrix.smul_mul, Matrix.smul_mul]
    _ = ∑ y : Dat k, ∑ w : Dat k,
          A w y • (ℛ.op1 a (Matrix.single v y 1) * X * ℛ.op1 a (Matrix.single v w 1)) :=
        Finset.sum_comm
    _ = (∑ y : Dat k, ℛ.op1 a (Matrix.single v y 1) * X * ℛ.op1 a (Matrix.single v y 1)) *
          ℛ.op1 a Aᵀ := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_assoc _ (ℛ.op1 a (Matrix.single v y 1)), E_mul_op1, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [Matrix.transpose_apply, Matrix.mul_smul]

/-- An operator commuting with every operator on register `a` factors out on the left. -/
theorem ptAt_mul_left {a : Addr L} {M : Matrix Ω Ω ℂ} (hM : ∀ A, Commute M (ℛ.op1 a A))
    (X : Matrix Ω Ω ℂ) : ℛ.ptAt a (M * X) = M * ℛ.ptAt a X := by
  have hQ : Commute M (1 - ℛ.op1 a 1) := (Commute.one_right M).sub_right (hM 1)
  rw [ptAt_apply, ptAt_apply, Matrix.mul_add, sandwich_mul_left hQ]
  simp only [Matrix.mul_sum, sandwich_mul_left (hM _)]

/-- An operator commuting with every operator on register `a` factors out on the right. -/
theorem ptAt_mul_right {a : Addr L} {M : Matrix Ω Ω ℂ} (hM : ∀ A, Commute M (ℛ.op1 a A))
    (X : Matrix Ω Ω ℂ) : ℛ.ptAt a (X * M) = ℛ.ptAt a X * M := by
  have hQ : Commute M (1 - ℛ.op1 a 1) := (Commute.one_right M).sub_right (hM 1)
  rw [ptAt_apply, ptAt_apply, Matrix.add_mul, sandwich_mul_right hQ]
  simp only [Matrix.sum_mul, sandwich_mul_right (hM _)]

/-- An operator commuting with every operator on register `a` is fixed by `ptAt a`. -/
theorem ptAt_of_commute {a : Addr L} {M : Matrix Ω Ω ℂ} (hM : ∀ A, Commute M (ℛ.op1 a A)) :
    ℛ.ptAt a M = M := by
  conv_lhs => rw [← Matrix.mul_one M]
  rw [ℛ.ptAt_mul_left hM, ℛ.ptAt_one, Matrix.mul_one]

theorem ptAt_conjTranspose (a : Addr L) (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a Xᴴ = (ℛ.ptAt a X)ᴴ := by
  rw [ptAt_apply, ptAt_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_conjTranspose, Matrix.mul_assoc]
  congr 1
  calc ∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * Xᴴ * ℛ.op1 a (Matrix.single v w 1)
      = ∑ w : Dat k, ∑ v : Dat k,
          ℛ.op1 a (Matrix.single v w 1) * Xᴴ * ℛ.op1 a (Matrix.single v w 1) := Finset.sum_comm
    _ = ∑ v : Dat k, (∑ w : Dat k,
          ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1))ᴴ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, E_conjTranspose,
          Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- **The norm cost of a partial transpose** (paper, Appendix C, `app:sequences`):
`‖X^{T_a}‖ ≤ n ‖X‖` with `n = 2 ^ k`. -/
theorem norm_ptAt_le (a : Addr L) (X : Matrix Ω Ω ℂ) : ‖ℛ.ptAt a X‖ ≤ 2 ^ k * ‖X‖ := by
  refine norm_le_of_inner_bound (mul_nonneg (by positivity) (norm_nonneg X)) fun x y => ?_
  rw [ptAt_apply, map_add, ContinuousLinearMap.add_apply, inner_add_right]
  have hS : ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
      (∑ v : Dat k, ∑ w : Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) y)‖ ≤
      ‖X‖ * ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖) := by
    simp only [map_sum, ContinuousLinearMap.sum_apply, inner_sum]
    have h1 : ‖∑ v : Dat k, ∑ w : Dat k,
        inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
          (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) y)‖ ≤
        ‖X‖ * ∑ p : Dat k × Dat k,
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.1 p.2 1)) y‖ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      simpa only [E_conjTranspose] using
        norm_inner_sandwich_le (ℛ.op1 a (Matrix.single v w 1)) X
          (ℛ.op1 a (Matrix.single v w 1)) x y
    have hcs : ∑ p : Dat k × Dat k,
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖ *
        ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.1 p.2 1)) y‖ ≤
        (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ := by
      have hsq := cauchy_schwarz_sum
        (fun p : Dat k × Dat k =>
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖)
        (fun p : Dat k × Dat k =>
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.1 p.2 1)) y‖)
      have hxsq : ∑ p : Dat k × Dat k,
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.2 p.1 1)) x‖ ^ 2 =
          (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2 :=
        (Fintype.sum_prod_type _).trans (sum_norm_sq_E_left ℛ a x)
      have hysq : ∑ p : Dat k × Dat k,
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a (Matrix.single p.1 p.2 1)) y‖ ^ 2 =
          (2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ ^ 2 :=
        (Fintype.sum_prod_type _).trans (sum_norm_sq_E_right ℛ a y)
      rw [hxsq, hysq] at hsq
      have hrhs : ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ ^ 2) *
          ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ ^ 2) =
          ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
            ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖) ^ 2 := by ring
      rw [hrhs] at hsq
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by positivity)).mp hsq
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (norm_nonneg X))
  have hQ : ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
      ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖ ≤
      ‖X‖ * ((2 : ℝ) ^ k *
        (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖)) := by
    have hQ0 : ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
        ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖ ≤
        ‖X‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖) := by
      have h := norm_inner_sandwich_le (1 - ℛ.op1 a 1) X (1 - ℛ.op1 a 1) x y
      rwa [Q_conjTranspose ℛ a] at h
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact hQ0.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h12) (norm_nonneg X))
  calc ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
          (∑ v : Dat k, ∑ w : Dat k,
            ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) y) +
          inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
            ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖
      ≤ ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
          (∑ v : Dat k, ∑ w : Dat k,
            ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) y)‖ +
          ‖inner ℂ x (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
            ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) y)‖ := norm_add_le _ _
    _ ≤ ‖X‖ * ((2 : ℝ) ^ k * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖) +
          ‖X‖ * ((2 : ℝ) ^ k *
            (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
              ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖)) :=
        add_le_add hS hQ
    _ = ((2 : ℝ) ^ k * ‖X‖) * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (ℛ.op1 a 1) y‖ +
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) x‖ *
          ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 - ℛ.op1 a 1) y‖) := by ring
    _ ≤ ((2 : ℝ) ^ k * ‖X‖) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (P_Q_cauchy ℛ a x y) (mul_nonneg (by positivity) (norm_nonneg X))
    _ = 2 ^ k * ‖X‖ * ‖x‖ * ‖y‖ := by ring

end Regs

end

end Indefinite.TC
