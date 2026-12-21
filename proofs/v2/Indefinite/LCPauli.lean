import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import QIT.Util.Matrix

/-!
# `k`-qubit Paulis, the Bell expansion, Pauli twirls and Pauli rotations (`LCPauli`)

Paper: Section 3 (`sec:causal`, eq. `(paulis)`: `Φ_{Fu} - I/N = N⁻¹ ∑_{H ≠ I} H_F H_uᵀ`), used
again in Appendix B (`app:force`: reading off `B_H`, the `J` and `E` expansions) and in
Appendix E (`app:sampling`: Pauli averaging in `eq:maps`, Pauli completeness
`M(g) = (D - av(D) I)/n`).

Plan: Tier C outline 5.2 (row `LCPauli`) and R7 (this module absorbs LApp's [F1],
[F2], `pauli_twirl_ne` and `pauli_expand`); lower-bound outline 2.B C5 (proof route), E5 and
5.2 (`LCPauli`); lower-bound appendix outline [F1], [F2] and 5.1 (`LAppPauli`).

## Conventions

* `n = 2^k` and `N = 4^k = n²`, written `(2 ^ k : ℂ)` and `(4 ^ k : ℂ)`.  Every statement holds
  for all `k`, including `k = 0`.
* `Bits k = Fin k → Fin 2` (an `abbrev`).  It is the data register: reducibly the same type as
  `TC.Dat k` of `TCSectors`, so the statements apply verbatim to matrices on `Dat k`.
  `bitsEquiv k : Bits k ≃ Fin (2 ^ k)` transports to `Fin (2^k)` (e.g. for Haar unitaries on
  `Fin h`).
* `PIdx k = Bits k × Bits k`.  The label `P = (a, z)` names the Hermitian Pauli
  `pauli P = i^{|a ∧ z|} X^a Z^z`, the tensor product over the qubits `q` of the one-qubit Paulis
  `pauli1 (a q) (z q)` (`(0,0) ↦ I`, `(1,0) ↦ X`, `(0,1) ↦ Z`, `(1,1) ↦ Y`).  The label `0` is
  the identity (`pauli_zero`); sums over `H ≠ I` are `∑ P ∈ Finset.univ.erase 0`.
* `bellProj ι` is the Bell projector `Φ = |Φ⟩⟨Φ|` on `ι × ι`, `|Φ⟩ = (card ι)^{-1/2} ∑_i |i i⟩`.
  It is defined here, by its entries, because [F1] needs it.  `LCBell` adds the vector
  `bellVec` and the transfer and expectation identities; it must not redefine `bellProj`.
* `pexp H z = cos z • 1 + (i sin z) • H` is `e^{izH}` for a Hermitian involution `H` (C5 step
  8), written explicitly to avoid `Matrix.exp`.  Derivatives are stated entrywise, so no matrix
  norm instance is needed and the statements do not depend on a norm scope.

## Main statements

* `pauli_apply` : `pauli (a, z) x y = i^{|a∧z|} (-1)^{|z∧y|} [x = y + a]`;
* `pauli_zero`, `pauli_isHermitian`, `pauli_mul_self`, `pauli_mem_unitaryGroup`,
  `pauli_transpose` (`Pᵀ = (-1)^{|a∧z|} P`) and its consequences for `Pᵀ`;
* `pauli_complete` : `∑_P P_{xy} P_{x'y'} = n [x = y'] [y = x']`;
* `trace_pauli_mul` : `Tr (P Q) = n [P = Q]`, and `trace_pauli`;
* `bell_expansion` (claim C5.2), `bell_sub_eq_pauli_sum` ([F1] = claim C5.1 = eq. `(paulis)`)
  and the transposed variants `bell_expansion'`, `bell_sub_eq_pauli_sum'` (claim C5.3);
* `pauli_twirl` ([F2] = claim C5.4), `pauli_twirl_erase`, `pauli_twirl_trace`, `pauli_twirl_ne`,
  and `pauli_twirl_kron`, `pauli_twirl_kron_erase` (the twirl on one tensor factor, [H7](1));
* `pauli_expand`, `pauli_expand_erase` ([H24](6)), `trace_transpose_smul_transpose`;
* `pexp_zero`, `pexp_add`, `pexp_comm`, `star_pexp`, `pexp_unitary`, `continuous_pexp`,
  `hasDerivAt_pexp_apply`, `hasDerivAt_pexp_apply_zero`, `hasDerivAt_mul_pexp_mul_apply`, and
  the bundled unitary `pexpU`.

"Claim C5.i" is item `i` of C5 in lower-bound outline 1.C; "C5 step j" is step `j` of the
proof of C5 in lower-bound outline 2.B.

## Proof route

Everything reduces to one-qubit identities (finite checks over `Fin 2`, e.g. by `fin_cases` and
`simp [pauli1, Fin.sum_univ_two]`) through `Fintype.prod_sum`
(`∏ q, ∑ j, f q j = ∑ x, ∏ q, f q (x q)`):
* a sum over `PIdx k` of a product over the qubits is `∏ q, ∑ a, ∑ z, …`
  (`Fintype.sum_prod_type`, then `Fintype.prod_sum` twice);
* a matrix product or a trace on `Bits k` of two Paulis is `∏ q` of the one-qubit one.

The basic identity is `pauli_complete`; the Bell expansion, the twirls and `pauli_expand` are
entrywise consequences of it (and of `pauli_isHermitian`).  Private helpers go in the namespace
`Indefinite.LC.LCPauliAux`.
-/

open scoped Kronecker
open Matrix

namespace Indefinite.LC
noncomputable section

/-! ### Bit strings and Pauli labels -/

/-- Strings of `k` bits.  As the data register of `n = 2^k` levels this is reducibly the type
`TC.Dat k = Fin k → Fin 2`. -/
abbrev Bits (k : ℕ) := Fin k → Fin 2

theorem card_bits (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by simp

/-- Binary digits: the bit strings of length `k` are the levels `Fin (2^k)`. -/
def bitsEquiv (k : ℕ) : Bits k ≃ Fin (2 ^ k) := finFunctionFinEquiv

/-- Pauli labels `P = (a, z)`, `N = 4^k` of them; `0 = (0, 0)` labels the identity. -/
abbrev PIdx (k : ℕ) := Bits k × Bits k

theorem card_pidx (k : ℕ) : Fintype.card (PIdx k) = 4 ^ k := by
  simp [← mul_pow]

/-- `|a ∧ z|`: the number of positions where both strings are `1`. -/
def wt {k : ℕ} (a z : Bits k) : ℕ :=
  (Finset.univ.filter fun q => a q = 1 ∧ z q = 1).card

/-! ### Paulis -/

/-- The one-qubit Pauli `σ_{a,z} = i^{az} X^a Z^z`, entrywise `i^{az} (-1)^{zy} [x = y + a]`:
`σ_{0,0} = I`, `σ_{1,0} = X`, `σ_{0,1} = Z` and `σ_{1,1} = Y`. -/
def pauli1 (a z : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x y =>
    Complex.I ^ (a.val * z.val) * (-1 : ℂ) ^ (z.val * y.val) * if x = y + a then 1 else 0

/-- The `k`-qubit Pauli `P_{a,z} = ⊗_q σ_{a_q, z_q}` on the data register `Bits k`. -/
def pauli {k : ℕ} (P : PIdx k) : Matrix (Bits k) (Bits k) ℂ :=
  Matrix.of fun x y => ∏ q, pauli1 (P.1 q) (P.2 q) (x q) (y q)

theorem pauli_def {k : ℕ} (P : PIdx k) (x y : Bits k) :
    pauli P x y = ∏ q, pauli1 (P.1 q) (P.2 q) (x q) (y q) :=
  rfl

/-! ### Auxiliary lemmas: one-qubit identities and tensor products of one-qubit matrices -/

namespace LCPauliAux

theorem fin2_val_mul_val (a z : Fin 2) : a.val * z.val = if a = 1 ∧ z = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases z <;> decide

theorem sum_val_mul_val {k : ℕ} (a z : Bits k) : ∑ q, (a q).val * (z q).val = wt a z := by
  rw [wt, Finset.card_filter]
  exact Finset.sum_congr rfl fun q _ => fin2_val_mul_val (a q) (z q)

theorem prod_boole_bits {k : ℕ} (x y : Bits k) :
    ∏ q, (if x q = y q then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  rw [Fintype.prod_boole]
  by_cases h : x = y
  · rw [if_pos h, if_pos fun q => congrFun h q]
  · rw [if_neg h, if_neg fun h' => h (funext h')]

theorem pauli1_zero : pauli1 0 0 = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp +decide [pauli1]

theorem pauli1_mul_self (a z : Fin 2) : pauli1 a z * pauli1 a z = 1 := by
  ext x y
  fin_cases a <;> fin_cases z <;> fin_cases x <;> fin_cases y <;>
    simp +decide [pauli1, Matrix.mul_apply, Complex.I_mul_I]

theorem pauli1_conjTranspose (a z : Fin 2) : (pauli1 a z)ᴴ = pauli1 a z := by
  ext x y
  fin_cases a <;> fin_cases z <;> fin_cases x <;> fin_cases y <;>
    simp +decide [pauli1, Matrix.conjTranspose_apply]

theorem pauli1_transpose (a z : Fin 2) :
    (pauli1 a z)ᵀ = (-1 : ℂ) ^ (a.val * z.val) • pauli1 a z := by
  ext x y
  fin_cases a <;> fin_cases z <;> fin_cases x <;> fin_cases y <;>
    simp +decide [pauli1, Matrix.transpose_apply, Matrix.smul_apply]

theorem trace_pauli1_mul (a z a' z' : Fin 2) :
    (pauli1 a z * pauli1 a' z').trace = if a = a' ∧ z = z' then 2 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases z <;> fin_cases a' <;> fin_cases z' <;>
    simp +decide [pauli1, Complex.I_mul_I, one_add_one_eq_two]

theorem pauli1_complete (x y x' y' : Fin 2) :
    ∑ a : Fin 2, ∑ z : Fin 2, pauli1 a z x y * pauli1 a z x' y' =
      if x = y' ∧ y = x' then 2 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp +decide [pauli1, Fin.sum_univ_two, Complex.I_mul_I, one_add_one_eq_two]

/-- The tensor product `⊗_q A_q` of one-qubit matrices, a matrix on `Bits k`. -/
def tens {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Bits k) (Bits k) ℂ :=
  Matrix.of fun x y => ∏ q, A q (x q) (y q)

theorem tens_apply {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits k) :
    tens A x y = ∏ q, A q (x q) (y q) :=
  rfl

theorem pauli_eq_tens {k : ℕ} (P : PIdx k) :
    pauli P = tens fun q => pauli1 (P.1 q) (P.2 q) :=
  rfl

theorem sum_bits_prod {k : ℕ} (f : Fin k → Fin 2 → ℂ) :
    ∑ x : Bits k, ∏ q, f q (x q) = ∏ q, ∑ j, f q j :=
  (Fintype.prod_sum f).symm

theorem sum_pidx_prod {k : ℕ} (f : Fin k → Fin 2 → Fin 2 → ℂ) :
    ∑ P : PIdx k, ∏ q, f q (P.1 q) (P.2 q) = ∏ q, ∑ i, ∑ j, f q i j := by
  calc ∑ P : PIdx k, ∏ q, f q (P.1 q) (P.2 q)
      = ∑ a : Bits k, ∑ z : Bits k, ∏ q, f q (a q) (z q) :=
        Fintype.sum_prod_type' fun a z : Bits k => ∏ q, f q (a q) (z q)
    _ = ∑ a : Bits k, ∏ q, ∑ j, f q (a q) j :=
        Finset.sum_congr rfl fun a _ => sum_bits_prod fun q j => f q (a q) j
    _ = ∏ q, ∑ i, ∑ j, f q i j := sum_bits_prod fun q i => ∑ j, f q i j

theorem tens_mul {k : ℕ} (A B : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    tens A * tens B = tens fun q => A q * B q := by
  ext x y
  simp only [tens_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact sum_bits_prod fun q j => A q (x q) j * B q j (y q)

theorem trace_tens {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    (tens A).trace = ∏ q, (A q).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tens_apply]
  exact sum_bits_prod fun q j => A q j j

theorem tens_transpose {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    (tens A)ᵀ = tens fun q => (A q)ᵀ := by
  ext x y
  rfl

theorem tens_conjTranspose {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    (tens A)ᴴ = tens fun q => (A q)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tens_apply, star_prod]

theorem tens_one {k : ℕ} : (tens fun _ : Fin k => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens_apply, Matrix.one_apply]
  exact prod_boole_bits x y

theorem tens_smul {k : ℕ} (c : Fin k → ℂ) (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    (tens fun q => c q • A q) = (∏ q, c q) • tens A := by
  ext x y
  simp only [tens_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem pow4_eq (k : ℕ) : (4 : ℂ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]
  norm_num

theorem pow2_ne_zero (k : ℕ) : (2 : ℂ) ^ k ≠ 0 :=
  pow_ne_zero _ two_ne_zero

theorem inv_pow4_mul_pow2 (k : ℕ) : (4 ^ k : ℂ)⁻¹ * 2 ^ k = (2 ^ k)⁻¹ := by
  rw [pow4_eq, mul_inv, mul_assoc, inv_mul_cancel₀ (pow2_ne_zero k), mul_one]

end LCPauliAux

open LCPauliAux

/-- The explicit form of lower-core 2.B C5: `(P_{a,z})_{x,y} = i^{|a∧z|} (-1)^{z·y} [x = y + a]`,
with `(-1)^{z·y} = (-1)^{|z∧y|}`. -/
theorem pauli_apply {k : ℕ} (P : PIdx k) (x y : Bits k) :
    pauli P x y =
      Complex.I ^ wt P.1 P.2 * (-1 : ℂ) ^ wt P.2 y * if x = y + P.1 then 1 else 0 := by
  rw [pauli_def, ← sum_val_mul_val P.1 P.2, ← sum_val_mul_val P.2 y,
    ← prod_boole_bits x (y + P.1), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => rfl

/-- The label `0` is the identity. -/
@[simp]
theorem pauli_zero {k : ℕ} : pauli (0 : PIdx k) = 1 := by
  rw [pauli_eq_tens]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, pauli1_zero, tens_one]

/-- C5 step 1: every Pauli is Hermitian. -/
theorem pauli_isHermitian {k : ℕ} (P : PIdx k) : (pauli P).IsHermitian := by
  show (pauli P)ᴴ = pauli P
  rw [pauli_eq_tens, tens_conjTranspose]
  simp only [pauli1_conjTranspose]

/-- C5 step 2: every Pauli is an involution, `P² = I`. -/
theorem pauli_mul_self {k : ℕ} (P : PIdx k) : pauli P * pauli P = 1 := by
  rw [pauli_eq_tens, tens_mul]
  simp only [pauli1_mul_self, tens_one]

theorem pauli_mem_unitaryGroup {k : ℕ} (P : PIdx k) :
    pauli P ∈ Matrix.unitaryGroup (Bits k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauli_isHermitian P).eq,
    pauli_mul_self]

/-- C5 step 5: `(P_{a,z})ᵀ = (-1)^{|a∧z|} P_{a,z}` (only the `Y` factors change sign). -/
theorem pauli_transpose {k : ℕ} (P : PIdx k) :
    (pauli P)ᵀ = (-1 : ℂ) ^ wt P.1 P.2 • pauli P := by
  rw [pauli_eq_tens, tens_transpose]
  simp only [pauli1_transpose]
  rw [tens_smul (fun q => (-1 : ℂ) ^ ((P.1 q).val * (P.2 q).val))
    (fun q => pauli1 (P.1 q) (P.2 q)), Finset.prod_pow_eq_pow_sum, sum_val_mul_val]

theorem pauli_transpose_isHermitian {k : ℕ} (P : PIdx k) : (pauli P)ᵀ.IsHermitian :=
  (pauli_isHermitian P).transpose

theorem pauli_transpose_mul_self {k : ℕ} (P : PIdx k) : (pauli P)ᵀ * (pauli P)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, pauli_mul_self, Matrix.transpose_one]

/-- The signs cancel in a conjugation: `Pᵀ X Pᵀ = P X P`. -/
theorem pauli_transpose_sandwich {k : ℕ} (P : PIdx k) (X : Matrix (Bits k) (Bits k) ℂ) :
    (pauli P)ᵀ * X * (pauli P)ᵀ = pauli P * X * pauli P := by
  simp only [pauli_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]

/-- Completeness (C5 step 4): `∑_P P_{xy} P_{x'y'} = n [x = y'] [y = x']`. -/
theorem pauli_complete {k : ℕ} (x y x' y' : Bits k) :
    ∑ P : PIdx k, pauli P x y * pauli P x' y' =
      if x = y' ∧ y = x' then (2 ^ k : ℂ) else 0 := by
  have h1 : ∀ P : PIdx k, pauli P x y * pauli P x' y' =
      ∏ q, (pauli1 (P.1 q) (P.2 q) (x q) (y q) * pauli1 (P.1 q) (P.2 q) (x' q) (y' q)) := by
    intro P
    rw [pauli_def, pauli_def, Finset.prod_mul_distrib]
  simp only [h1]
  rw [sum_pidx_prod fun q i j => pauli1 i j (x q) (y q) * pauli1 i j (x' q) (y' q)]
  simp only [pauli1_complete]
  rw [Fintype.prod_ite_zero, Fin.prod_const]
  have hxy : (∀ q, x q = y' q ∧ y q = x' q) ↔ (x = y' ∧ y = x') := by
    simp only [funext_iff, forall_and]
  by_cases h : x = y' ∧ y = x'
  · rw [if_pos (hxy.2 h), if_pos h]
  · rw [if_neg (mt hxy.1 h), if_neg h]

/-- Orthogonality (C5 step 3): `Tr (P Q) = n [P = Q]`. -/
theorem trace_pauli_mul {k : ℕ} (P Q : PIdx k) :
    (pauli P * pauli Q).trace = if P = Q then (2 ^ k : ℂ) else 0 := by
  rw [pauli_eq_tens P, pauli_eq_tens Q, tens_mul, trace_tens]
  simp only [trace_pauli1_mul]
  rw [Fintype.prod_ite_zero, Fin.prod_const]
  have hPQ : (∀ q, P.1 q = Q.1 q ∧ P.2 q = Q.2 q) ↔ P = Q := by
    simp only [Prod.ext_iff, funext_iff, forall_and]
  by_cases h : P = Q
  · rw [if_pos (hPQ.2 h), if_pos h]
  · rw [if_neg (mt hPQ.1 h), if_neg h]

/-- `Tr P = n [P = I]`; every Pauli `H ≠ I` is traceless. -/
theorem trace_pauli {k : ℕ} (P : PIdx k) :
    (pauli P).trace = if P = 0 then (2 ^ k : ℂ) else 0 := by
  have h := trace_pauli_mul P 0
  rwa [pauli_zero, Matrix.mul_one] at h

/-! ### The Bell projector and eq. `(paulis)` -/

/-- The Bell projector `Φ = |Φ⟩⟨Φ|` on `ι × ι`, with `|Φ⟩ = (card ι)^{-1/2} ∑_i |i i⟩`:
`Φ_{(i,i'),(j,j')} = [i = i'] [j = j'] / card ι`. -/
def bellProj (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (Fintype.card ι : ℂ)⁻¹ else 0

theorem bellProj_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (x y : ι × ι) :
    bellProj ι x y = if x.1 = x.2 ∧ y.1 = y.2 then (Fintype.card ι : ℂ)⁻¹ else 0 :=
  rfl

/-- Claim C5.2 (C5 step 6): `Φ = N⁻¹ ∑_P P ⊗ Pᵀ`, the sum over all Paulis (including `I`). -/
theorem bell_expansion (k : ℕ) :
    bellProj (Bits k) = (4 ^ k : ℂ)⁻¹ • ∑ P : PIdx k, pauli P ⊗ₖ (pauli P)ᵀ := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [bellProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.kronecker_apply, Matrix.transpose_apply]
  rw [pauli_complete x y y' x', card_bits, Nat.cast_pow, Nat.cast_ofNat]
  by_cases h : x = x' ∧ y = y'
  · rw [if_pos h, if_pos h, inv_pow4_mul_pow2]
  · rw [if_neg h, if_neg h, mul_zero]

/-- `Pᵀ ⊗ P = P ⊗ Pᵀ` (the two signs of `pauli_transpose` agree). -/
theorem pauli_transpose_kronecker_comm {k : ℕ} (P : PIdx k) :
    (pauli P)ᵀ ⊗ₖ pauli P = pauli P ⊗ₖ (pauli P)ᵀ := by
  rw [pauli_transpose, Matrix.smul_kronecker, Matrix.kronecker_smul]

/-- The transposed form of claim C5.2: `Φ = N⁻¹ ∑_P Pᵀ ⊗ P`. -/
theorem bell_expansion' (k : ℕ) :
    bellProj (Bits k) = (4 ^ k : ℂ)⁻¹ • ∑ P : PIdx k, (pauli P)ᵀ ⊗ₖ pauli P := by
  simp only [pauli_transpose_kronecker_comm, bell_expansion]

/-- [F1] = claim C5.1 = eq. `(paulis)`: `Φ - I/N = N⁻¹ ∑_{H ≠ I} H ⊗ Hᵀ`. -/
theorem bell_sub_eq_pauli_sum (k : ℕ) :
    bellProj (Bits k) - (4 ^ k : ℂ)⁻¹ • 1 =
      (4 ^ k : ℂ)⁻¹ • ∑ P ∈ Finset.univ.erase (0 : PIdx k), pauli P ⊗ₖ (pauli P)ᵀ := by
  rw [bell_expansion, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : PIdx k))]
  simp only [pauli_zero, Matrix.transpose_one, Matrix.one_kronecker_one, smul_add,
    add_sub_cancel_left]

/-- Claim C5.3: `Φ - I/N = N⁻¹ ∑_{H ≠ I} Hᵀ ⊗ H`. -/
theorem bell_sub_eq_pauli_sum' (k : ℕ) :
    bellProj (Bits k) - (4 ^ k : ℂ)⁻¹ • 1 =
      (4 ^ k : ℂ)⁻¹ • ∑ P ∈ Finset.univ.erase (0 : PIdx k), (pauli P)ᵀ ⊗ₖ pauli P := by
  simp only [pauli_transpose_kronecker_comm, bell_sub_eq_pauli_sum]

/-! ### Pauli twirls and the Pauli basis -/

namespace LCPauliAux

/-- The entrywise core of the twirls: `∑_P ∑_{j j'} P_{ij} f_{j j'} P_{j' l} = n [i = l] ∑_j f_{jj}`. -/
theorem pauli_sandwich_sum {k : ℕ} (f : Bits k → Bits k → ℂ) (i l : Bits k) :
    ∑ P : PIdx k, ∑ j', ∑ j, pauli P i j * f j j' * pauli P j' l =
      if i = l then (2 ^ k : ℂ) * ∑ j, f j j else 0 := by
  calc ∑ P : PIdx k, ∑ j', ∑ j, pauli P i j * f j j' * pauli P j' l
      = ∑ P : PIdx k, ∑ j, ∑ j', pauli P i j * f j j' * pauli P j' l :=
        Finset.sum_congr rfl fun P _ => Finset.sum_comm
    _ = ∑ j, ∑ P : PIdx k, ∑ j', pauli P i j * f j j' * pauli P j' l := Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ P : PIdx k, pauli P i j * f j j' * pauli P j' l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ j', f j j' * ∑ P : PIdx k, pauli P i j * pauli P j' l := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ = ∑ j, ∑ j', f j j' * (if i = l ∧ j = j' then (2 ^ k : ℂ) else 0) := by
        simp only [pauli_complete]
    _ = if i = l then (2 ^ k : ℂ) * ∑ j, f j j else 0 := by
        by_cases h : i = l
        · rw [if_pos h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [if_pos ⟨h, rfl⟩, mul_comm]
          · intro j' _ hj'
            rw [if_neg (fun h' => hj' h'.2.symm), mul_zero]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        · rw [if_neg h]
          exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by
            rw [if_neg (fun h' => h h'.1), mul_zero]

theorem twirl_apply {k : ℕ} (X : Matrix (Bits k) (Bits k) ℂ) (i l : Bits k) :
    (∑ P : PIdx k, pauli P * X * pauli P) i l =
      if i = l then (2 ^ k : ℂ) * X.trace else 0 := by
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact pauli_sandwich_sum (fun j j' => X j j') i l

theorem kron_one_mul_apply {β α : Type*} [Fintype β] [Fintype α] [DecidableEq α]
    (A : Matrix β β ℂ) (Y : Matrix (β × α) (β × α) ℂ) (i : β) (a : α) (y : β × α) :
    ((A ⊗ₖ (1 : Matrix α α ℂ)) * Y) (i, a) y = ∑ j, A i j * Y (j, a) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem mul_kron_one_apply {β α : Type*} [Fintype β] [Fintype α] [DecidableEq α]
    (Y : Matrix (β × α) (β × α) ℂ) (A : Matrix β β ℂ) (x : β × α) (l : β) (b : α) :
    (Y * (A ⊗ₖ (1 : Matrix α α ℂ))) x (l, b) = ∑ j, Y x (j, b) * A j l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem twirl_kron_apply {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (Bits k × α) (Bits k × α) ℂ) (i : Bits k) (a : α) (l : Bits k) (b : α) :
    (∑ P : PIdx k, (pauli P ⊗ₖ (1 : Matrix α α ℂ)) * X * (pauli P ⊗ₖ (1 : Matrix α α ℂ)))
        (i, a) (l, b) = if i = l then (2 ^ k : ℂ) * QIT.partialTraceA X a b else 0 := by
  rw [Matrix.sum_apply]
  simp only [mul_kron_one_apply, kron_one_mul_apply, Finset.sum_mul]
  exact pauli_sandwich_sum (fun j j' => X (j, a) (j', b)) i l

theorem sum_sum_ite_and {k : ℕ} (g : Bits k → Bits k → ℂ) (y x : Bits k) :
    ∑ i, ∑ j, (if i = y ∧ j = x then g i j else 0) = g y x := by
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro j _ hj
      rw [if_neg fun h => hj h.2]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => if_neg fun h => hi h.1
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- `∑_P Tr (P D) P = n D`. -/
theorem sum_trace_smul_pauli {k : ℕ} (D : Matrix (Bits k) (Bits k) ℂ) :
    ∑ P : PIdx k, (pauli P * D).trace • pauli P = (2 ^ k : ℂ) • D := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ P : PIdx k, ((pauli P * D).trace • pauli P) x y
      = ∑ P : PIdx k, ∑ i, ∑ j, pauli P i j * D j i * pauli P x y := by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ i, ∑ P : PIdx k, ∑ j, pauli P i j * D j i * pauli P x y := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ P : PIdx k, pauli P i j * D j i * pauli P x y :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, D j i * ∑ P : PIdx k, pauli P i j * pauli P x y := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ = ∑ i, ∑ j, (if i = y ∧ j = x then D j i * 2 ^ k else 0) := by
        simp only [pauli_complete, mul_ite, mul_zero]
    _ = 2 ^ k * D x y := by
        rw [sum_sum_ite_and (fun i j => D j i * 2 ^ k) y x, mul_comm]

end LCPauliAux

/-- [F2] = claim C5.4 (C5 step 7): `N⁻¹ ∑_P P X P = av(X) I`, where `av X = Tr X / n`. -/
theorem pauli_twirl {k : ℕ} (X : Matrix (Bits k) (Bits k) ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ P : PIdx k, pauli P * X * pauli P = (X.trace / 2 ^ k) • 1 := by
  ext i l
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [twirl_apply]
  by_cases h : i = l
  · rw [if_pos h, if_pos h, ← mul_assoc, inv_pow4_mul_pow2, mul_one, div_eq_inv_mul]
  · rw [if_neg h, if_neg h]
    simp only [mul_zero]

/-- The twirl over `H ≠ I`: `N⁻¹ ∑_{H ≠ I} H X H = av(X) I - X / N`. -/
theorem pauli_twirl_erase {k : ℕ} (X : Matrix (Bits k) (Bits k) ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ P ∈ Finset.univ.erase (0 : PIdx k), pauli P * X * pauli P =
      (X.trace / 2 ^ k) • 1 - (4 ^ k : ℂ)⁻¹ • X := by
  have h := pauli_twirl X
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : PIdx k))] at h
  simp only [pauli_zero, Matrix.one_mul, Matrix.mul_one, smul_add] at h
  rw [← h, add_sub_cancel_left]

/-- The scalar form of [F2] over all Paulis: `N⁻¹ ∑_P Tr (Q P Q' P) = Tr Q · Tr Q' / n`
(that is, `N⁻¹ ∑_P av(Q P Q' P) = av Q · av Q'`). -/
theorem pauli_twirl_trace {k : ℕ} (Q Q' : Matrix (Bits k) (Bits k) ℂ) :
    (4 ^ k : ℂ)⁻¹ * ∑ P : PIdx k, (Q * pauli P * Q' * pauli P).trace =
      Q.trace * Q'.trace / 2 ^ k := by
  have h : ∑ P : PIdx k, (Q * pauli P * Q' * pauli P).trace =
      (Q * ∑ P : PIdx k, pauli P * Q' * pauli P).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun P _ => by simp only [Matrix.mul_assoc]
  have h3 : (4 ^ k : ℂ)⁻¹ * (Q * ∑ P : PIdx k, pauli P * Q' * pauli P).trace =
      (Q * ((4 ^ k : ℂ)⁻¹ • ∑ P : PIdx k, pauli P * Q' * pauli P)).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [h, h3, pauli_twirl, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  ring

/-- LApp's `pauli_twirl_ne` (the scalar form of [F2] over `H ≠ I`, with `av = Tr / n` cleared):
`N⁻¹ ∑_{H ≠ I} Tr (Q H Q' H) = Tr Q · Tr Q' / n - Tr (Q Q') / N`, that is,
`N⁻¹ ∑_{H ≠ I} av(Q H Q' H) = av Q · av Q' - av(Q Q') / N`. -/
theorem pauli_twirl_ne {k : ℕ} (Q Q' : Matrix (Bits k) (Bits k) ℂ) :
    (4 ^ k : ℂ)⁻¹ * ∑ P ∈ Finset.univ.erase (0 : PIdx k), (Q * pauli P * Q' * pauli P).trace =
      Q.trace * Q'.trace / 2 ^ k - (Q * Q').trace / 4 ^ k := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), mul_sub, pauli_twirl_trace, pauli_zero,
    Matrix.mul_one, Matrix.mul_one, div_eq_inv_mul ((Q * Q').trace)]

/-- [F2] on the first tensor factor ([H7](1), partial Pauli twirl):
`N⁻¹ ∑_P (P ⊗ 1) X (P ⊗ 1) = 1 ⊗ (Tr₁ X) / n`, where `Tr₁ = QIT.partialTraceA` traces out the
data factor. -/
theorem pauli_twirl_kron {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (Bits k × α) (Bits k × α) ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ P : PIdx k,
        (pauli P ⊗ₖ (1 : Matrix α α ℂ)) * X * (pauli P ⊗ₖ (1 : Matrix α α ℂ)) =
      (1 : Matrix (Bits k) (Bits k) ℂ) ⊗ₖ ((2 ^ k : ℂ)⁻¹ • QIT.partialTraceA X) := by
  ext ⟨i, a⟩ ⟨l, b⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.one_apply]
  rw [twirl_kron_apply]
  by_cases h : i = l
  · rw [if_pos h, if_pos h, one_mul, ← mul_assoc, inv_pow4_mul_pow2]
  · rw [if_neg h, if_neg h]
    simp only [mul_zero, zero_mul]

/-- The partial twirl over `H ≠ I`: `N⁻¹ ∑_{H ≠ I} (H ⊗ 1) X (H ⊗ 1) = 1 ⊗ (Tr₁ X)/n - X/N`. -/
theorem pauli_twirl_kron_erase {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (Bits k × α) (Bits k × α) ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ P ∈ Finset.univ.erase (0 : PIdx k),
        (pauli P ⊗ₖ (1 : Matrix α α ℂ)) * X * (pauli P ⊗ₖ (1 : Matrix α α ℂ)) =
      (1 : Matrix (Bits k) (Bits k) ℂ) ⊗ₖ ((2 ^ k : ℂ)⁻¹ • QIT.partialTraceA X) -
        (4 ^ k : ℂ)⁻¹ • X := by
  have h := pauli_twirl_kron X
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : PIdx k))] at h
  simp only [pauli_zero, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one, smul_add] at h
  rw [← h, add_sub_cancel_left]

/-- The signs cancel in a conjugation on one tensor factor:
`(Pᵀ ⊗ 1) X (Pᵀ ⊗ 1) = (P ⊗ 1) X (P ⊗ 1)`. -/
theorem pauli_transpose_kron_sandwich {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (P : PIdx k)
    (X : Matrix (Bits k × α) (Bits k × α) ℂ) :
    ((pauli P)ᵀ ⊗ₖ (1 : Matrix α α ℂ)) * X * ((pauli P)ᵀ ⊗ₖ (1 : Matrix α α ℂ)) =
      (pauli P ⊗ₖ (1 : Matrix α α ℂ)) * X * (pauli P ⊗ₖ (1 : Matrix α α ℂ)) := by
  rw [pauli_transpose, Matrix.smul_kronecker]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

/-- Pauli basis expansion (LApp `pauli_expand`): `D = n⁻¹ ∑_P Tr (P D) P`. -/
theorem pauli_expand {k : ℕ} (D : Matrix (Bits k) (Bits k) ℂ) :
    D = (2 ^ k : ℂ)⁻¹ • ∑ P : PIdx k, (pauli P * D).trace • pauli P := by
  rw [sum_trace_smul_pauli, smul_smul, inv_mul_cancel₀ (pow2_ne_zero k), one_smul]

/-- [H24](6), Pauli completeness without the identity:
`N⁻¹ ∑_{H ≠ I} Tr (H D) H = (D - av(D) I) / n`. -/
theorem pauli_expand_erase {k : ℕ} (D : Matrix (Bits k) (Bits k) ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ P ∈ Finset.univ.erase (0 : PIdx k), (pauli P * D).trace • pauli P =
      (2 ^ k : ℂ)⁻¹ • (D - (D.trace / 2 ^ k) • 1) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_trace_smul_pauli, pauli_zero,
    Matrix.one_mul]
  have e1 : (4 ^ k : ℂ)⁻¹ * 2 ^ k = (2 ^ k)⁻¹ := inv_pow4_mul_pow2 k
  have e2 : (4 ^ k : ℂ)⁻¹ * D.trace = (2 ^ k)⁻¹ * (D.trace / 2 ^ k) := by
    rw [pow4_eq, mul_inv, div_eq_mul_inv]
    ring
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, e1, e2]

/-- Transposes may be dropped in a Pauli coefficient: `Tr (Pᵀ D) Pᵀ = Tr (P D) P`. -/
theorem trace_transpose_smul_transpose {k : ℕ} (P : PIdx k) (D : Matrix (Bits k) (Bits k) ℂ) :
    ((pauli P)ᵀ * D).trace • (pauli P)ᵀ = (pauli P * D).trace • pauli P := by
  have hs : ((-1 : ℂ) ^ wt P.1 P.2) * (-1 : ℂ) ^ wt P.1 P.2 = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [pauli_transpose, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul,
    mul_comm _ ((pauli P * D).trace), mul_assoc, hs, mul_one]

/-! ### Pauli rotations `e^{izH}` -/

section Rotation

variable {ι : Type*} [DecidableEq ι]

/-- `e^{izH} = cos z · I + i sin z · H` (C5 step 8); it is the exponential when `H` is a
Hermitian involution. -/
def pexp (H : Matrix ι ι ℂ) (z : ℝ) : Matrix ι ι ℂ :=
  (Real.cos z : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * Real.sin z) • H

theorem pexp_def (H : Matrix ι ι ℂ) (z : ℝ) :
    pexp H z = (Real.cos z : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * Real.sin z) • H :=
  rfl

@[simp]
theorem pexp_zero (H : Matrix ι ι ℂ) : pexp H 0 = 1 := by
  simp [pexp]

theorem continuous_pexp (H : Matrix ι ι ℂ) : Continuous (pexp H) := by
  show Continuous fun z : ℝ =>
    (Real.cos z : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * Real.sin z) • H
  fun_prop

/-- For Hermitian `H`, `(e^{izH})† = e^{-izH}`. -/
theorem star_pexp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℝ) :
    star (pexp H z) = pexp H (-z) := by
  have h1 : star (Real.cos z : ℂ) = (Real.cos (-z) : ℂ) := by
    rw [← starRingEnd_apply, Complex.conj_ofReal, Real.cos_neg]
  have h2 : star (Complex.I * (Real.sin z : ℂ)) = Complex.I * (Real.sin (-z) : ℂ) := by
    rw [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [Matrix.star_eq_conjTranspose, pexp, pexp, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq, h1, h2]

/-- The derivative at `z = 0`, entrywise, for any `H`: `d/dz e^{izH} |_{z=0} = i H`. -/
theorem hasDerivAt_pexp_apply_zero (H : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun t : ℝ => pexp H t i j) ((Complex.I • H) i j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin 0 : ℝ) : ℂ) 0 :=
    (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
    (Real.hasDerivAt_sin 0).ofReal_comp
  have hf : (fun t : ℝ => pexp H t i j) = fun t : ℝ =>
      (Real.cos t : ℂ) * (1 : Matrix ι ι ℂ) i j + Complex.I * (Real.sin t : ℂ) * H i j := by
    funext t
    simp only [pexp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : (Complex.I • H) i j = ((-Real.sin 0 : ℝ) : ℂ) * (1 : Matrix ι ι ℂ) i j +
      Complex.I * ((Real.cos 0 : ℝ) : ℂ) * H i j := by
    simp [Matrix.smul_apply]
  rw [hf, hd]
  exact (hc.mul_const _).add ((hs.const_mul Complex.I).mul_const _)

variable [Fintype ι]

theorem pexp_comm (H : Matrix ι ι ℂ) (z : ℝ) : H * pexp H z = pexp H z * H := by
  simp only [pexp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- The group law `e^{i(z+w)H} = e^{izH} e^{iwH}` for an involution `H`. -/
theorem pexp_add {H : Matrix ι ι ℂ} (h2 : H * H = 1) (z w : ℝ) :
    pexp H (z + w) = pexp H z * pexp H w := by
  simp only [pexp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Real.cos_add, Real.sin_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add]
  linear_combination (-((Real.sin z : ℂ) * (Real.sin w : ℂ) * (1 : Matrix ι ι ℂ) i j)) *
    Complex.I_sq

/-- `e^{izH}` is unitary for a Hermitian involution `H`. -/
theorem pexp_unitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h2 : H * H = 1) (z : ℝ) :
    pexp H z ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_pexp hH, ← pexp_add h2, add_neg_cancel, pexp_zero]

/-- The derivative, entrywise: `d/dz e^{izH} = i H e^{izH}` for an involution `H`. -/
theorem hasDerivAt_pexp_apply {H : Matrix ι ι ℂ} (h2 : H * H = 1) (z : ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ => pexp H t i j) ((Complex.I • (H * pexp H z)) i j) z := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin z : ℝ) : ℂ) z :=
    (Real.hasDerivAt_cos z).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) ((Real.cos z : ℝ) : ℂ) z :=
    (Real.hasDerivAt_sin z).ofReal_comp
  have hf : (fun t : ℝ => pexp H t i j) = fun t : ℝ =>
      (Real.cos t : ℂ) * (1 : Matrix ι ι ℂ) i j + Complex.I * (Real.sin t : ℂ) * H i j := by
    funext t
    simp only [pexp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have e : H * pexp H z =
      (Real.cos z : ℂ) • H + (Complex.I * Real.sin z) • (1 : Matrix ι ι ℂ) := by
    simp only [pexp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h2]
  have hd : (Complex.I • (H * pexp H z)) i j =
      ((-Real.sin z : ℝ) : ℂ) * (1 : Matrix ι ι ℂ) i j +
        Complex.I * ((Real.cos z : ℝ) : ℂ) * H i j := by
    rw [e]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_neg]
    linear_combination ((Real.sin z : ℂ) * (1 : Matrix ι ι ℂ) i j) * Complex.I_sq
  rw [hf, hd]
  exact (hc.mul_const _).add ((hs.const_mul Complex.I).mul_const _)

/-- The derivative of a sandwiched rotation, entrywise:
`d/dz (A e^{izH} B) = A (i H e^{izH}) B` (used for the flows `U ↦ U e^{izH}`, `G ↦ e^{izL} G`). -/
theorem hasDerivAt_mul_pexp_mul_apply {κ μ : Type*} {H : Matrix ι ι ℂ} (h2 : H * H = 1)
    (A : Matrix κ ι ℂ) (B : Matrix ι μ ℂ) (z : ℝ) (i : κ) (j : μ) :
    HasDerivAt (fun t : ℝ => (A * pexp H t * B) i j)
      ((A * (Complex.I • (H * pexp H z)) * B) i j) z := by
  simp only [Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro m _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum
  intro l _
  exact (hasDerivAt_pexp_apply h2 z l m).const_mul (A i l)

/-- `e^{izH}` as an element of the unitary group, for a Hermitian involution `H`. -/
def pexpU (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) (z : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨pexp H z, pexp_unitary hH h2 z⟩

@[simp]
theorem coe_pexpU (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) (z : ℝ) :
    (pexpU H hH h2 z : Matrix ι ι ℂ) = pexp H z :=
  rfl

theorem pexpU_zero (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) :
    pexpU H hH h2 0 = 1 :=
  Subtype.ext (pexp_zero H)

theorem pexpU_add (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) (z w : ℝ) :
    pexpU H hH h2 (z + w) = pexpU H hH h2 z * pexpU H hH h2 w :=
  Subtype.ext (pexp_add h2 z w)

end Rotation

end
end Indefinite.LC
