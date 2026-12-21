import ICO.AllChannelDilation
import ICO.EmbeddingSwitchChannels

/-!
# The phase-hiding device `D_U` (Section 2 of the paper)

In the standard basis the device has Kraus operators
`K₀ = |1⟩⟨0|` and `K₁ = |0⟩⟨1| + P`, where `P` projects onto the levels `≥ 2`.
Its channel is the uniform mixture of the two unitaries `K₀ ± K₁`.  For a qubit matrix `U`,
`D_U` conjugates both unitaries by `Ũ = U ⊕ 1`.

* `flipKraus d U` : the Kraus family `Ũ K_j Ũ†` (used in the proofs);
* `mixKraus d U` : the Kraus family `(1/√2) Ũ (K₀ ± K₁) Ũ†` (used in the statements:
  `D_U` is literally a uniform mixture of two unitaries, see `mixKraus_mem_unitaryGroup`);
* `oracleKraus d M U` : the oracle Kraus family `Ũ K_j Ũ† ⊗ 1_M` on `Fin d × M`;
* `ZU d U = Ũ Z Ũ†` : the hidden phase flip (`Z` is `diag(1,-1)` on the qubit, zero elsewhere).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

variable {d : ℕ}

/-- Qubit level `a` as a level of `Fin d`. -/
def lvl (hd : 2 ≤ d) (a : Fin 2) : Fin d := Fin.castLE hd a

/-- The qubit embedding as a `d × 2` matrix (columns `|0⟩, |1⟩`). -/
def qubitEmbed (d : ℕ) : Matrix (Fin d) (Fin 2) ℂ :=
  Matrix.of fun i a => if (i : ℕ) = (a : ℕ) then 1 else 0

/-- `U ⊕ 1`: a qubit matrix acting on levels `0, 1` and the identity on the other levels. -/
def liftQubit (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : CMatrix (Fin d) :=
  Matrix.of fun i j =>
    if h : (i : ℕ) < 2 ∧ (j : ℕ) < 2 then U ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

/-- `G ⊕ 0`: a qubit matrix acting on levels `0, 1` and zero on the other levels. -/
def embedQubit (d : ℕ) (G : Matrix (Fin 2) (Fin 2) ℂ) : CMatrix (Fin d) :=
  Matrix.of fun i j => if h : (i : ℕ) < 2 ∧ (j : ℕ) < 2 then G ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- `K₀ = |1⟩⟨0|`. -/
def K0 (d : ℕ) : CMatrix (Fin d) :=
  Matrix.of fun i j => if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0

/-- `K₁ = |0⟩⟨1| + P`, with `P` the projector onto the levels `≥ 2`. -/
def K1 (d : ℕ) : CMatrix (Fin d) :=
  Matrix.of fun i j => if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ (2 ≤ (i : ℕ) ∧ i = j) then 1 else 0

/-- `Z = |0⟩⟨0| - |1⟩⟨1|` on the qubit levels, zero on the other levels. -/
def Zq (d : ℕ) : CMatrix (Fin d) :=
  Matrix.of fun i j =>
    if i = j ∧ (i : ℕ) = 0 then 1 else if i = j ∧ (i : ℕ) = 1 then -1 else 0

/-- Kraus operators `Ũ K_j Ũ†` of the device `D_U`, `Ũ = U ⊕ 1`. -/
def flipKraus (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) : CMatrix (Fin d) :=
  liftQubit d U * ![K0 d, K1 d] j * (liftQubit d U)ᴴ

/-- The same device as a uniform mixture of the two unitaries `Ũ (K₀ ± K₁) Ũ†`: its Kraus
operators are these unitaries scaled by `1/√2`. -/
def mixKraus (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) : CMatrix (Fin d) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (liftQubit d U * ![K0 d + K1 d, K0 d - K1 d] j * (liftQubit d U)ᴴ)

/-- Oracle Kraus operators of `D_U ⊗ id_M`. -/
def oracleKraus (d : ℕ) (M : Type) [Fintype M] [DecidableEq M] (U : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin 2) : CMatrix (Fin d × M) :=
  flipKraus d U j ⊗ₖ (1 : CMatrix M)

/-- The hidden phase flip `Z_U = Ũ Z Ũ†`. -/
def ZU (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : CMatrix (Fin d) :=
  liftQubit d U * Zq d * (liftQubit d U)ᴴ

theorem lvl_val (hd : 2 ≤ d) (a : Fin 2) : ((lvl hd a : Fin d) : ℕ) = (a : ℕ) := rfl

/-- The real amplitude `1/√2` used by `mixKraus` and by `ICO.EmbeddedSwitch.switchKraus`. -/
local notation "c₀" => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private lemma liftQubit_apply_lt {U : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d}
    (hi : (i : ℕ) < 2) (hj : (j : ℕ) < 2) : liftQubit d U i j = U ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [liftQubit, Matrix.of_apply, dif_pos ⟨hi, hj⟩]

private lemma liftQubit_apply_left_ge {U : Matrix (Fin 2) (Fin 2) ℂ} {i : Fin d}
    (hi : 2 ≤ (i : ℕ)) (j : Fin d) : liftQubit d U i j = if i = j then 1 else 0 := by
  rw [liftQubit, Matrix.of_apply,
    dif_neg (show ¬ ((i : ℕ) < 2 ∧ (j : ℕ) < 2) from fun h => absurd h.1 (by omega))]

private lemma liftQubit_apply_right_ge {U : Matrix (Fin 2) (Fin 2) ℂ} {j : Fin d}
    (hj : 2 ≤ (j : ℕ)) (i : Fin d) : liftQubit d U i j = if i = j then 1 else 0 := by
  rw [liftQubit, Matrix.of_apply,
    dif_neg (show ¬ ((i : ℕ) < 2 ∧ (j : ℕ) < 2) from fun h => absurd h.2 (by omega))]

private lemma lvl_lt (hd : 2 ≤ d) (a : Fin 2) : ((lvl hd a : Fin d) : ℕ) < 2 := a.isLt

private lemma liftQubit_apply_lvl_right (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ} {i : Fin d}
    (hi : (i : ℕ) < 2) (a : Fin 2) : liftQubit d U i (lvl hd a) = U ⟨i, hi⟩ a :=
  liftQubit_apply_lt hi (lvl_lt hd a)

private lemma liftQubit_apply_lvl_left (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ} (a : Fin 2)
    {j : Fin d} (hj : (j : ℕ) < 2) : liftQubit d U (lvl hd a) j = U a ⟨j, hj⟩ :=
  liftQubit_apply_lt (lvl_lt hd a) hj

private lemma liftQubit_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftQubit d U)ᴴ = liftQubit d Uᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : (i : ℕ) < 2 ∧ (j : ℕ) < 2
  · rw [liftQubit_apply_lt h.2 h.1, liftQubit_apply_lt h.1 h.2, Matrix.conjTranspose_apply]
  · have h' : ¬ ((j : ℕ) < 2 ∧ (i : ℕ) < 2) := fun h' => h ⟨h'.2, h'.1⟩
    rw [liftQubit, liftQubit, Matrix.of_apply, Matrix.of_apply, dif_neg h, dif_neg h']
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]

private lemma liftQubit_mul (hd : 2 ≤ d) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubit d (U * V) = liftQubit d U * liftQubit d V := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) < 2
  · by_cases hi : (i : ℕ) < 2
    · rw [Fintype.sum_eq_add (lvl hd 0) (lvl hd 1)]
      · rw [liftQubit_apply_lt hi hj, liftQubit_apply_lvl_right hd hi,
          liftQubit_apply_lvl_right hd hi, liftQubit_apply_lvl_left hd _ hj,
          liftQubit_apply_lvl_left hd _ hj, Matrix.mul_apply, Fin.sum_univ_two]
      · intro h
        have h' := congrArg Fin.val h
        rw [lvl_val, lvl_val] at h'
        exact absurd h' (by decide)
      · rintro k ⟨hk0, hk1⟩
        have hk0' : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext (h.trans (lvl_val hd 0).symm))
        have hk1' : (k : ℕ) ≠ 1 := fun h => hk1 (Fin.ext (h.trans (lvl_val hd 1).symm))
        have hk : 2 ≤ (k : ℕ) := by omega
        rw [liftQubit_apply_right_ge hk, if_neg (fun h => by rw [h] at hi; omega), zero_mul]
    · have hi' : 2 ≤ (i : ℕ) := by omega
      simp [liftQubit_apply_left_ge hi', ite_mul]
  · have hj' : 2 ≤ (j : ℕ) := by omega
    simp [liftQubit_apply_right_ge hj', mul_ite]

theorem liftQubit_one : liftQubit d 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases h : (i : ℕ) < 2 ∧ (j : ℕ) < 2
  · rw [liftQubit_apply_lt h.1 h.2, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg]
      intro h'
      exact hij (Fin.ext (Fin.mk.inj_iff.mp h'))
  · rw [liftQubit, Matrix.of_apply, dif_neg h]

private lemma unitary_conjTranspose_mul_self {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Uᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private lemma unitary_mul_conjTranspose_self {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : U * Uᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma liftQubit_conjTranspose_mul_self (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : (liftQubit d U)ᴴ * liftQubit d U = 1 := by
  rw [liftQubit_conjTranspose, ← liftQubit_mul hd, unitary_conjTranspose_mul_self hU]
  exact liftQubit_one

private lemma liftQubit_mul_conjTranspose_self (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : liftQubit d U * (liftQubit d U)ᴴ = 1 := by
  rw [liftQubit_conjTranspose, ← liftQubit_mul hd, unitary_mul_conjTranspose_self hU]
  exact liftQubit_one

/-- `U ⊕ 1` is unitary for every `d ≥ 2`. -/
theorem Device.liftQubit_mem_unitaryGroup_of_two_le (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : liftQubit d U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact liftQubit_conjTranspose_mul_self hd hU

/-- `U ⊕ 1` is unitary (`d ≥ 2`; for `d = 1` the lift keeps only the entry `U 0 0`). -/
theorem liftQubit_mem_unitaryGroup (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : liftQubit d U ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Device.liftQubit_mem_unitaryGroup_of_two_le hd hU

theorem flipKraus_one (j : Fin 2) : flipKraus d 1 j = ![K0 d, K1 d] j := by
  rw [flipKraus, liftQubit_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private lemma K0_apply (i j : Fin d) :
    K0 d i j = if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0 := rfl

private lemma K1_apply (i j : Fin d) :
    K1 d i j =
      if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ (2 ≤ (i : ℕ) ∧ (i : ℕ) = (j : ℕ)) then 1 else 0 := by
  simp only [K1, Matrix.of_apply, Fin.ext_iff]

private lemma K0H_K0_apply (hd : 2 ≤ d) (i j : Fin d) :
    ((K0 d)ᴴ * K0 d) i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := by
  have h1 : ((lvl hd 1 : Fin d) : ℕ) = 1 := rfl
  rw [Matrix.mul_apply, Fintype.sum_eq_single (lvl hd 1)]
  · simp only [Matrix.conjTranspose_apply, K0_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro k hk
    have hk' : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (h.trans h1.symm))
    simp only [Matrix.conjTranspose_apply, K0_apply]
    split_ifs <;> first | (exfalso; omega) | simp

private lemma K1H_K1_apply (hd : 2 ≤ d) (i j : Fin d) :
    ((K1 d)ᴴ * K1 d) i j =
      if ((i : ℕ) = 1 ∧ (j : ℕ) = 1) ∨ (2 ≤ (i : ℕ) ∧ (i : ℕ) = (j : ℕ)) then 1 else 0 := by
  have h0 : ((lvl hd 0 : Fin d) : ℕ) = 0 := rfl
  rw [Matrix.mul_apply]
  rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ 2 ≤ (i : ℕ)) with hi | hi | hi
  · rw [Finset.sum_eq_zero]
    · split_ifs <;> first | (exfalso; omega) | simp
    · intro k _
      simp only [Matrix.conjTranspose_apply, K1_apply]
      split_ifs <;> first | (exfalso; omega) | simp
  · rw [Fintype.sum_eq_single (lvl hd 0)]
    · simp only [Matrix.conjTranspose_apply, K1_apply]
      split_ifs <;> first | (exfalso; omega) | simp
    · intro k hk
      have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (h.trans h0.symm))
      simp only [Matrix.conjTranspose_apply, K1_apply]
      split_ifs <;> first | (exfalso; omega) | simp
  · rw [Fintype.sum_eq_single i]
    · simp only [Matrix.conjTranspose_apply, K1_apply, and_true]
      split_ifs <;> first | (exfalso; omega) | simp
    · intro k hk
      have hk' : (k : ℕ) ≠ (i : ℕ) := fun h => hk (Fin.ext h)
      simp only [Matrix.conjTranspose_apply, K1_apply]
      split_ifs <;> first | (exfalso; omega) | simp

theorem K0_conjTranspose_mul_K1 : (K0 d)ᴴ * K1 d = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  simp only [Matrix.conjTranspose_apply, K0_apply, K1_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem K1_conjTranspose_mul_K0 : (K1 d)ᴴ * K0 d = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  simp only [Matrix.conjTranspose_apply, K0_apply, K1_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem K_complete (hd : 2 ≤ d) : (K0 d)ᴴ * K0 d + (K1 d)ᴴ * K1 d = 1 := by
  ext i j
  rw [Matrix.add_apply, K0H_K0_apply hd, K1H_K1_apply hd, Matrix.one_apply]
  by_cases h : i = j
  · have h' : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    rw [if_pos h]
    split_ifs <;> first | (exfalso; omega) | simp
  · have h' : (i : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    rw [if_neg h]
    split_ifs <;> first | (exfalso; omega) | simp

theorem flipKraus_complete (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∑ j, (flipKraus d U j)ᴴ * flipKraus d U j = 1 := by
  have hLL := liftQubit_conjTranspose_mul_self hd hU
  have hLL' := liftQubit_mul_conjTranspose_self hd hU
  have key : ∀ K : CMatrix (Fin d),
      (liftQubit d U * K * (liftQubit d U)ᴴ)ᴴ * (liftQubit d U * K * (liftQubit d U)ᴴ) =
        liftQubit d U * (Kᴴ * K) * (liftQubit d U)ᴴ := by
    intro K
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftQubit d U)ᴴ (liftQubit d U), hLL, Matrix.one_mul]
  rw [Fin.sum_univ_two]
  simp only [flipKraus, key, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Matrix.add_mul, ← Matrix.mul_add, K_complete hd, Matrix.mul_one, hLL']

private lemma c₀_star : star c₀ = c₀ := Complex.conj_ofReal _

private lemma c₀_mul_star : c₀ * star c₀ = (1 / 2 : ℂ) := by
  rw [c₀_star, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- Invariance of a two-term Kraus sum under the real orthogonal mixing `(1/√2)[[1,1],[1,-1]]`. -/
private lemma mix_pair {m n : Type*} [Fintype n] (P Q R S : Matrix m n ℂ) (X : Matrix n n ℂ)
    (hR : R = c₀ • (P + Q)) (hS : S = c₀ • (P - Q)) :
    R * X * Rᴴ + S * X * Sᴴ = P * X * Pᴴ + Q * X * Qᴴ := by
  have key : ∀ A B : Matrix m n ℂ, (c₀ • A) * X * (c₀ • B)ᴴ = (1 / 2 : ℂ) • (A * X * Bᴴ) := by
    intro A B
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      c₀_mul_star]
  subst hR hS
  rw [key, key]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  module

/-- The adjoint (completeness) version of `mix_pair`. -/
private lemma mix_adj {m n : Type*} [Fintype m] (P Q R S : Matrix m n ℂ)
    (hR : R = c₀ • (P + Q)) (hS : S = c₀ • (P - Q)) :
    Rᴴ * R + Sᴴ * S = Pᴴ * P + Qᴴ * Q := by
  have key : ∀ A B : Matrix m n ℂ, (c₀ • A)ᴴ * (c₀ • B) = (1 / 2 : ℂ) • (Aᴴ * B) := by
    intro A B
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star c₀) c₀, c₀_mul_star]
  subst hR hS
  rw [key, key]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  module

private lemma mixKraus_zero (U : Matrix (Fin 2) (Fin 2) ℂ) :
    mixKraus d U 0 = c₀ • (flipKraus d U 0 + flipKraus d U 1) := by
  simp only [mixKraus, flipKraus, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_add, Matrix.add_mul]

private lemma mixKraus_one (U : Matrix (Fin 2) (Fin 2) ℂ) :
    mixKraus d U 1 = c₀ • (flipKraus d U 0 - flipKraus d U 1) := by
  simp only [mixKraus, flipKraus, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_sub, Matrix.sub_mul]

theorem mixKraus_complete (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∑ j, (mixKraus d U j)ᴴ * mixKraus d U j = 1 := by
  have h := flipKraus_complete hd hU
  rw [Fin.sum_univ_two] at h
  rw [Fin.sum_univ_two, mix_adj _ _ _ _ (mixKraus_zero U) (mixKraus_one U)]
  exact h

/-- `D_U` is a uniform mixture of two unitaries: `√2 · mixKraus d U j` is unitary. -/
theorem mixKraus_mem_unitaryGroup (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 2) :
    (((Real.sqrt 2 : ℝ) : ℂ) • mixKraus d U j) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * c₀ = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
      Complex.ofReal_one]
  rw [mixKraus, smul_smul, hs, one_smul]
  have hL := Device.liftQubit_mem_unitaryGroup_of_two_le hd hU
  have hLs : (liftQubit d U)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hL
  have hW : ![K0 d + K1 d, K0 d - K1 d] j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    fin_cases j
    · show (K0 d + K1 d)ᴴ * (K0 d + K1 d) = 1
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        K0_conjTranspose_mul_K1, K1_conjTranspose_mul_K0, add_zero, zero_add, K_complete hd]
    · show (K0 d - K1 d)ᴴ * (K0 d - K1 d) = 1
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        K0_conjTranspose_mul_K1, K1_conjTranspose_mul_K0, sub_zero, zero_sub, sub_neg_eq_add,
        K_complete hd]
  exact mul_mem (mul_mem hL hW) hLs

private lemma sub_kron {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [sub_mul]

/-- The two Kraus families of `D_U` give the same oracle channel. -/
theorem oracleMap_mix (M : Type) [Fintype M] [DecidableEq M] (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ICO.AllChannelDilation.oracleMap (M := M) (mixKraus d U) =
      MatrixMap.ofKraus (oracleKraus d M U) := by
  apply LinearMap.ext
  intro X
  have h0 : mixKraus d U 0 ⊗ₖ (1 : CMatrix M) =
      c₀ • (flipKraus d U 0 ⊗ₖ (1 : CMatrix M) + flipKraus d U 1 ⊗ₖ (1 : CMatrix M)) := by
    rw [mixKraus_zero, Matrix.smul_kronecker, Matrix.add_kronecker]
  have h1 : mixKraus d U 1 ⊗ₖ (1 : CMatrix M) =
      c₀ • (flipKraus d U 0 ⊗ₖ (1 : CMatrix M) - flipKraus d U 1 ⊗ₖ (1 : CMatrix M)) := by
    rw [mixKraus_one, Matrix.smul_kronecker, sub_kron]
  simp only [ICO.AllChannelDilation.oracleMap, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, Fin.sum_univ_two]
  exact mix_pair _ _ _ _ X h0 h1

private lemma orderedPair_add_left (A A' B : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.orderedPair (A + A') B =
      ICO.EmbeddedSwitch.orderedPair A B + ICO.EmbeddedSwitch.orderedPair A' B := by
  ext ⟨o, i⟩ p
  by_cases h : o = 0 <;> simp [ICO.EmbeddedSwitch.orderedPair, h, Matrix.mul_add, Matrix.add_mul]

private lemma orderedPair_sub_left (A A' B : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.orderedPair (A - A') B =
      ICO.EmbeddedSwitch.orderedPair A B - ICO.EmbeddedSwitch.orderedPair A' B := by
  ext ⟨o, i⟩ p
  by_cases h : o = 0 <;> simp [ICO.EmbeddedSwitch.orderedPair, h, Matrix.mul_sub, Matrix.sub_mul]

private lemma orderedPair_smul_left (c : ℂ) (A B : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.orderedPair (c • A) B = c • ICO.EmbeddedSwitch.orderedPair A B := by
  ext ⟨o, i⟩ p
  by_cases h : o = 0 <;> simp [ICO.EmbeddedSwitch.orderedPair, h]

private lemma orderedPair_add_right (A B B' : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.orderedPair A (B + B') =
      ICO.EmbeddedSwitch.orderedPair A B + ICO.EmbeddedSwitch.orderedPair A B' := by
  ext ⟨o, i⟩ p
  by_cases h : o = 0 <;> simp [ICO.EmbeddedSwitch.orderedPair, h, Matrix.mul_add, Matrix.add_mul]

private lemma orderedPair_sub_right (A B B' : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.orderedPair A (B - B') =
      ICO.EmbeddedSwitch.orderedPair A B - ICO.EmbeddedSwitch.orderedPair A B' := by
  ext ⟨o, i⟩ p
  by_cases h : o = 0 <;> simp [ICO.EmbeddedSwitch.orderedPair, h, Matrix.mul_sub, Matrix.sub_mul]

private lemma orderedPair_smul_right (c : ℂ) (A B : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.orderedPair A (c • B) = c • ICO.EmbeddedSwitch.orderedPair A B := by
  ext ⟨o, i⟩ p
  by_cases h : o = 0 <;> simp [ICO.EmbeddedSwitch.orderedPair, h]

private lemma switchKraus_add_left (A A' B : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.switchKraus (c₀ • (A + A')) B =
      c₀ • (ICO.EmbeddedSwitch.switchKraus A B + ICO.EmbeddedSwitch.switchKraus A' B) := by
  simp only [ICO.EmbeddedSwitch.switchKraus, orderedPair_smul_left, orderedPair_add_left, smul_add]

private lemma switchKraus_sub_left (A A' B : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.switchKraus (c₀ • (A - A')) B =
      c₀ • (ICO.EmbeddedSwitch.switchKraus A B - ICO.EmbeddedSwitch.switchKraus A' B) := by
  simp only [ICO.EmbeddedSwitch.switchKraus, orderedPair_smul_left, orderedPair_sub_left, smul_sub]

private lemma switchKraus_add_right (A B B' : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.switchKraus A (c₀ • (B + B')) =
      c₀ • (ICO.EmbeddedSwitch.switchKraus A B + ICO.EmbeddedSwitch.switchKraus A B') := by
  simp only [ICO.EmbeddedSwitch.switchKraus, orderedPair_smul_right, orderedPair_add_right,
    smul_add]

private lemma switchKraus_sub_right (A B B' : CMatrix (Fin d)) :
    ICO.EmbeddedSwitch.switchKraus A (c₀ • (B - B')) =
      c₀ • (ICO.EmbeddedSwitch.switchKraus A B - ICO.EmbeddedSwitch.switchKraus A B') := by
  simp only [ICO.EmbeddedSwitch.switchKraus, orderedPair_smul_right, orderedPair_sub_right,
    smul_sub]

private lemma switch_sum_left (U : Matrix (Fin 2) (Fin 2) ℂ) (B X : CMatrix (Fin d)) :
    ∑ i : Fin 2, ICO.EmbeddedSwitch.switchKraus (mixKraus d U i) B * X *
        (ICO.EmbeddedSwitch.switchKraus (mixKraus d U i) B)ᴴ =
      ∑ i : Fin 2, ICO.EmbeddedSwitch.switchKraus (flipKraus d U i) B * X *
        (ICO.EmbeddedSwitch.switchKraus (flipKraus d U i) B)ᴴ := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  exact mix_pair _ _ _ _ X (by rw [mixKraus_zero, switchKraus_add_left])
    (by rw [mixKraus_one, switchKraus_sub_left])

private lemma switch_sum_right (U : Matrix (Fin 2) (Fin 2) ℂ) (A X : CMatrix (Fin d)) :
    ∑ j : Fin 2, ICO.EmbeddedSwitch.switchKraus A (mixKraus d U j) * X *
        (ICO.EmbeddedSwitch.switchKraus A (mixKraus d U j))ᴴ =
      ∑ j : Fin 2, ICO.EmbeddedSwitch.switchKraus A (flipKraus d U j) * X *
        (ICO.EmbeddedSwitch.switchKraus A (flipKraus d U j))ᴴ := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  exact mix_pair _ _ _ _ X (by rw [mixKraus_zero, switchKraus_add_right])
    (by rw [mixKraus_one, switchKraus_sub_right])

/-- The two Kraus families of `D_U` give the same switch. -/
theorem switchMap_mix (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U) =
      ICO.EmbeddingSwitchChannels.switchMap (flipKraus d U) (flipKraus d U) := by
  apply LinearMap.ext
  intro X
  simp only [ICO.EmbeddingSwitchChannels.switchMap, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  simp only [switch_sum_left]
  conv_lhs => rw [Finset.sum_comm]
  simp only [switch_sum_right]

theorem oracleKraus_one_h01 (M : Type) [Fintype M] [DecidableEq M] :
    (oracleKraus d M 1 0)ᴴ * oracleKraus d M 1 1 = 0 := by
  rw [oracleKraus, oracleKraus, flipKraus_one, flipKraus_one, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    K0_conjTranspose_mul_K1, Matrix.zero_kronecker]

theorem oracleKraus_one_h10 (M : Type) [Fintype M] [DecidableEq M] :
    (oracleKraus d M 1 1)ᴴ * oracleKraus d M 1 0 = 0 := by
  rw [oracleKraus, oracleKraus, flipKraus_one, flipKraus_one, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    K1_conjTranspose_mul_K0, Matrix.zero_kronecker]

theorem oracleKraus_complete (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∑ j, (oracleKraus d M U j)ᴴ * oracleKraus d M U j = 1 :=
  ICO.AllChannelDilation.oracle_complete (M := M) (flipKraus d U) (flipKraus_complete hd hU)

theorem ZU_one : ZU d 1 = Zq d := by
  rw [ZU, liftQubit_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end
end Indefinite
