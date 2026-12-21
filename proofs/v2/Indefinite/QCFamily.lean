import Indefinite.Device
import Indefinite.QCRepOp

/-!
# Proposition 8: the channels of the three experiments

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).
All channels have Kraus rank at most two, as in the statement of the proposition.

* `Kb d = (K₀, K₁)` : the channel `D` of eq. (bitflip), `K₀ = |1⟩⟨0|`, `K₁ = |0⟩⟨1| + P`;
* `ovKraus d z = (K₀ + z K₁, √(1 - |z|²) K₁)` for `|z| ≤ 1` : the same Kraus operators with
  environment states of overlap `z` ("give the two environment states overlap `r e^{iφ}`.  This
  preserves isometry since `K₀†K₁ = 0`"), and `ovMix z` the coefficients expressing it in `Kb d`;
* `tiltKraus d z = ((K₀ + z L₀)/√(1+|z|²), K₁)` with `L₀ = |0⟩⟨0|` : "restore orthogonal
  environments and tilt the return on `0` to `(|1⟩ + z|0⟩)/√(1+|z|²)`";
* `liftK M K = (K_j ⊗ 1_M)_j` : the oracle Kraus family of `ICO.AllChannelDilation.oracleChannel`;
* `Lf M d = (L₀ ⊗ 1_M, 0)` : the paper's `L = |0,0⟩⟨0|` (the call returns `L₀` and records bit 0).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

variable {d : ℕ}

/-- The Kraus pair `(K₀, K₁)` of the channel `D` of eq. (bitflip). -/
def Kb (d : ℕ) : Fin 2 → CMatrix (Fin d) := ![K0 d, K1 d]

/-- An oracle Kraus pair on `Fin d` acting as `K_j ⊗ 1_M` (the Kraus family of
`ICO.AllChannelDilation.oracleChannel`). -/
def liftK (M : Type) [Fintype M] [DecidableEq M] (K : Fin 2 → CMatrix (Fin d)) :
    Fin 2 → CMatrix (Fin d × M) :=
  fun j => K j ⊗ₖ (1 : CMatrix M)

/-- `L₀ = |0⟩⟨0|`. -/
def L0 (d : ℕ) : CMatrix (Fin d) :=
  Matrix.of fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

/-- The paper's replacement `L = |0,0⟩⟨0|` on `Fin d × M`: oracle bit `0` with `L₀ ⊗ 1`, nothing
on bit `1`. -/
def Lf (M : Type) [Fintype M] [DecidableEq M] (d : ℕ) : Fin 2 → CMatrix (Fin d × M) :=
  ![L0 d ⊗ₖ (1 : CMatrix M), 0]

/-- Overlap experiment: environment states `|0⟩` and `z|0⟩ + √(1-|z|²)|1⟩`. -/
def ovKraus (d : ℕ) (z : ℂ) : Fin 2 → CMatrix (Fin d) :=
  ![K0 d + z • K1 d, ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) • K1 d]

/-- `ovKraus d z j = ∑_k ovMix z k j • Kb d k`. -/
def ovMix (z : ℂ) : Fin 2 → Fin 2 → ℂ :=
  ![![1, 0], ![z, ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)]]

/-- Tilt experiment: the return on input `0` is `(|1⟩ + z|0⟩)/√(1+|z|²)`. -/
def tiltKraus (d : ℕ) (z : ℂ) : Fin 2 → CMatrix (Fin d) :=
  ![(((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) • (K0 d + z • L0 d), K1 d]

/-- `liftK (Kb d) j + z • Lf j = tiltScale z j • liftK (tiltKraus d z) j`. -/
def tiltScale (z : ℂ) : Fin 2 → ℂ := ![((Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ), 1]

namespace QCFamilyAux

lemma K0_apply (i j : Fin d) :
    K0 d i j = if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0 := rfl

lemma L0_apply (i j : Fin d) :
    L0 d i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := rfl

/-- `K₀† L₀ = |0⟩⟨1|0⟩⟨0| = 0`. -/
lemma K0H_L0 : (K0 d)ᴴ * L0 d = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  simp only [Matrix.conjTranspose_apply, K0_apply, L0_apply]
  split_ifs <;> first | (exfalso; omega) | simp

/-- `L₀† K₀ = |0⟩⟨0|1⟩⟨0| = 0`. -/
lemma L0H_K0 : (L0 d)ᴴ * K0 d = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  simp only [Matrix.conjTranspose_apply, K0_apply, L0_apply]
  split_ifs <;> first | (exfalso; omega) | simp

lemma K0H_K0_apply (hd : 2 ≤ d) (i j : Fin d) :
    ((K0 d)ᴴ * K0 d) i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := by
  have h1 : ((lvl hd 1 : Fin d) : ℕ) = 1 := rfl
  rw [Matrix.mul_apply, Fintype.sum_eq_single (lvl hd 1)]
  · simp only [Matrix.conjTranspose_apply, K0_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro k hk
    have hk' : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (h.trans h1.symm))
    simp only [Matrix.conjTranspose_apply, K0_apply]
    split_ifs <;> first | (exfalso; omega) | simp

lemma L0H_L0_apply (hd : 2 ≤ d) (i j : Fin d) :
    ((L0 d)ᴴ * L0 d) i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := by
  have h0 : ((lvl hd 0 : Fin d) : ℕ) = 0 := rfl
  rw [Matrix.mul_apply, Fintype.sum_eq_single (lvl hd 0)]
  · simp only [Matrix.conjTranspose_apply, L0_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro k hk
    have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (h.trans h0.symm))
    simp only [Matrix.conjTranspose_apply, L0_apply]
    split_ifs <;> first | (exfalso; omega) | simp

/-- `L₀† L₀ = |0⟩⟨0| = K₀† K₀` (this needs the level `1`, i.e. `d ≥ 2`). -/
lemma L0H_L0 (hd : 2 ≤ d) : (L0 d)ᴴ * L0 d = (K0 d)ᴴ * K0 d := by
  ext i j
  rw [L0H_L0_apply hd, K0H_K0_apply hd]

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma star_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    star ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

lemma norm_sq_add_one_sub (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]

end QCFamilyAux

theorem Kb_complete (hd : 2 ≤ d) : ∑ j, (Kb d j)ᴴ * Kb d j = 1 := by
  rw [Fin.sum_univ_two]
  exact K_complete hd

theorem liftK_complete (M : Type) [Fintype M] [DecidableEq M] {K : Fin 2 → CMatrix (Fin d)}
    (hK : ∑ j, (K j)ᴴ * K j = 1) : ∑ j, (liftK M K j)ᴴ * liftK M K j = 1 :=
  ICO.AllChannelDilation.oracle_complete (M := M) K hK

theorem ovKraus_complete (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑ j, (ovKraus d z j)ᴴ * ovKraus d z j = 1 := by
  have hx : (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Fin.sum_univ_two]
  show (K0 d + z • K1 d)ᴴ * (K0 d + z • K1 d) +
      ((((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) • K1 d)ᴴ *
        ((((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) • K1 d) = 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, K0_conjTranspose_mul_K1,
    K1_conjTranspose_mul_K0, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul,
    QCFamilyAux.star_mul_self_eq z, QCFamilyAux.star_sqrt_mul_self hx, add_assoc, ← add_smul,
    QCFamilyAux.norm_sq_add_one_sub z, one_smul, K_complete hd]

theorem tiltKraus_complete (hd : 2 ≤ d) (z : ℂ) :
    ∑ j, (tiltKraus d z j)ᴴ * tiltKraus d z j = 1 := by
  have hx : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hA : (K0 d + z • L0 d)ᴴ * (K0 d + z • L0 d) =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) • ((K0 d)ᴴ * K0 d) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      QCFamilyAux.K0H_L0, QCFamilyAux.L0H_K0, QCFamilyAux.L0H_L0 hd, smul_zero, smul_zero,
      add_zero, zero_add, smul_smul, QCFamilyAux.star_mul_self_eq z, Complex.ofReal_add,
      Complex.ofReal_one, add_smul, one_smul]
  have hc : star ((((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ)) * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h : (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ * (1 + ‖z‖ ^ 2) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast h
  rw [Fin.sum_univ_two]
  show ((((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) • (K0 d + z • L0 d))ᴴ *
      ((((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) • (K0 d + z • L0 d)) + (K1 d)ᴴ * K1 d = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, smul_smul, hc,
    one_smul, K_complete hd]

theorem liftK_ovKraus_eq (M : Type) [Fintype M] [DecidableEq M] (z : ℂ) (j : Fin 2) :
    liftK M (ovKraus d z) j = ∑ k, ovMix z k j • liftK M (Kb d) k := by
  rw [Fin.sum_univ_two]
  fin_cases j
  · show (K0 d + z • K1 d) ⊗ₖ (1 : CMatrix M) =
      (1 : ℂ) • (K0 d ⊗ₖ (1 : CMatrix M)) + z • (K1 d ⊗ₖ (1 : CMatrix M))
    rw [Matrix.add_kronecker, Matrix.smul_kronecker, one_smul]
  · show ((((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) • K1 d) ⊗ₖ (1 : CMatrix M) =
      (0 : ℂ) • (K0 d ⊗ₖ (1 : CMatrix M)) +
        (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) • (K1 d ⊗ₖ (1 : CMatrix M))
    rw [Matrix.smul_kronecker, zero_smul, zero_add]

/-- The Gram matrix of the two environment states is `[[1, z], [z̄, 1]]`. -/
theorem ovMix_gram {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑ j, star (ovMix z 0 j) * ovMix z 0 j = 1) ∧ (∑ j, star (ovMix z 1 j) * ovMix z 1 j = 1) ∧
      (∑ j, star (ovMix z 0 j) * ovMix z 1 j = z) ∧
      (∑ j, star (ovMix z 1 j) * ovMix z 0 j = star z) := by
  have hx : (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  simp only [Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show star (1 : ℂ) * 1 + star (0 : ℂ) * 0 = 1
    simp
  · show star z * z + star (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) *
        (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) = 1
    rw [QCFamilyAux.star_mul_self_eq z, QCFamilyAux.star_sqrt_mul_self hx,
      QCFamilyAux.norm_sq_add_one_sub z]
  · show star (1 : ℂ) * z + star (0 : ℂ) * (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) = z
    simp
  · show star z * 1 + star (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) * 0 = star z
    simp

theorem liftK_tilt_scale (M : Type) [Fintype M] [DecidableEq M] (z : ℂ) (j : Fin 2) :
    liftK M (Kb d) j + z • Lf M d j = tiltScale z j • liftK M (tiltKraus d z) j := by
  have hne : Real.sqrt (1 + ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  fin_cases j
  · show K0 d ⊗ₖ (1 : CMatrix M) + z • (L0 d ⊗ₖ (1 : CMatrix M)) =
      (((Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ)) •
        ((((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) • (K0 d + z • L0 d)) ⊗ₖ (1 : CMatrix M)
    rw [Matrix.smul_kronecker, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hne,
      Complex.ofReal_one, one_smul, Matrix.add_kronecker, Matrix.smul_kronecker]
  · show K1 d ⊗ₖ (1 : CMatrix M) + z • (0 : CMatrix (Fin d × M)) =
      (1 : ℂ) • (K1 d ⊗ₖ (1 : CMatrix M))
    rw [smul_zero, add_zero, one_smul]

theorem tiltScale_norm_sq_le (z : ℂ) (j : Fin 2) : ‖tiltScale z j‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
  fin_cases j
  · show ‖((Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 ≤ 1 + ‖z‖ ^ 2
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sq_sqrt (by positivity)).le
  · show ‖(1 : ℂ)‖ ^ 2 ≤ 1 + ‖z‖ ^ 2
    rw [norm_one, one_pow]
    exact le_add_of_nonneg_right (by positivity)

end
end Indefinite
