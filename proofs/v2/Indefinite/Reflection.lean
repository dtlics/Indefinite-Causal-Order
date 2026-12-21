import Indefinite.Device

/-!
# The hidden phase flip, eq. (reflection)

With `D_U` in both slots and control `|+⟩`, the switch acts on qubit inputs as
`ρ ↦ ½ |+⟩⟨+| ⊗ ρ + ½ |-⟩⟨-| ⊗ Z_U ρ Z_U`.

In Kraus form, restricted to qubit inputs, the four switch Kraus operators span the same map as
the two operators
`reflKrausPlus d = (1/√2)|+⟩ ⊗ E = ½(|0⟩ + |1⟩) ⊗ E`  and
`reflKrausMinus d U = (1/√2)|-⟩ ⊗ Z_U E = ½(|0⟩ - |1⟩) ⊗ Z_U E`,
where `E = qubitEmbed d`; these two are orthonormal for the Hilbert–Schmidt inner product.
The display form is `switch_reflection_apply` (for the Kraus family `flipKraus`) and
`switch_reflection_apply_mix` (for `mixKraus`, the family used in Theorem 1; same channel).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

variable {d : ℕ}

/-- `½ |c⟩ ⊗ E` summed over the control: the "no flip" Kraus operator on qubit inputs. -/
def reflKrausPlus (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2) ℂ :=
  Matrix.of fun ct a => (1 / 2 : ℂ) * qubitEmbed d ct.2 a

/-- `±½ |c⟩ ⊗ Z_U E`: the "flip" Kraus operator on qubit inputs (sign `-` on control `1`). -/
def reflKrausMinus (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin d) (Fin 2) ℂ :=
  Matrix.of fun ct a =>
    (if ct.1 = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (ZU d U * qubitEmbed d) ct.2 a

/-- An operator `T` with qubit restriction in the span of the two reflection Kraus operators. -/
def ReflShape (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (T : Matrix (Fin 2 × Fin d) (Fin d) ℂ) :
    Prop :=
  ∃ α β : ℂ, T * qubitEmbed d = α • reflKrausPlus d + β • reflKrausMinus d U

/-! ### Auxiliary material (private to this module)

Everything is reduced to `2 × 2` matrices through the intertwining relations `M * E = E * P`,
where `E = qubitEmbed d`. -/

/-- `σ₀ = |1⟩⟨0|`. -/
private def reflSg0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `σ₁ = |0⟩⟨1|`. -/
private def reflSg1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `Z = diag(1, -1)`. -/
private def reflZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `τ_j = U σ_j U†`. -/
private def reflTau (U : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  U * ![reflSg0, reflSg1] j * Uᴴ

/-- Stack two `d × 2` blocks along the control qubit. -/
private def reflStk (A B : Matrix (Fin d) (Fin 2) ℂ) : Matrix (Fin 2 × Fin d) (Fin 2) ℂ :=
  Matrix.of fun ct a => if ct.1 = 0 then A ct.2 a else B ct.2 a

private lemma reflOfKraus_apply {a b κ : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype κ] (K : κ → Matrix b a ℂ) (X : Matrix a a ℂ) :
    MatrixMap.ofKraus K X = ∑ k, K k * X * (K k)ᴴ := rfl

/-! #### The embedding `E` -/

private lemma refl_mul_qubitEmbed_apply (hd : 2 ≤ d) {n : Type*} (M : Matrix n (Fin d) ℂ)
    (i : n) (a : Fin 2) : (M * qubitEmbed d) i a = M i (Fin.castLE hd a) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hd a)]
  · simp [qubitEmbed]
  · intro j _ hj
    have hja : (j : ℕ) ≠ (a : ℕ) := fun h => hj (Fin.ext (by simp [h]))
    simp [qubitEmbed, hja]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma refl_qubitEmbed_mul_apply_castLE (hd : 2 ≤ d) {n : Type*}
    (P : Matrix (Fin 2) n ℂ) (b : Fin 2) (c : n) :
    (qubitEmbed d * P) (Fin.castLE hd b) c = P b c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [qubitEmbed]
  · intro j _ hj
    have hbj : (b : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h).symm
    simp [qubitEmbed, hbj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma refl_qubitEmbed_mul_apply_of_ge {n : Type*} (P : Matrix (Fin 2) n ℂ)
    (i : Fin d) (hi : 2 ≤ (i : ℕ)) (c : n) : (qubitEmbed d * P) i c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hij : (i : ℕ) ≠ (j : ℕ) := by have := j.isLt; omega
  simp [qubitEmbed, hij]

/-- Criterion for `M * E = E * P`. -/
private lemma refl_mul_qubitEmbed_eq (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ)
    (h1 : ∀ b a : Fin 2, M (Fin.castLE hd b) (Fin.castLE hd a) = P b a)
    (h2 : ∀ (i : Fin d) (a : Fin 2), 2 ≤ (i : ℕ) → M i (Fin.castLE hd a) = 0) :
    M * qubitEmbed d = qubitEmbed d * P := by
  ext i a
  rw [refl_mul_qubitEmbed_apply hd]
  rcases Nat.lt_or_ge (i : ℕ) 2 with hi | hi
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, Fin.castLE hd b = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
    rw [refl_qubitEmbed_mul_apply_castLE hd, h1]
  · rw [refl_qubitEmbed_mul_apply_of_ge P i hi, h2 i a hi]

private lemma refl_liftQubit_castLE (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) (b a : Fin 2) :
    liftQubit d U (Fin.castLE hd b) (Fin.castLE hd a) = U b a := by
  have h : ((Fin.castLE hd b : Fin d) : ℕ) < 2 ∧ ((Fin.castLE hd a : Fin d) : ℕ) < 2 :=
    ⟨b.isLt, a.isLt⟩
  simp only [liftQubit, Matrix.of_apply, dif_pos h]
  rfl

private lemma refl_liftQubit_of_ge_left (U : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin d)
    (hi : 2 ≤ (i : ℕ)) : liftQubit d U i j = if i = j then 1 else 0 := by
  have h : ¬ ((i : ℕ) < 2 ∧ (j : ℕ) < 2) := fun h => absurd h.1 (by omega)
  simp only [liftQubit, Matrix.of_apply, dif_neg h]

private lemma refl_liftQubit_of_ge_right (U : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin d)
    (hj : 2 ≤ (j : ℕ)) : liftQubit d U i j = if i = j then 1 else 0 := by
  have h : ¬ ((i : ℕ) < 2 ∧ (j : ℕ) < 2) := fun h => absurd h.2 (by omega)
  simp only [liftQubit, Matrix.of_apply, dif_neg h]

private lemma refl_liftQubit_mul_qubitEmbed (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubit d U * qubitEmbed d = qubitEmbed d * U := by
  refine refl_mul_qubitEmbed_eq hd _ _ (fun b a => refl_liftQubit_castLE hd U b a)
    (fun i a hi => ?_)
  have hne : i ≠ Fin.castLE hd a := fun h => by
    have h' := congrArg Fin.val h
    simp only [Fin.val_castLE] at h'
    have := a.isLt
    omega
  rw [refl_liftQubit_of_ge_left U i _ hi, if_neg hne]

private lemma refl_liftQubit_conjTranspose_mul_qubitEmbed (hd : 2 ≤ d)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftQubit d U)ᴴ * qubitEmbed d = qubitEmbed d * Uᴴ := by
  refine refl_mul_qubitEmbed_eq hd _ _ (fun b a => ?_) (fun i a hi => ?_)
  · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, refl_liftQubit_castLE hd U a b]
  · have hne : Fin.castLE hd a ≠ i := fun h => by
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      have := a.isLt
      omega
    rw [Matrix.conjTranspose_apply, refl_liftQubit_of_ge_right U _ i hi, if_neg hne, star_zero]

private lemma refl_K0_mul_qubitEmbed (hd : 2 ≤ d) :
    K0 d * qubitEmbed d = qubitEmbed d * reflSg0 := by
  refine refl_mul_qubitEmbed_eq hd _ _ (fun b a => ?_) (fun i a hi => ?_)
  · fin_cases b <;> fin_cases a <;> simp [K0, reflSg0]
  · have h1 : (i : ℕ) ≠ 1 := by omega
    simp [K0, h1]

private lemma refl_K1_mul_qubitEmbed (hd : 2 ≤ d) :
    K1 d * qubitEmbed d = qubitEmbed d * reflSg1 := by
  refine refl_mul_qubitEmbed_eq hd _ _ (fun b a => ?_) (fun i a hi => ?_)
  · fin_cases b <;> fin_cases a <;> simp [K1, reflSg1]
  · have h0 : (i : ℕ) ≠ 0 := by omega
    have hne : i ≠ Fin.castLE hd a := fun h => by
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      have := a.isLt
      omega
    simp [K1, h0, hne]

private lemma refl_Zq_mul_qubitEmbed (hd : 2 ≤ d) :
    Zq d * qubitEmbed d = qubitEmbed d * reflZ := by
  refine refl_mul_qubitEmbed_eq hd _ _ (fun b a => ?_) (fun i a hi => ?_)
  · fin_cases b <;> fin_cases a <;> simp [Zq, reflZ, Fin.ext_iff]
  · have h0 : (i : ℕ) ≠ 0 := by omega
    have h1 : (i : ℕ) ≠ 1 := by omega
    simp [Zq, h0, h1]

private lemma refl_qubitEmbed_conjTranspose_mul (hd : 2 ≤ d) :
    (qubitEmbed d)ᴴ * qubitEmbed d = 1 := by
  ext a b
  rw [refl_mul_qubitEmbed_apply hd, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp [qubitEmbed]

private lemma refl_Zq_conjTranspose : (Zq d)ᴴ = Zq d := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Zq, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp [Zq, hij, hji]

private lemma refl_ZU_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) : (ZU d U)ᴴ = ZU d U := by
  simp only [ZU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    refl_Zq_conjTranspose, Matrix.mul_assoc]

private lemma refl_Ksel_mul_qubitEmbed (hd : 2 ≤ d) (j : Fin 2) :
    ![K0 d, K1 d] j * qubitEmbed d = qubitEmbed d * ![reflSg0, reflSg1] j := by
  fin_cases j
  · exact refl_K0_mul_qubitEmbed hd
  · exact refl_K1_mul_qubitEmbed hd

private lemma refl_flipKraus_mul_qubitEmbed (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin 2) : flipKraus d U j * qubitEmbed d = qubitEmbed d * reflTau U j := by
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      liftQubit d U * (qubitEmbed d * X) = qubitEmbed d * (U * X) := fun X => by
    rw [← Matrix.mul_assoc, refl_liftQubit_mul_qubitEmbed hd, Matrix.mul_assoc]
  have h2 := refl_liftQubit_conjTranspose_mul_qubitEmbed hd U
  have h3 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ![K0 d, K1 d] j * (qubitEmbed d * X) = qubitEmbed d * (![reflSg0, reflSg1] j * X) :=
    fun X => by rw [← Matrix.mul_assoc, refl_Ksel_mul_qubitEmbed hd, Matrix.mul_assoc]
  simp only [flipKraus, reflTau, Matrix.mul_assoc, h2, h3, h1]

private lemma refl_ZU_mul_qubitEmbed (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ZU d U * qubitEmbed d = qubitEmbed d * (U * reflZ * Uᴴ) := by
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      liftQubit d U * (qubitEmbed d * X) = qubitEmbed d * (U * X) := fun X => by
    rw [← Matrix.mul_assoc, refl_liftQubit_mul_qubitEmbed hd, Matrix.mul_assoc]
  have h2 := refl_liftQubit_conjTranspose_mul_qubitEmbed hd U
  have h3 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      Zq d * (qubitEmbed d * X) = qubitEmbed d * (reflZ * X) := fun X => by
    rw [← Matrix.mul_assoc, refl_Zq_mul_qubitEmbed hd, Matrix.mul_assoc]
  simp only [ZU, Matrix.mul_assoc, h2, h3, h1]

private lemma refl_flip_mul_flip_mul_qubitEmbed (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) : flipKraus d U i * flipKraus d U j * qubitEmbed d =
      qubitEmbed d * (reflTau U i * reflTau U j) := by
  rw [Matrix.mul_assoc, refl_flipKraus_mul_qubitEmbed hd, ← Matrix.mul_assoc,
    refl_flipKraus_mul_qubitEmbed hd, Matrix.mul_assoc]

/-! #### `2 × 2` identities -/

private lemma refl_unitary_left {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Uᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private lemma refl_unitary_right {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : U * Uᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma refl_tau_mul_tau {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    reflTau U i * reflTau U j = U * (![reflSg0, reflSg1] i * ![reflSg0, reflSg1] j) * Uᴴ := by
  simp only [reflTau, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, refl_unitary_left hU, Matrix.one_mul]

private lemma refl_sg00 : reflSg0 * reflSg0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflSg0, Matrix.mul_apply, Fin.sum_univ_two]

private lemma refl_sg11 : reflSg1 * reflSg1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflSg1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma refl_sg10 : reflSg1 * reflSg0 = (1 / 2 : ℂ) • (1 + reflZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflSg0, reflSg1, reflZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma refl_sg01 : reflSg0 * reflSg1 = (1 / 2 : ℂ) • (1 - reflZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflSg0, reflSg1, reflZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma refl_Z_conjTranspose : reflZᴴ = reflZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflZ]

private lemma refl_Z_mul_Z : reflZ * reflZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma refl_tau00 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : reflTau U 0 * reflTau U 0 = 0 := by
  rw [refl_tau_mul_tau hU]
  simp [refl_sg00]

private lemma refl_tau11 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : reflTau U 1 * reflTau U 1 = 0 := by
  rw [refl_tau_mul_tau hU]
  simp [refl_sg11]

private lemma refl_tau10 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    reflTau U 1 * reflTau U 0 = (1 / 2 : ℂ) • (1 + U * reflZ * Uᴴ) := by
  rw [refl_tau_mul_tau hU]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [refl_sg10, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    refl_unitary_right hU]

private lemma refl_tau01 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    reflTau U 0 * reflTau U 1 = (1 / 2 : ℂ) • (1 - U * reflZ * Uᴴ) := by
  rw [refl_tau_mul_tau hU]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [refl_sg01, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    refl_unitary_right hU]

private lemma refl_W_conjTranspose_mul {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (U * reflZ * Uᴴ)ᴴ * (U * reflZ * Uᴴ) = 1 := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, refl_Z_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, refl_unitary_left hU, Matrix.one_mul,
    ← Matrix.mul_assoc reflZ reflZ, refl_Z_mul_Z, Matrix.one_mul, refl_unitary_right hU]

/-! #### Stacking along the control -/

private lemma refl_stk_zero : reflStk (0 : Matrix (Fin d) (Fin 2) ℂ) 0 = 0 := by
  ext ct a
  simp [reflStk]

private lemma refl_stk_conjTranspose_mul (A B A' B' : Matrix (Fin d) (Fin 2) ℂ) :
    (reflStk A B)ᴴ * reflStk A' B' = Aᴴ * A' + Bᴴ * B' := by
  ext a b
  simp [Matrix.mul_apply, reflStk, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma refl_stk_mul_conj_apply (A B A' B' : Matrix (Fin d) (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (c c' : Fin 2) (t t' : Fin d) :
    (reflStk A B * X * (reflStk A' B')ᴴ) (c, t) (c', t') =
      ((if c = 0 then A else B) * X * (if c' = 0 then A' else B')ᴴ) t t' := by
  by_cases hc : c = 0 <;> by_cases hc' : c' = 0 <;>
    simp [Matrix.mul_apply, reflStk, hc, hc']

private lemma refl_switchKraus_mul_qubitEmbed (A B : Matrix (Fin d) (Fin d) ℂ) :
    ICO.EmbeddedSwitch.switchKraus A B * qubitEmbed d =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • reflStk (B * A * qubitEmbed d) (A * B * qubitEmbed d) := by
  ext ⟨c, t⟩ a
  rw [ICO.EmbeddedSwitch.switchKraus, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
    ICO.EmbeddedSwitch.orderedPair_mul]
  rfl

private lemma refl_csmul_conj {m : Type*} [Fintype m] (M : Matrix m (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • M) * X * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • M)ᴴ =
      (1 / 2 : ℂ) • (M * X * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [show star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from
      Complex.conj_ofReal _,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

private lemma refl_plus_eq_stk :
    reflKrausPlus d = reflStk ((1 / 2 : ℂ) • qubitEmbed d) ((1 / 2 : ℂ) • qubitEmbed d) := by
  ext ct a
  simp only [reflKrausPlus, reflStk, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ite_self]

private lemma refl_minus_eq_stk (U : Matrix (Fin 2) (Fin 2) ℂ) :
    reflKrausMinus d U =
      reflStk ((1 / 2 : ℂ) • (ZU d U * qubitEmbed d))
        ((-(1 / 2) : ℂ) • (ZU d U * qubitEmbed d)) := by
  ext ct a
  simp only [reflKrausMinus, reflStk, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

private lemma refl_plus_add_minus (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    reflKrausPlus d + reflKrausMinus d U =
      reflStk (qubitEmbed d * ((1 / 2 : ℂ) • (1 + U * reflZ * Uᴴ)))
        (qubitEmbed d * ((1 / 2 : ℂ) • (1 - U * reflZ * Uᴴ))) := by
  ext ct a
  simp only [reflStk, reflKrausPlus, reflKrausMinus, Matrix.of_apply, Matrix.add_apply,
    refl_ZU_mul_qubitEmbed hd, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma refl_plus_sub_minus (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    reflKrausPlus d - reflKrausMinus d U =
      reflStk (qubitEmbed d * ((1 / 2 : ℂ) • (1 - U * reflZ * Uᴴ)))
        (qubitEmbed d * ((1 / 2 : ℂ) • (1 + U * reflZ * Uᴴ))) := by
  ext ct a
  simp only [reflStk, reflKrausPlus, reflKrausMinus, Matrix.of_apply, Matrix.sub_apply,
    refl_ZU_mul_qubitEmbed hd, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Eq. (reflection), Kraus form.** -/
theorem switch_reflection (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    MatrixMap.ofKraus (fun ij : Fin 2 × Fin 2 =>
        ICO.EmbeddedSwitch.switchKraus (flipKraus d U ij.1) (flipKraus d U ij.2) * qubitEmbed d) =
      MatrixMap.ofKraus ![reflKrausPlus d, reflKrausMinus d U] := by
  apply LinearMap.ext
  intro X
  rw [reflOfKraus_apply, reflOfKraus_apply]
  simp only [refl_switchKraus_mul_qubitEmbed, refl_flip_mul_flip_mul_qubitEmbed hd,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    refl_csmul_conj]
  rw [refl_tau00 hU, refl_tau11 hU, refl_tau10 hU, refl_tau01 hU, ← refl_plus_add_minus hd,
    ← refl_plus_sub_minus hd]
  simp only [Matrix.mul_zero, refl_stk_zero, Matrix.zero_mul, smul_zero, zero_add, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  module

theorem reflKrausPlus_trace (hd : 2 ≤ d) :
    ((reflKrausPlus d)ᴴ * reflKrausPlus d).trace = 1 := by
  rw [refl_plus_eq_stk, refl_stk_conjTranspose_mul]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    refl_qubitEmbed_conjTranspose_mul hd, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  norm_num

theorem reflKrausMinus_trace (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ((reflKrausMinus d U)ᴴ * reflKrausMinus d U).trace = 1 := by
  rw [refl_minus_eq_stk, refl_stk_conjTranspose_mul, refl_ZU_mul_qubitEmbed hd]
  have hW : (qubitEmbed d * (U * reflZ * Uᴴ))ᴴ * (qubitEmbed d * (U * reflZ * Uᴴ)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (qubitEmbed d)ᴴ,
      refl_qubitEmbed_conjTranspose_mul hd, Matrix.one_mul]
    exact refl_W_conjTranspose_mul hU
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  norm_num

theorem reflKraus_orth (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ((reflKrausPlus d)ᴴ * reflKrausMinus d U).trace = 0 := by
  rw [refl_plus_eq_stk, refl_minus_eq_stk, refl_stk_conjTranspose_mul]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- `|+⟩⟨+|` on the control qubit. -/
def plusProj : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- `|-⟩⟨-|` on the control qubit. -/
def minusProj : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2]

private lemma refl_plus_conj (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    reflKrausPlus d * ρ * (reflKrausPlus d)ᴴ =
      (1 / 2 : ℂ) • (plusProj ⊗ₖ (qubitEmbed d * ρ * (qubitEmbed d)ᴴ)) := by
  ext ⟨c, t⟩ ⟨c', t'⟩
  rw [refl_plus_eq_stk, refl_stk_mul_conj_apply, Matrix.smul_apply, Matrix.kronecker_apply]
  simp only [ite_self, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]
  have hp : plusProj c c' = 1 / 2 := by
    fin_cases c <;> fin_cases c' <;> simp [plusProj]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hp, hs]

private lemma refl_minus_conj (U : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    reflKrausMinus d U * ρ * (reflKrausMinus d U)ᴴ =
      (1 / 2 : ℂ) • (minusProj ⊗ₖ (ZU d U * (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) * ZU d U)) := by
  have hF : ZU d U * qubitEmbed d * ρ * (ZU d U * qubitEmbed d)ᴴ =
      ZU d U * (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) * ZU d U := by
    rw [Matrix.conjTranspose_mul, refl_ZU_conjTranspose]
    simp only [Matrix.mul_assoc]
  ext ⟨c, t⟩ ⟨c', t'⟩
  rw [refl_minus_eq_stk, refl_stk_mul_conj_apply, Matrix.smul_apply, Matrix.kronecker_apply, ← hF]
  fin_cases c <;> fin_cases c' <;>
    simp [minusProj, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] <;>
    ring

/-- **Eq. (reflection)**, as displayed in the paper: on a qubit input `ρ` (embedded in levels
`0, 1`), the switch of `D_U` with itself, control `|+⟩`, outputs
`½ |+⟩⟨+| ⊗ ρ + ½ |-⟩⟨-| ⊗ Z_U ρ Z_U`. -/
theorem switch_reflection_apply (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ICO.EmbeddingSwitchChannels.switchMap (flipKraus d U) (flipKraus d U)
        (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) =
      (1 / 2 : ℂ) • (plusProj ⊗ₖ (qubitEmbed d * ρ * (qubitEmbed d)ᴴ)) +
        (1 / 2 : ℂ) • (minusProj ⊗ₖ (ZU d U * (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) * ZU d U)) := by
  have h1 : ICO.EmbeddingSwitchChannels.switchMap (flipKraus d U) (flipKraus d U)
        (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) =
      MatrixMap.ofKraus (fun ij : Fin 2 × Fin 2 =>
        ICO.EmbeddedSwitch.switchKraus (flipKraus d U ij.1) (flipKraus d U ij.2) *
          qubitEmbed d) ρ := by
    rw [ICO.EmbeddingSwitchChannels.switchMap, reflOfKraus_apply, reflOfKraus_apply]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, switch_reflection hd hU, reflOfKraus_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [refl_plus_conj ρ, refl_minus_conj U ρ]

/-- **Eq. (reflection)** for the Kraus family `mixKraus d U` of Theorem 1 (the same device
`D_U`, written as a uniform mixture of two unitaries). -/
theorem switch_reflection_apply_mix (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U)
        (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) =
      (1 / 2 : ℂ) • (plusProj ⊗ₖ (qubitEmbed d * ρ * (qubitEmbed d)ᴴ)) +
        (1 / 2 : ℂ) • (minusProj ⊗ₖ (ZU d U * (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) * ZU d U)) := by
  rw [switchMap_mix]
  exact switch_reflection_apply hd hU ρ

end
end Indefinite
