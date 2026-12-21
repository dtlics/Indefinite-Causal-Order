import Indefinite.Device
import Indefinite.Calculus

/-!
# Two one-parameter families of bases

The paper rotates the basis by `U = (I + z|0⟩⟨1| - z̄|1⟩⟨0|)/√(1+|z|²)`, `z = x + iy`.
Along the real and the imaginary direction this is (after reparametrising `z = tan t`, resp.
`z = i tan t`) the curve `t ↦ cos t · 1 + sin t · G` with

* `Gx = |0⟩⟨1| - |1⟩⟨0|`  (the `x` direction),
* `Gy = i|0⟩⟨1| + i|1⟩⟨0|` (the `y` direction).

Both curves are unitary, start at `1`, and give
`⟨0|Z_U|1⟩ = -sin 2t`, resp. `-i sin 2t`, and `⟨1|Z_U|1⟩ = -cos 2t`.
Differentiating the oracle Kraus operators at `t = 0` replaces `K_j ⊗ 1` by
`[G̃, K_j] ⊗ 1`, which is `Z ⊗ 1` for both `j` in the `x` direction and `±i Z ⊗ 1` in the
`y` direction.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

/-- The curve `t ↦ cos t · 1 + sin t · G`. -/
def qubitCurve (G : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • G

/-- Generator of the real direction: `|0⟩⟨1| - |1⟩⟨0|`. -/
def Gx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Generator of the imaginary direction: `i|0⟩⟨1| + i|1⟩⟨0|`. -/
def Gy : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

theorem qubitCurve_zero (G : Matrix (Fin 2) (Fin 2) ℂ) : qubitCurve G 0 = 1 := by
  simp only [qubitCurve, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_smul, zero_smul, add_zero]

theorem qubitCurve_Gx_mem_unitaryGroup (t : ℝ) :
    qubitCurve Gx t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h : ((Real.cos t : ℝ) : ℂ) ^ 2 + ((Real.sin t : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hc : (starRingEnd ℂ) ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold qubitCurve
  generalize ((Real.cos t : ℝ) : ℂ) = c at h hc hs ⊢
  generalize ((Real.sin t : ℝ) : ℂ) = s at h hc hs ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Gx, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
      Matrix.smul_empty, mul_neg, star_add, star_smul, RCLike.star_def, hc, hs, star_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Matrix.one_apply_ne, add_zero, zero_add, map_zero, map_neg, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, neg_mul, neg_neg] <;>
    first | ring1 | linear_combination h

theorem qubitCurve_Gy_mem_unitaryGroup (t : ℝ) :
    qubitCurve Gy t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h : ((Real.cos t : ℝ) : ℂ) ^ 2 + ((Real.sin t : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hc : (starRingEnd ℂ) ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold qubitCurve
  generalize ((Real.cos t : ℝ) : ℂ) = c at h hc hs ⊢
  generalize ((Real.sin t : ℝ) : ℂ) = s at h hc hs ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Gy, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
      Matrix.smul_empty, mul_neg, star_add, star_smul, RCLike.star_def, hc, hs, star_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Matrix.one_apply_ne, add_zero, zero_add, map_zero, map_mul, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Complex.conj_I] <;>
    first
      | ring1
      | linear_combination h
      | linear_combination h - s ^ 2 * Complex.I_sq

variable {d : ℕ}

/-! ### Helper lemmas (private to this module) -/

private lemma curves_hasMatDerivAt_congr {m n : Type*} {A B : ℝ → Matrix m n ℂ}
    {D D' : Matrix m n ℂ} {t : ℝ} (h : HasMatDerivAt A D t) (hAB : ∀ s, A s = B s)
    (hD : D = D') : HasMatDerivAt B D' t := by
  have hAB' : A = B := funext hAB
  subst hAB' hD
  exact h

private lemma curves_lvl_ne (hd : 2 ≤ d) : lvl hd 0 ≠ lvl hd 1 := by
  intro h
  have h' := congrArg Fin.val h
  rw [lvl_val, lvl_val] at h'
  exact absurd h' (by decide)

private lemma curves_lvl_cases (hd : 2 ≤ d) (i : Fin d) :
    i = lvl hd 0 ∨ i = lvl hd 1 ∨ 2 ≤ (i : ℕ) := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact Or.inl (Fin.ext (by
      simp only [Fin.isValue, lvl_val, Fin.coe_ofNat_eq_mod, Nat.zero_mod]))
  · exact Or.inr (Or.inl (Fin.ext (by
      simp only [zero_add, Fin.isValue, lvl_val, Fin.coe_ofNat_eq_mod, Nat.mod_succ])))
  · exact Or.inr (Or.inr (show 2 ≤ i + 1 + 1 by omega))

private lemma curves_sum (hd : 2 ≤ d) (f : Fin d → ℂ)
    (hf : ∀ j : Fin d, 2 ≤ (j : ℕ) → f j = 0) :
    ∑ j, f j = f (lvl hd 0) + f (lvl hd 1) := by
  rw [← Finset.sum_pair (curves_lvl_ne hd)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨h0, h1⟩ := hj
  have h0' : (j : ℕ) ≠ 0 := fun h => h0 (Fin.ext (by
    simp only [h, Fin.isValue, lvl_val, Fin.coe_ofNat_eq_mod, Nat.zero_mod]))
  have h1' : (j : ℕ) ≠ 1 := fun h => h1 (Fin.ext (by
    simp only [h, Fin.isValue, lvl_val, Fin.coe_ofNat_eq_mod, Nat.mod_succ]))
  omega

private lemma curves_mul_apply_left (hd : 2 ≤ d) {m n : Type*} {A : Matrix m (Fin d) ℂ}
    {B : Matrix (Fin d) n ℂ} (hA : ∀ i (j : Fin d), 2 ≤ (j : ℕ) → A i j = 0) (i : m) (k : n) :
    (A * B) i k = A i (lvl hd 0) * B (lvl hd 0) k + A i (lvl hd 1) * B (lvl hd 1) k := by
  rw [Matrix.mul_apply, curves_sum hd]
  intro j hj
  rw [hA i j hj, zero_mul]

private lemma curves_mul_apply_right (hd : 2 ≤ d) {m n : Type*} {A : Matrix m (Fin d) ℂ}
    {B : Matrix (Fin d) n ℂ} (hB : ∀ (j : Fin d) k, 2 ≤ (j : ℕ) → B j k = 0) (i : m) (k : n) :
    (A * B) i k = A i (lvl hd 0) * B (lvl hd 0) k + A i (lvl hd 1) * B (lvl hd 1) k := by
  rw [Matrix.mul_apply, curves_sum hd]
  intro j hj
  rw [hB j k hj, mul_zero]

/-! Vanishing of the entries outside the qubit block. -/

private lemma curves_embedQubit_left (G : Matrix (Fin 2) (Fin 2) ℂ) {i : Fin d}
    (hi : 2 ≤ (i : ℕ)) (j : Fin d) : embedQubit d G i j = 0 := by
  simp only [embedQubit, Matrix.of_apply]
  rw [dif_neg]
  rintro ⟨h1, -⟩
  omega

private lemma curves_embedQubit_right (G : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin d) {j : Fin d}
    (hj : 2 ≤ (j : ℕ)) : embedQubit d G i j = 0 := by
  simp only [embedQubit, Matrix.of_apply]
  rw [dif_neg]
  rintro ⟨-, h2⟩
  omega

private lemma curves_K0_left {i : Fin d} (hi : 2 ≤ (i : ℕ)) (j : Fin d) : K0 d i j = 0 := by
  simp only [K0, Matrix.of_apply]
  rw [if_neg]
  rintro ⟨h1, -⟩
  omega

private lemma curves_K0_right (i : Fin d) {j : Fin d} (hj : 2 ≤ (j : ℕ)) : K0 d i j = 0 := by
  simp only [K0, Matrix.of_apply]
  rw [if_neg]
  rintro ⟨-, h2⟩
  omega

private lemma curves_K1_left (hd : 2 ≤ d) {i : Fin d} (hi : 2 ≤ (i : ℕ)) (b : Fin 2) :
    K1 d i (lvl hd b) = 0 := by
  simp only [K1, Matrix.of_apply]
  rw [if_neg]
  rintro (⟨h1, -⟩ | ⟨-, h2⟩)
  · omega
  · have h3 := congrArg Fin.val h2
    rw [lvl_val] at h3
    have := b.isLt
    omega

private lemma curves_K1_right (hd : 2 ≤ d) (a : Fin 2) {k : Fin d} (hk : 2 ≤ (k : ℕ)) :
    K1 d (lvl hd a) k = 0 := by
  simp only [K1, Matrix.of_apply]
  rw [if_neg]
  rintro (⟨-, h2⟩ | ⟨h1, -⟩)
  · omega
  · rw [lvl_val] at h1
    have := a.isLt
    omega

private lemma curves_Zq_left {i : Fin d} (hi : 2 ≤ (i : ℕ)) (k : Fin d) : Zq d i k = 0 := by
  simp only [Zq, Matrix.of_apply]
  rw [if_neg, if_neg] <;> rintro ⟨-, h⟩ <;> omega

private lemma curves_Zq_right (i : Fin d) {k : Fin d} (hk : 2 ≤ (k : ℕ)) : Zq d i k = 0 := by
  simp only [Zq, Matrix.of_apply]
  rw [if_neg, if_neg] <;> rintro ⟨rfl, h⟩ <;> omega

/-! Entries on the qubit block. -/

private lemma curves_liftQubit_lvl (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    liftQubit d U (lvl hd a) (lvl hd b) = U a b := by
  simp only [liftQubit, Matrix.of_apply]
  exact dif_pos (show ((lvl hd a : Fin d) : ℕ) < 2 ∧ ((lvl hd b : Fin d) : ℕ) < 2 from
    ⟨a.isLt, b.isLt⟩)

private lemma curves_embedQubit_lvl (hd : 2 ≤ d) (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    embedQubit d G (lvl hd a) (lvl hd b) = G a b := by
  simp only [embedQubit, Matrix.of_apply]
  exact dif_pos (show ((lvl hd a : Fin d) : ℕ) < 2 ∧ ((lvl hd b : Fin d) : ℕ) < 2 from
    ⟨a.isLt, b.isLt⟩)

private lemma curves_K0_lvl (hd : 2 ≤ d) (a b : Fin 2) :
    K0 d (lvl hd a) (lvl hd b) = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b := by
  simp only [K0, Matrix.of_apply, lvl_val]
  fin_cases a <;> fin_cases b <;>
    simp only [zero_ne_one, one_ne_zero, and_true, and_false, and_self, ↓reduceIte, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

private lemma curves_K1_lvl (hd : 2 ≤ d) (a b : Fin 2) :
    K1 d (lvl hd a) (lvl hd b) = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b := by
  simp only [K1, Matrix.of_apply, lvl_val]
  fin_cases a <;> fin_cases b <;>
    simp only [zero_ne_one, one_ne_zero, and_true, and_false, and_self, false_and, or_false,
      or_self, nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, Nat.not_ofNat_le_one, ↓reduceIte,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma curves_lvl_inj (hd : 2 ≤ d) (a b : Fin 2) : lvl hd a = lvl hd b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [lvl_val, lvl_val] at h'
    exact Fin.ext h'
  · intro h
    rw [h]

private lemma curves_Zq_lvl (hd : 2 ≤ d) (a b : Fin 2) :
    Zq d (lvl hd a) (lvl hd b) = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) a b := by
  simp only [Zq, Matrix.of_apply, lvl_val, curves_lvl_inj]
  fin_cases a <;> fin_cases b <;>
    simp only [zero_ne_one, one_ne_zero, and_true, and_false, and_self, ↓reduceIte, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

private lemma curves_Zq_00 (hd : 2 ≤ d) : Zq d (lvl hd 0) (lvl hd 0) = 1 := by
  rw [curves_Zq_lvl]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]

private lemma curves_Zq_01 (hd : 2 ≤ d) : Zq d (lvl hd 0) (lvl hd 1) = 0 := by
  rw [curves_Zq_lvl]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma curves_Zq_10 (hd : 2 ≤ d) : Zq d (lvl hd 1) (lvl hd 0) = 0 := by
  rw [curves_Zq_lvl]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma curves_Zq_11 (hd : 2 ≤ d) : Zq d (lvl hd 1) (lvl hd 1) = -1 := by
  rw [curves_Zq_lvl]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-! The commutator-type derivative `G̃ K + K G̃†`, entrywise. -/

private lemma curves_comm_apply (hd : 2 ≤ d) (G : Matrix (Fin 2) (Fin 2) ℂ) (K : CMatrix (Fin d))
    (i k : Fin d) :
    (embedQubit d G * K + K * (embedQubit d G)ᴴ) i k =
      embedQubit d G i (lvl hd 0) * K (lvl hd 0) k + embedQubit d G i (lvl hd 1) * K (lvl hd 1) k +
      (K i (lvl hd 0) * star (embedQubit d G k (lvl hd 0)) +
        K i (lvl hd 1) * star (embedQubit d G k (lvl hd 1))) := by
  rw [Matrix.add_apply,
    curves_mul_apply_left hd (A := embedQubit d G) (B := K)
      (fun i j hj => curves_embedQubit_right G i hj),
    curves_mul_apply_right hd (A := K) (B := (embedQubit d G)ᴴ)
      (fun j k hj => by rw [Matrix.conjTranspose_apply, curves_embedQubit_right G k hj, star_zero])]
  simp only [Matrix.conjTranspose_apply]

private lemma curves_comm_x_K0 (hd : 2 ≤ d) :
    embedQubit d Gx * K0 d + K0 d * (embedQubit d Gx)ᴴ = Zq d := by
  ext i k
  rw [curves_comm_apply hd]
  rcases curves_lvl_cases hd i with rfl | rfl | hi <;>
  rcases curves_lvl_cases hd k with rfl | rfl | hk <;>
  simp only [Gx, Fin.isValue, curves_embedQubit_lvl, curves_K0_lvl, curves_Zq_lvl,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, add_zero, star_zero, star_one,
    star_neg, mul_neg, neg_zero, curves_K0_right, curves_K0_left, curves_embedQubit_left,
    curves_Zq_right, curves_Zq_left, *]

private lemma curves_comm_x_K1 (hd : 2 ≤ d) :
    embedQubit d Gx * K1 d + K1 d * (embedQubit d Gx)ᴴ = Zq d := by
  ext i k
  rw [curves_comm_apply hd]
  rcases curves_lvl_cases hd i with rfl | rfl | hi <;>
  rcases curves_lvl_cases hd k with rfl | rfl | hk <;>
  simp only [Gx, Fin.isValue, curves_embedQubit_lvl, curves_K1_lvl, curves_Zq_lvl,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, add_zero, star_zero, star_one,
    star_neg, mul_neg, neg_zero, curves_K1_right, curves_K1_left, curves_embedQubit_left,
    curves_Zq_right, curves_Zq_left, *]

private lemma curves_comm_y_K0 (hd : 2 ≤ d) :
    embedQubit d Gy * K0 d + K0 d * (embedQubit d Gy)ᴴ = Complex.I • Zq d := by
  ext i k
  rw [curves_comm_apply hd, Matrix.smul_apply, smul_eq_mul]
  rcases curves_lvl_cases hd i with rfl | rfl | hi <;>
  rcases curves_lvl_cases hd k with rfl | rfl | hk <;>
  simp only [Gy, Fin.isValue, curves_embedQubit_lvl, curves_K0_lvl, curves_Zq_lvl,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero, star_zero,
    RCLike.star_def, Complex.conj_I, mul_neg, neg_zero, curves_K0_right, curves_K0_left,
    curves_embedQubit_left, curves_Zq_right, curves_Zq_left, *]

private lemma curves_comm_y_K1 (hd : 2 ≤ d) :
    embedQubit d Gy * K1 d + K1 d * (embedQubit d Gy)ᴴ = (-Complex.I) • Zq d := by
  ext i k
  rw [curves_comm_apply hd, Matrix.smul_apply, smul_eq_mul]
  rcases curves_lvl_cases hd i with rfl | rfl | hi <;>
  rcases curves_lvl_cases hd k with rfl | rfl | hk <;>
  simp only [Gy, Fin.isValue, curves_embedQubit_lvl, curves_K1_lvl, curves_Zq_lvl,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero, star_zero,
    RCLike.star_def, Complex.conj_I, mul_neg, neg_zero, neg_neg, curves_K1_right, curves_K1_left,
    curves_embedQubit_left, curves_Zq_right, curves_Zq_left, *]

/-! Derivatives along the curves. -/

private lemma curves_hasMatDerivAt_lift (G : Matrix (Fin 2) (Fin 2) ℂ) :
    HasMatDerivAt (fun t => liftQubit d (qubitCurve G t)) (embedQubit d G) 0 := by
  intro i j
  by_cases h : (i : ℕ) < 2 ∧ (j : ℕ) < 2
  · have hc : HasDerivAt (fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) ((-Real.sin 0 : ℝ) : ℂ) 0 :=
      (Real.hasDerivAt_cos 0).ofReal_comp
    have hs : HasDerivAt (fun s : ℝ => ((Real.sin s : ℝ) : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
      (Real.hasDerivAt_sin 0).ofReal_comp
    have key := (hc.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⟨i, h.1⟩ ⟨j, h.2⟩)).add
      (hs.mul_const (G ⟨i, h.1⟩ ⟨j, h.2⟩))
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, zero_add] at key
    simp only [liftQubit, embedQubit, Matrix.of_apply, dif_pos h, qubitCurve, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact key
  · simp only [liftQubit, embedQubit, Matrix.of_apply, dif_neg h]
    exact hasDerivAt_const _ _

private lemma curves_hasMatDerivAt_flipKraus (G : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    HasMatDerivAt (fun t => flipKraus d (qubitCurve G t) j)
      (embedQubit d G * ![K0 d, K1 d] j + ![K0 d, K1 d] j * (embedQubit d G)ᴴ) 0 := by
  have hU := curves_hasMatDerivAt_lift (d := d) G
  have h := (hU.mul (hasMatDerivAt_const (![K0 d, K1 d] j) 0)).mul hU.conjTranspose
  refine curves_hasMatDerivAt_congr h (fun s => rfl) ?_
  rw [qubitCurve_zero, liftQubit_one]
  simp only [Matrix.mul_zero, add_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]

/-! `Z_U` on the qubit block. -/

private lemma curves_ZU_lvl (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    ZU d U (lvl hd a) (lvl hd b) = U a 0 * star (U b 0) - U a 1 * star (U b 1) := by
  have hX : ∀ (i j : Fin d), 2 ≤ (j : ℕ) → (liftQubit d U * Zq d) i j = 0 := by
    intro i j hj
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun l _ => by rw [curves_Zq_right l hj, mul_zero])
  have hZ : ∀ (j k : Fin d), 2 ≤ (j : ℕ) → Zq d j k = 0 := fun j k hj => curves_Zq_left hj k
  unfold ZU
  rw [curves_mul_apply_left hd hX, curves_mul_apply_right hd hZ, curves_mul_apply_right hd hZ]
  simp only [Matrix.conjTranspose_apply, curves_liftQubit_lvl, curves_Zq_00, curves_Zq_01,
    curves_Zq_10, curves_Zq_11]
  ring

/-! ### Main statements -/

theorem oracleKraus_hasMatDerivAt_x (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    (j : Fin 2) :
    HasMatDerivAt (fun t => oracleKraus d M (qubitCurve Gx t) j) (Zq d ⊗ₖ (1 : CMatrix M)) 0 := by
  have h := (curves_hasMatDerivAt_flipKraus (d := d) Gx j).kronecker_one (p := M)
  refine curves_hasMatDerivAt_congr h (fun s => rfl) ?_
  fin_cases j
  · show (embedQubit d Gx * K0 d + K0 d * (embedQubit d Gx)ᴴ) ⊗ₖ (1 : CMatrix M) =
      Zq d ⊗ₖ (1 : CMatrix M)
    rw [curves_comm_x_K0 hd]
  · show (embedQubit d Gx * K1 d + K1 d * (embedQubit d Gx)ᴴ) ⊗ₖ (1 : CMatrix M) =
      Zq d ⊗ₖ (1 : CMatrix M)
    rw [curves_comm_x_K1 hd]

theorem oracleKraus_hasMatDerivAt_y (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    (j : Fin 2) :
    HasMatDerivAt (fun t => oracleKraus d M (qubitCurve Gy t) j)
      (Complex.I • ![Zq d ⊗ₖ (1 : CMatrix M), -(Zq d ⊗ₖ (1 : CMatrix M))] j) 0 := by
  have h := (curves_hasMatDerivAt_flipKraus (d := d) Gy j).kronecker_one (p := M)
  refine curves_hasMatDerivAt_congr h (fun s => rfl) ?_
  fin_cases j
  · show (embedQubit d Gy * K0 d + K0 d * (embedQubit d Gy)ᴴ) ⊗ₖ (1 : CMatrix M) =
      Complex.I • (Zq d ⊗ₖ (1 : CMatrix M))
    rw [curves_comm_y_K0 hd, Matrix.smul_kronecker]
  · show (embedQubit d Gy * K1 d + K1 d * (embedQubit d Gy)ᴴ) ⊗ₖ (1 : CMatrix M) =
      Complex.I • -(Zq d ⊗ₖ (1 : CMatrix M))
    rw [curves_comm_y_K1 hd, Matrix.smul_kronecker, neg_smul, smul_neg]

theorem ZU_x_01 (hd : 2 ≤ d) (t : ℝ) :
    ZU d (qubitCurve Gx t) (lvl hd 0) (lvl hd 1) = -((Real.sin (2 * t) : ℝ) : ℂ) := by
  rw [curves_ZU_lvl hd, Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hc : (starRingEnd ℂ) ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold qubitCurve
  generalize ((Real.cos t : ℝ) : ℂ) = c at hc hs ⊢
  generalize ((Real.sin t : ℝ) : ℂ) = s at hc hs ⊢
  simp only [Gx, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
    Matrix.smul_empty, mul_neg, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add, ne_eq,
    one_ne_zero, zero_ne_one, not_false_eq_true, star_neg, RCLike.star_def, hc, hs]
  ring1

theorem ZU_x_11 (hd : 2 ≤ d) (t : ℝ) :
    ZU d (qubitCurve Gx t) (lvl hd 1) (lvl hd 1) = -((Real.cos (2 * t) : ℝ) : ℂ) := by
  rw [curves_ZU_lvl hd, Real.cos_two_mul', Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_pow]
  have hc : (starRingEnd ℂ) ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold qubitCurve
  generalize ((Real.cos t : ℝ) : ℂ) = c at hc hs ⊢
  generalize ((Real.sin t : ℝ) : ℂ) = s at hc hs ⊢
  simp only [Gx, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
    Matrix.smul_empty, mul_neg, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add, ne_eq,
    one_ne_zero, not_false_eq_true, star_neg, RCLike.star_def, hc, hs, neg_mul,
    neg_neg, neg_sub]
  ring1

theorem ZU_y_01 (hd : 2 ≤ d) (t : ℝ) :
    ZU d (qubitCurve Gy t) (lvl hd 0) (lvl hd 1) = -(Complex.I * ((Real.sin (2 * t) : ℝ) : ℂ)) := by
  rw [curves_ZU_lvl hd, Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hc : (starRingEnd ℂ) ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold qubitCurve
  generalize ((Real.cos t : ℝ) : ℂ) = c at hc hs ⊢
  generalize ((Real.sin t : ℝ) : ℂ) = s at hc hs ⊢
  simp only [Gy, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
    Matrix.smul_empty, Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add, ne_eq, one_ne_zero,
    zero_ne_one, not_false_eq_true, star_mul', RCLike.star_def, hc, hs, Complex.conj_I, mul_neg]
  ring1

theorem ZU_y_11 (hd : 2 ≤ d) (t : ℝ) :
    ZU d (qubitCurve Gy t) (lvl hd 1) (lvl hd 1) = -((Real.cos (2 * t) : ℝ) : ℂ) := by
  rw [curves_ZU_lvl hd, Real.cos_two_mul', Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_pow]
  have hc : (starRingEnd ℂ) ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold qubitCurve
  generalize ((Real.cos t : ℝ) : ℂ) = c at hc hs ⊢
  generalize ((Real.sin t : ℝ) : ℂ) = s at hc hs ⊢
  simp only [Gy, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
    Matrix.smul_empty, Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add, ne_eq, one_ne_zero,
    not_false_eq_true, star_mul', RCLike.star_def, hc, hs, Complex.conj_I, mul_neg,
    neg_sub]
  linear_combination (-s ^ 2) * Complex.I_sq

end
end Indefinite
