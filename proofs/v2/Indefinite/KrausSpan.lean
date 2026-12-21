import QIT.Core.Map

/-!
# Two Kraus representations of one map

If a Kraus family `T` gives the same map as two Hilbert–Schmidt orthonormal operators `R₀, R₁`,
then every `T i` lies in their span and the coefficients on `R₁` have total weight one.
(The coefficient matrix of two Kraus representations is an isometry.)
-/

open Matrix QIT

namespace Indefinite
noncomputable section

/-- Pointwise form of composing a Kraus family with a fixed input map. -/
private theorem krausSpan_ofKraus_mul_right_apply {κ A C O : Type*} [Fintype κ] [Fintype A]
    [Fintype C] [Fintype O] [DecidableEq A] [DecidableEq C] [DecidableEq O]
    (K : κ → Matrix O A ℂ) (E : Matrix A C ℂ) (X : Matrix C C ℂ) :
    MatrixMap.ofKraus (fun i => K i * E) X = MatrixMap.ofKraus K (E * X * Eᴴ) := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Composing both sides of a Kraus identity with the same input map. -/
theorem ofKraus_mul_right_eq {ι κ A C O : Type*} [Fintype ι] [Fintype κ] [Fintype A] [Fintype C]
    [Fintype O] [DecidableEq A] [DecidableEq C] [DecidableEq O]
    (T : ι → Matrix O A ℂ) (S : κ → Matrix O A ℂ)
    (h : MatrixMap.ofKraus T = MatrixMap.ofKraus S) (E : Matrix A C ℂ) :
    MatrixMap.ofKraus (fun i => T i * E) = MatrixMap.ofKraus (fun k => S k * E) := by
  refine LinearMap.ext fun X => ?_
  rw [krausSpan_ofKraus_mul_right_apply T E X, krausSpan_ofKraus_mul_right_apply S E X, h]

/-! ### Hilbert–Schmidt inner product and the Kraus quadratic form -/

/-- Hilbert–Schmidt inner product `⟪Y, Z⟫ = tr (Yᴴ Z)`. -/
private def krausSpanIp {O A : Type*} [Fintype O] [Fintype A] (Y Z : Matrix O A ℂ) : ℂ :=
  (Yᴴ * Z).trace

private theorem krausSpanIp_eq_sum {O A : Type*} [Fintype O] [Fintype A] (Y Z : Matrix O A ℂ) :
    krausSpanIp Y Z = ∑ p : O × A, star (Y p.1 p.2) * Z p.1 p.2 := by
  simp only [krausSpanIp, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type_right]

private theorem krausSpanIp_sub_right {O A : Type*} [Fintype O] [Fintype A]
    (Y Z W : Matrix O A ℂ) : krausSpanIp Y (Z - W) = krausSpanIp Y Z - krausSpanIp Y W := by
  simp only [krausSpanIp, Matrix.mul_sub, Matrix.trace_sub]

private theorem krausSpanIp_smul_right {O A : Type*} [Fintype O] [Fintype A]
    (Y Z : Matrix O A ℂ) (c : ℂ) : krausSpanIp Y (c • Z) = c * krausSpanIp Y Z := by
  simp only [krausSpanIp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private theorem krausSpanIp_swap {O A : Type*} [Fintype O] [Fintype A]
    (Y Z : Matrix O A ℂ) : krausSpanIp Z Y = star (krausSpanIp Y Z) := by
  simp only [krausSpanIp]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- A finite sum of squared moduli vanishes only if every term vanishes. -/
private theorem krausSpan_eq_zero_of_sum_star_mul_self {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (h : ∑ i, star (z i) * z i = 0) (i : ι) : z i = 0 := by
  have hn : ∀ j, star (z j) * z j = ((Complex.normSq (z j) : ℝ) : ℂ) := fun j => by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  simp only [hn] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (z j))).1 h i
    (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.1 hi

private theorem krausSpanIp_self_eq_zero {O A : Type*} [Fintype O] [Fintype A]
    {D : Matrix O A ℂ} (h : krausSpanIp D D = 0) : D = 0 := by
  rw [krausSpanIp_eq_sum] at h
  ext o a
  exact krausSpan_eq_zero_of_sum_star_mul_self (fun p : O × A => D p.1 p.2) h (o, a)

/-- Entries of a Kraus map on matrix units. -/
private theorem krausSpan_ofKraus_single_apply {κ O A : Type*} [Fintype κ] [Fintype O]
    [Fintype A] [DecidableEq O] [DecidableEq A]
    (K : κ → Matrix O A ℂ) (x x' : A) (y y' : O) :
    MatrixMap.ofKraus K (Matrix.single x x' (1 : ℂ)) y y' =
      ∑ k : κ, K k y x * star (K k y' x') := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  change (K k * Matrix.single x x' (1 : ℂ) * (K k)ᴴ) y y' =
    K k y x * star (K k y' x')
  simp only [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply]
  have hinner : ∀ x1 : A,
      (∑ x2 : A, (if x = x2 ∧ x' = x1 then K k y x2 else 0)) =
        if x' = x1 then K k y x else 0 := by
    intro x1
    by_cases hx1 : x' = x1
    · subst x1
      simp
    · simp [hx1]
  simp [hinner]

/-- The quadratic form `Y ↦ ∑ₖ |⟪Y, Kₖ⟫|²` only depends on the Kraus map. -/
private theorem krausSpan_quad {κ O A : Type*} [Fintype κ] [Fintype O] [Fintype A]
    [DecidableEq O] [DecidableEq A] (K : κ → Matrix O A ℂ) (Y : Matrix O A ℂ) :
    ∑ k, star (krausSpanIp Y (K k)) * krausSpanIp Y (K k) =
      ∑ p : O × A, ∑ q : O × A, (Y p.1 p.2 * star (Y q.1 q.2)) *
        MatrixMap.ofKraus K (Matrix.single q.2 p.2 (1 : ℂ)) q.1 p.1 := by
  simp only [krausSpanIp_eq_sum, star_sum, star_mul', star_star, Finset.sum_mul_sum]
  simp only [krausSpan_ofKraus_single_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Kraus span lemma.** -/
theorem kraus_two_decomposition {ι A O : Type*} [Fintype ι] [Fintype A] [Fintype O]
    [DecidableEq A] [DecidableEq O]
    (T : ι → Matrix O A ℂ) (R₀ R₁ : Matrix O A ℂ)
    (h : MatrixMap.ofKraus T = MatrixMap.ofKraus ![R₀, R₁])
    (h₀₀ : (R₀ᴴ * R₀).trace = 1) (h₁₁ : (R₁ᴴ * R₁).trace = 1) (h₀₁ : (R₀ᴴ * R₁).trace = 0) :
    ∃ α β : ι → ℂ, (∀ i, T i = α i • R₀ + β i • R₁) ∧ ∑ i, star (β i) * β i = 1 := by
  have key : ∀ Y : Matrix O A ℂ,
      ∑ i, star (krausSpanIp Y (T i)) * krausSpanIp Y (T i) =
        star (krausSpanIp Y R₀) * krausSpanIp Y R₀ +
          star (krausSpanIp Y R₁) * krausSpanIp Y R₁ := by
    intro Y
    rw [krausSpan_quad T Y, h, ← krausSpan_quad ![R₀, R₁] Y, Fin.sum_univ_two]
    rfl
  have h00 : krausSpanIp R₀ R₀ = 1 := h₀₀
  have h11 : krausSpanIp R₁ R₁ = 1 := h₁₁
  have h01 : krausSpanIp R₀ R₁ = 0 := h₀₁
  have h10 : krausSpanIp R₁ R₀ = 0 := by rw [krausSpanIp_swap, h01, star_zero]
  refine ⟨fun i => krausSpanIp R₀ (T i), fun i => krausSpanIp R₁ (T i), ?_, ?_⟩
  · intro i
    obtain ⟨D, hD⟩ : ∃ D : Matrix O A ℂ,
        D = T i - krausSpanIp R₀ (T i) • R₀ - krausSpanIp R₁ (T i) • R₁ := ⟨_, rfl⟩
    have hlin : ∀ Y : Matrix O A ℂ, krausSpanIp Y D =
        krausSpanIp Y (T i) - krausSpanIp R₀ (T i) * krausSpanIp Y R₀ -
          krausSpanIp R₁ (T i) * krausSpanIp Y R₁ := by
      intro Y
      rw [hD, krausSpanIp_sub_right, krausSpanIp_sub_right, krausSpanIp_smul_right,
        krausSpanIp_smul_right]
    have hR0D : krausSpanIp R₀ D = 0 := by
      rw [hlin, h00, h01]
      ring
    have hR1D : krausSpanIp R₁ D = 0 := by
      rw [hlin, h10, h11]
      ring
    have hDR0 : krausSpanIp D R₀ = 0 := by rw [krausSpanIp_swap, hR0D, star_zero]
    have hDR1 : krausSpanIp D R₁ = 0 := by rw [krausSpanIp_swap, hR1D, star_zero]
    have hQ : ∑ j, star (krausSpanIp D (T j)) * krausSpanIp D (T j) = 0 := by
      rw [key D, hDR0, hDR1, star_zero, mul_zero, add_zero]
    have hDT : krausSpanIp D (T i) = 0 :=
      krausSpan_eq_zero_of_sum_star_mul_self (fun j => krausSpanIp D (T j)) hQ i
    have hDD : krausSpanIp D D = 0 := by
      rw [hlin D, hDT, hDR0, hDR1]
      ring
    have hD0 : D = 0 := krausSpanIp_self_eq_zero hDD
    rw [hD0, eq_comm, sub_sub, sub_eq_zero] at hD
    exact hD
  · have hR := key R₁
    rw [h10, h11, star_zero, zero_mul, zero_add, star_one, one_mul] at hR
    exact hR

end
end Indefinite
