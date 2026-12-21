import Indefinite.NoiseModels

/-!
# Proposition 13 blueprint: the cross operator of a channel

For a map `N` on `n × n` matrices, `otCross N` is the matrix on `n × n` with entries
`X_N((z₁,z₂),(z₁',z₂')) = ⟨z₁| N(|z₁'⟩⟨z₂|) |z₂'⟩`.  It is the operator that appears when the
call `CSWAP · N · CSWAP` reads one list entry and writes another (`otListCross`):
* `otCross id = 1`,
* `otCross Δ_U = Π_U = Σ_i P_i ⊗ P_i` (`otPi`), an orthogonal projection,
* `Re Tr(Π_U Π_V) = d (1 - MED²(U,V))`.

Also the elementary facts `MED²(U,U) = 0`, `MED²(U,V) = MED²(V,U)`, `MED²(U,V) ≥ 0`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable

namespace Indefinite
namespace OrdTest

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The cross operator `X_N((z₁,z₂),(z₁',z₂')) = ⟨z₁| N(|z₁'⟩⟨z₂|) |z₂'⟩`. -/
def otCross (N : MatrixMap n n) : Matrix (n × n) (n × n) ℂ :=
  fun z z' => N (Matrix.single z'.1 z.2 1) z.1 z'.2

/-- `Π_U = Σ_i P_i ⊗ P_i` with `P_i = |u_i⟩⟨u_i|`. -/
def otPi (U : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  ∑ i, Matrix.kronecker (basisProjection U i) (basisProjection U i)

/-! ### Private helpers -/

/-- `Δ_U(X) = Σ_i P_i X P_i` (the Kraus operators `P_i` are Hermitian). -/
private theorem otc_dephasing_apply (U X : Matrix n n ℂ) :
    dephasing U X = ∑ i, basisProjection U i * X * basisProjection U i := by
  change ∑ i, basisProjection U i * X * (basisProjection U i)ᴴ = _
  simp only [basisProjection_hermitian]

/-- `(A |a⟩⟨b| B)_{xy} = A_{xa} B_{by}`. -/
private theorem otc_mul_single_mul_apply (A B : Matrix n n ℂ) (a b x y : n) :
    (A * Matrix.single a b (1 : ℂ) * B) x y = A x a * B b y := by
  have h1 : ∀ k, (A * Matrix.single a b (1 : ℂ)) x k = if b = k then A x a else 0 := by
    intro k
    by_cases hk : b = k
    · subst hk
      rw [Matrix.mul_single_apply_same, mul_one, if_pos rfl]
    · rw [if_neg hk]
      exact Matrix.mul_single_apply_of_ne (1 : ℂ) a b x k (Ne.symm hk) A
  rw [Matrix.mul_apply]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [Fintype n] [DecidableEq n] in
/-- Entries of a Kronecker product at general pair indices. -/
private theorem otc_kronecker_apply (A B : Matrix n n ℂ) (z z' : n × n) :
    Matrix.kronecker A B z z' = A z.1 z'.1 * B z.2 z'.2 := rfl

open scoped Kronecker in
/-- `otPi` with the Kronecker notation of Mathlib. -/
private theorem otc_otPi_eq (U : Matrix n n ℂ) :
    otPi U = ∑ i, basisProjection U i ⊗ₖ basisProjection U i := rfl

omit [Fintype n] in
/-- `(|z₁'⟩⟨z₂|)_{z₁ z₂'} = δ_{z z'}`. -/
private theorem otc_single_apply_eq_one (z z' : n × n) :
    (Matrix.single z'.1 z.2 (1 : ℂ)) z.1 z'.2 = (1 : Matrix (n × n) (n × n) ℂ) z z' := by
  by_cases h : z = z'
  · subst h
    rw [Matrix.single_apply_same, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    exact Matrix.single_apply_of_ne _ _ _ _ _
      (fun hh => h (Prod.ext_iff.2 ⟨hh.1.symm, hh.2⟩))

private theorem otc_normSq_eq (w : ℂ) : ((Complex.normSq w : ℝ) : ℂ) = w * star w := by
  rw [← Complex.mul_conj, starRingEnd_apply]

/-- `Tr(P_i Q_j) = |⟨u_i|v_j⟩|² = |(U†V)_ij|²`, for arbitrary matrices `U`, `V`. -/
private theorem otc_trace_bP_mul (U V : Matrix n n ℂ) (i j : n) :
    trace (basisProjection U i * basisProjection V j) =
      ((Complex.normSq ((Uᴴ * V) i j) : ℝ) : ℂ) := by
  rw [otc_normSq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    ICO.LudersPromise.basisProjection_rankOne, rankOneMatrix_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- For `W† W = 1` every column has unit norm, so `|W_ij|² ≤ 1` and
`Σ_ij |W_ij|⁴ ≤ Σ_ij |W_ij|² = d`. -/
private theorem otc_sum_normSq_sq_le (W : Matrix n n ℂ) (hWW : Wᴴ * W = 1) :
    ∑ i, ∑ j, Complex.normSq (W i j) ^ 2 ≤ (Fintype.card n : ℝ) := by
  have hcol : ∀ j, ∑ k, Complex.normSq (W k j) = 1 := by
    intro j
    have h1 := congrFun (congrFun hWW j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ((∑ k, Complex.normSq (W k j) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    exact_mod_cast h2
  have hle : ∀ i j, Complex.normSq (W i j) ≤ 1 := by
    intro i j
    rw [← hcol j]
    exact Finset.single_le_sum (f := fun k => Complex.normSq (W k j))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  calc ∑ i, ∑ j, Complex.normSq (W i j) ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (W i j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h0 := Complex.normSq_nonneg (W i j)
        have h1 := hle i j
        nlinarith
    _ = ∑ j, ∑ i, Complex.normSq (W i j) := Finset.sum_comm
    _ = (Fintype.card n : ℝ) := by
        simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- `X_{Δ_U} = Π_U`: `Δ_U(|z₁'⟩⟨z₂|)_{z₁ z₂'} = Σ_i (P_i)_{z₁ z₁'} (P_i)_{z₂ z₂'}`. -/
theorem otCross_dephasing (U : Matrix n n ℂ) : otCross (dephasing U) = otPi U := by
  ext z z'
  simp only [otCross, otPi, otc_dephasing_apply, Matrix.sum_apply, otc_mul_single_mul_apply,
    otc_kronecker_apply]

/-- `otCross` is linear. -/
theorem otCross_add_smul (N N' : MatrixMap n n) (z : ℂ) :
    otCross (N + N') = otCross N + otCross N' ∧ otCross (z • N) = z • otCross N := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [otCross, LinearMap.add_apply, Matrix.add_apply]
  · ext a b
    simp only [otCross, LinearMap.smul_apply, Matrix.smul_apply]

/-- `X_{(1-p) id + p C} = (1-p)·1 + p X_C` (`X_id = 1`). -/
theorem otCross_comb (p : ℝ) (C : MatrixMap n n) :
    otCross ((1 - p) • LinearMap.id + p • C) =
      (1 - p) • (1 : Matrix (n × n) (n × n) ℂ) + p • otCross C := by
  ext z z'
  simp only [otCross, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.add_apply, Matrix.smul_apply, otc_single_apply_eq_one]

/-- For a unitary `U`, `Π_U` is an orthogonal projection, and it is invariant under swapping the
two tensor factors. -/
theorem otPi_props (U : Matrix.unitaryGroup n ℂ) :
    (otPi (U : Matrix n n ℂ))ᴴ = otPi (U : Matrix n n ℂ) ∧
      otPi (U : Matrix n n ℂ) * otPi (U : Matrix n n ℂ) = otPi (U : Matrix n n ℂ) ∧
      ∀ z z' : n × n, otPi (U : Matrix n n ℂ) z.swap z'.swap = otPi (U : Matrix n n ℂ) z z' := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := U.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [otc_otPi_eq, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_kronecker, basisProjection_hermitian]
  · rw [otc_otPi_eq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.mul_kronecker_mul, basisProjection_mul _ hU, if_pos rfl]
    · intro j _ hj
      rw [← Matrix.mul_kronecker_mul, basisProjection_mul _ hU, if_neg (Ne.symm hj),
        Matrix.zero_kronecker]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro z z'
    simp only [otPi, Matrix.sum_apply, otc_kronecker_apply, Prod.fst_swap, Prod.snd_swap]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `Tr(Π_U Π_V) = Σ_ij Tr(P_i Q_j)² = Σ_ij |⟨u_i|v_j⟩|⁴ = d (1 - MED²(U,V))`. -/
theorem otPi_trace_mul [Nonempty n] (U V : Matrix n n ℂ) :
    (trace (otPi U * otPi V)).re = (Fintype.card n : ℝ) * (1 - med2 U V) := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have htr : trace (otPi U * otPi V) =
      ∑ i, ∑ j, ((Complex.normSq ((Uᴴ * V) i j) ^ 2 : ℝ) : ℂ) := by
    rw [otc_otPi_eq, otc_otPi_eq, Finset.sum_mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, otc_trace_bP_mul,
      Complex.ofReal_pow]
    ring
  rw [htr]
  simp only [Complex.re_sum, Complex.ofReal_re]
  unfold med2
  rw [sub_sub_cancel, mul_div_cancel₀ _ hcard]

/-- `MED²(U,U) = 0`: measuring twice in the same basis never changes the outcome.  (Used for the
second sentence of Proposition 13: for `A = B = Δ_U` the visibility is `0`.) -/
theorem otMed2_self [Nonempty n] (U : Matrix.unitaryGroup n ℂ) :
    med2 (U : Matrix n n ℂ) (U : Matrix n n ℂ) = 0 := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := U.2.1
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hrow : ∀ i : n, ∑ j : n, Complex.normSq ((1 : Matrix n n ℂ) i j) ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, Complex.normSq_one, one_pow]
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  unfold med2
  rw [hU]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_self hcard, sub_self]

/-- `MED²` is symmetric: `|(U†V)_ij| = |(V†U)_ji|`. -/
theorem otMed2_comm (U V : Matrix n n ℂ) : med2 U V = med2 V U := by
  have key : ∀ a b : n, Complex.normSq ((Vᴴ * U) a b) = Complex.normSq ((Uᴴ * V) b a) := by
    intro a b
    have h : (Vᴴ * U) a b = star ((Uᴴ * V) b a) := by
      rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [h, Complex.star_def, Complex.normSq_conj]
  unfold med2
  simp only [key]
  rw [Finset.sum_comm]

/-- `MED²(U,V) ≥ 0` (it is a probability, `med2_eq_change_probability`). -/
theorem otMed2_nonneg [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    0 ≤ med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) := by
  have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := U.2.2
  have hVV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := V.2.1
  have hWW : ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))ᴴ *
      ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))
        = (V : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) *
            (V : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hVV]
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  unfold med2
  rw [sub_nonneg, div_le_one₀ hcard]
  exact otc_sum_normSq_sq_le _ hWW

end

end OrdTest
end Indefinite
