import Indefinite.OTMixCross

/-!
# Proposition 13 blueprint: zero visibility forces a common basis

If `A`, `B` are mixtures of measurements with `S(A,B) = 0`, then `A = B = Δ_W` for one unitary
`W`.  Algebraic route (no almost-everywhere arguments):
1. `‖X_A - X_B‖² = d(2 S(A,B) - S(A,A) - S(B,B)) ≤ 0`, so `X_A = X_B` and `S(A,A) = 0`;
2. `S(A,A) = ∫∫ MED² = 0` gives `W` with `∫ MED²(U,W) dμ_A(U) = 0`;
3. `‖X_A - Π_W‖² = 2d ∫ MED²(U,W) dμ_A(U) = 0`, so `X_A = Π_W = X_{Δ_W}`;
4. `X_N` determines `N`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
namespace OrdTest

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `N(|y⟩⟨y'|)_{x x'} = X_N((x,y'),(y,x'))`, so `X_N` determines `N`. -/
theorem otCross_injective {N N' : MatrixMap n n} (h : otCross N = otCross N') : N = N' := by
  have hs : ∀ y y' : n, N (Matrix.single y y' 1) = N' (Matrix.single y y' 1) := by
    intro y y'
    ext x x'
    exact congrFun (congrFun h (x, y')) (y, x')
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hij : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hij, map_smul, map_smul, hs]

/-- Two Hermitian matrices with `Re Tr((X - Y)²) ≤ 0` are equal (`Tr(H²) = Σ |H_ij|²`). -/
theorem otHerm_eq_of_trace_sq {m : Type} [Fintype m] [DecidableEq m] {X Y : Matrix m m ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : (trace ((X - Y) * (X - Y))).re ≤ 0) :
    X = Y := by
  have hH : (X - Y)ᴴ = X - Y := (hX.sub hY).eq
  have hpsd : 0 ≤ trace ((X - Y)ᴴ * (X - Y)) :=
    (Matrix.posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg
  rw [hH] at hpsd
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hpsd
  have h0 : trace ((X - Y)ᴴ * (X - Y)) = 0 := by
    rw [hH]
    apply Complex.ext
    · simp only [Complex.zero_re]
      linarith
    · simp only [Complex.zero_im]
      linarith
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

/-- If `∫∫ MED²(U,V) dμ dμ = 0`, some `W` has `∫ MED²(U,W) dμ(U) ≤ 0` (a continuous nonnegative
function with zero integral against a probability measure vanishes somewhere; then use the
symmetry of `MED²`). -/
theorem otExists_good_basis [Nonempty n] {μ : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μ]
    (h : ∫ U, ∫ V, med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) ∂μ ∂μ = 0) :
    ∃ W : Matrix.unitaryGroup n ℂ, ∫ U, med2 (U : Matrix n n ℂ) (W : Matrix n n ℂ) ∂μ ≤ 0 := by
  haveI : SecondCountableTopology (Matrix.unitaryGroup n ℂ) := by
    haveI : SecondCountableTopology (Matrix n n ℂ) := by
      change SecondCountableTopology (n → n → ℂ)
      infer_instance
    change SecondCountableTopology ({x // x ∈ (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ))})
    infer_instance
  have hint : Integrable (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
      med2 (UV.1 : Matrix n n ℂ) (UV.2 : Matrix n n ℂ)) (μ.prod μ) :=
    (otMed2_continuous (n := n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun U : Matrix.unitaryGroup n ℂ =>
      ∫ V, med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) ∂μ) μ := hint.integral_prod_left
  obtain ⟨W, hW⟩ := exists_le_integral hg
  rw [h] at hW
  refine ⟨W, ?_⟩
  calc ∫ U, med2 (U : Matrix n n ℂ) (W : Matrix n n ℂ) ∂μ
      = ∫ U, med2 (W : Matrix n n ℂ) (U : Matrix n n ℂ) ∂μ := by
        congr 1
        funext U
        exact otMed2_comm _ _
    _ ≤ 0 := hW

/-- For two mixtures, `Re Tr((X_A - X_B)²) = d (2 S(A,B) - S(A,A) - S(B,B))`; so
`2 S(A,B) ≤ S(A,A) + S(B,B)` forces `X_A = X_B`, hence `A = B`. -/
private theorem otMix_eq_of_vis_le [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B)
    (h : 2 * visibility A B ≤ visibility A A + visibility B B) : A = B := by
  apply otCross_injective
  have hXA : (otCross A).IsHermitian := (otMix_cross_props hA).1.isHermitian
  have hXB : (otCross B).IsHermitian := (otMix_cross_props hB).1.isHermitian
  apply otHerm_eq_of_trace_sq hXA hXB
  have hAA := otMix_cross_trace hA hA
  have hAB := otMix_cross_trace hA hB
  have hBA := otMix_cross_trace hB hA
  have hBB := otMix_cross_trace hB hB
  have hcomm : visibility A B = visibility B A := (otMix_visibility_nonneg_comm hA hB).2
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexp : trace ((otCross A - otCross B) * (otCross A - otCross B)) =
      trace (otCross A * otCross A) - trace (otCross A * otCross B) -
        trace (otCross B * otCross A) + trace (otCross B * otCross B) := by
    simp only [sub_mul, mul_sub, Matrix.trace_sub]
    ring
  rw [hexp]
  simp only [Complex.add_re, Complex.sub_re]
  rw [hAA, hAB, hBA, hBB, ← hcomm]
  have key : 0 ≤ (Fintype.card n : ℝ) *
      (visibility A A + visibility B B - 2 * visibility A B) :=
    mul_nonneg hd.le (by linarith)
  nlinarith [key]

/-- Zero visibility between two mixtures of measurements forces both to be the same
measurement `Δ_W`. -/
theorem otMix_common_basis [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) (h : visibility A B = 0) :
    ∃ W : Matrix.unitaryGroup n ℂ,
      A = dephasing (W : Matrix n n ℂ) ∧ B = dephasing (W : Matrix n n ℂ) := by
  have hAAnn : 0 ≤ visibility A A := (otMix_visibility_nonneg_comm hA hA).1
  have hBBnn : 0 ≤ visibility B B := (otMix_visibility_nonneg_comm hB hB).1
  have hAB : A = B := otMix_eq_of_vis_le hA hB (by rw [h]; linarith)
  have hAA0 : visibility A A = 0 := by
    have h' := h
    rwa [← hAB] at h'
  have h2 : ∫ U, ∫ V, med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) ∂μA ∂μA = 0 := by
    rw [← otMix_visibility hA hA]
    exact hAA0
  obtain ⟨W, hW⟩ := otExists_good_basis h2
  have hD := otMix_dirac W
  have hvisAW : visibility A (dephasing (W : Matrix n n ℂ)) ≤ 0 := by
    rw [otMix_visibility hA hD]
    simpa only [integral_dirac] using hW
  have hWWnn : 0 ≤ visibility (dephasing (W : Matrix n n ℂ)) (dephasing (W : Matrix n n ℂ)) :=
    (otMix_visibility_nonneg_comm hD hD).1
  have hAW : A = dephasing (W : Matrix n n ℂ) :=
    otMix_eq_of_vis_le hA hD (by linarith)
  exact ⟨W, hAW, hAB.symm.trans hAW⟩

end

end OrdTest
end Indefinite
