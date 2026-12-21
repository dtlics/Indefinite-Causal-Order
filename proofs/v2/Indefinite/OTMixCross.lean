import Indefinite.OTMixInt

/-!
# Proposition 13 blueprint: the cross operator of a mixture

For a mixture `A = E_μ Δ_U`, the cross operator is `X_A = E_μ Π_U`.  It is a positive operator
below the identity, invariant under swapping the two factors, and
`Re Tr(X_A X_B) = d (1 - S(A,B))`.  Also: the half-sum `C = (A+B)/2` has
`S(C,C) ≥ S(A,B)/2`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
namespace OrdTest

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Private helpers -/

/-- The entries of `Π_U` are continuous in `U` (`Π_U = X_{Δ_U}`). -/
private theorem omc_pi_continuous (z z' : n × n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => otPi (U : Matrix n n ℂ) z z') := by
  refine (otDephasing_entry_continuous (n := n) (Matrix.single z'.1 z.2 1) z.1 z'.2).congr
    fun U => ?_
  exact congrFun (congrFun (otCross_dephasing (U : Matrix n n ℂ)) z) z'

/-- Continuous functions on the (compact) unitary group are integrable for a finite measure. -/
private theorem omc_integrable [Nonempty n] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Matrix.unitaryGroup n ℂ)} [IsFiniteMeasure μ]
    {f : Matrix.unitaryGroup n ℂ → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Quadratic forms commute with an entrywise integral. -/
private theorem omc_quad_integral {α m : Type*} [MeasurableSpace α] [Fintype m]
    {μ : Measure α} (F : α → Matrix m m ℂ) (M : Matrix m m ℂ)
    (hM : ∀ i j, M i j = ∫ a, F a i j ∂μ) (hF : ∀ i j, Integrable (fun a => F a i j) μ)
    (x : m → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = ∫ a, star x ⬝ᵥ (F a *ᵥ x) ∂μ := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => ((hF i j).mul_const (x j)).const_mul ((star x) i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ((hF i j).mul_const (x j)).const_mul ((star x) i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const, ← hM]

/-- Traces against a fixed matrix commute with an entrywise integral. -/
private theorem omc_trace_integral {α m : Type*} [MeasurableSpace α] [Fintype m]
    {μ : Measure α} (F : α → Matrix m m ℂ) (M : Matrix m m ℂ)
    (hM : ∀ i j, M i j = ∫ a, F a i j ∂μ) (hF : ∀ i j, Integrable (fun a => F a i j) μ)
    (C : Matrix m m ℂ) :
    trace (C * M) = ∫ a, trace (C * F a) ∂μ ∧
      trace (M * C) = ∫ a, trace (F a * C) ∂μ := by
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (hF j i).const_mul (C i j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hF j i).const_mul (C i j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← hM]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (hF i j).mul_const (C j i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hF i j).mul_const (C j i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, ← hM]

/-- The integral of a function with values in `[0, ∞) ⊆ ℂ` is nonnegative. -/
private theorem omc_integral_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ ∫ a, f a ∂μ := by
  have hfe : ∀ a, f a = ((f a).re : ℂ) := fun a =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp (hf a)).2.symm)
  have h1 : ∫ a, f a ∂μ = ∫ a, ((f a).re : ℂ) ∂μ := integral_congr_ae (ae_of_all _ hfe)
  rw [h1, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun a => (Complex.nonneg_iff.mp (hf a)).1)

/-- An orthogonal projection `P` and its complement `1 - P` are positive semidefinite. -/
private theorem omc_proj_psd {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) : P.PosSemidef ∧ (1 - P).PosSemidef := by
  constructor
  · have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hH, hI] at h
  · have h1 : (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    have h2 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hI, sub_self, sub_zero]
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rwa [h1, h2] at h

/-! ### Main results -/

/-- Entrywise, `X_A = ∫ Π_U dμ(U)`. -/
theorem otMix_cross_apply {μ : Measure (Matrix.unitaryGroup n ℂ)} {A : MatrixMap n n}
    (hA : OTMix μ A) (z z' : n × n) :
    otCross A z z' = ∫ U, otPi (U : Matrix n n ℂ) z z' ∂μ := by
  have h := hA (Matrix.single z'.1 z.2 1) z.1 z'.2
  refine h.trans (integral_congr_ae (ae_of_all _ fun U => ?_))
  exact congrFun (congrFun (otCross_dephasing (U : Matrix n n ℂ)) z) z'

/-- `0 ≤ X_A ≤ 1` and `X_A` is swap invariant: each `Π_U` is a swap-invariant orthogonal
projection, and quadratic forms commute with the (entrywise) integral. -/
theorem otMix_cross_props [Nonempty n] {μ : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μ] {A : MatrixMap n n} (hA : OTMix μ A) :
    (otCross A).PosSemidef ∧ (1 - otCross A).PosSemidef ∧
      ∀ z z' : n × n, otCross A z.swap z'.swap = otCross A z z' := by
  have hint : ∀ z z' : n × n, Integrable (fun U : Matrix.unitaryGroup n ℂ =>
      otPi (U : Matrix n n ℂ) z z') μ := fun z z' => omc_integrable (omc_pi_continuous z z')
  have hherm : (otCross A).IsHermitian := by
    refine Matrix.IsHermitian.ext fun z z' => ?_
    rw [otMix_cross_apply hA, otMix_cross_apply hA]
    show (starRingEnd ℂ) (∫ U, otPi (U : Matrix n n ℂ) z' z ∂μ) = _
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    have h := congrFun (congrFun (otPi_props U).1 z) z'
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have hentry : ∀ z z' : n × n, (1 - otCross A) z z' =
      ∫ U, (1 - otPi (U : Matrix n n ℂ)) z z' ∂μ := by
    intro z z'
    simp only [Matrix.sub_apply]
    rw [integral_sub (integrable_const (μ := μ) ((1 : Matrix (n × n) (n × n) ℂ) z z'))
      (hint z z'), integral_const, probReal_univ, one_smul, otMix_cross_apply hA]
  have hint' : ∀ z z' : n × n, Integrable (fun U : Matrix.unitaryGroup n ℂ =>
      (1 - otPi (U : Matrix n n ℂ)) z z') μ := by
    intro z z'
    simp only [Matrix.sub_apply]
    exact (integrable_const ((1 : Matrix (n × n) (n × n) ℂ) z z')).sub' (hint z z')
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
    rw [omc_quad_integral (fun U : Matrix.unitaryGroup n ℂ => otPi (U : Matrix n n ℂ)) _
      (otMix_cross_apply hA) hint x]
    exact omc_integral_nonneg fun U =>
      (omc_proj_psd (otPi_props U).1 (otPi_props U).2.1).1.dotProduct_mulVec_nonneg x
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one (n := n × n) (α := ℂ)).sub hherm) fun x => ?_
    rw [omc_quad_integral (fun U : Matrix.unitaryGroup n ℂ => 1 - otPi (U : Matrix n n ℂ)) _
      hentry hint' x]
    exact omc_integral_nonneg fun U =>
      (omc_proj_psd (otPi_props U).1 (otPi_props U).2.1).2.dotProduct_mulVec_nonneg x
  · intro z z'
    rw [otMix_cross_apply hA, otMix_cross_apply hA]
    exact integral_congr_ae (ae_of_all _ fun U => (otPi_props U).2.2 z z')

/-- `Re Tr(X_A X_B) = d (1 - S(A,B))`: both sides are double averages, and
`Re Tr(Π_U Π_V) = d (1 - MED²(U,V))` (`otPi_trace_mul`). -/
theorem otMix_cross_trace [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) :
    (trace (otCross A * otCross B)).re = (Fintype.card n : ℝ) * (1 - visibility A B) := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcont : ∀ z z' : n × n, Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      otPi (U : Matrix n n ℂ) z z') := omc_pi_continuous
  -- `U ↦ Tr(Π_U X_B)` is continuous
  have hhc : Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      trace (otPi (U : Matrix n n ℂ) * otCross B)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hcont i j).mul continuous_const
  -- `Tr(X_A X_B) = ∫ Tr(Π_U X_B) dμA(U)`
  have h1 : trace (otCross A * otCross B) =
      ∫ U, trace (otPi (U : Matrix n n ℂ) * otCross B) ∂μA :=
    (omc_trace_integral (fun U : Matrix.unitaryGroup n ℂ => otPi (U : Matrix n n ℂ)) _
      (otMix_cross_apply hA) (fun z z' => omc_integrable (hcont z z')) (otCross B)).2
  -- `∫ MED²(U,V) dμB(V) = 1 - Re Tr(Π_U X_B) / d`
  have h2 : ∀ U : Matrix.unitaryGroup n ℂ,
      ∫ V, med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) ∂μB =
        1 - (trace (otPi (U : Matrix n n ℂ) * otCross B)).re / (Fintype.card n : ℝ) := by
    intro U
    have e1 : trace (otPi (U : Matrix n n ℂ) * otCross B) =
        ∫ V, trace (otPi (U : Matrix n n ℂ) * otPi (V : Matrix n n ℂ)) ∂μB :=
      (omc_trace_integral (fun V : Matrix.unitaryGroup n ℂ => otPi (V : Matrix n n ℂ)) _
        (otMix_cross_apply hB) (fun z z' => omc_integrable (hcont z z'))
        (otPi (U : Matrix n n ℂ))).1
    have hc2 : Continuous (fun V : Matrix.unitaryGroup n ℂ =>
        trace (otPi (U : Matrix n n ℂ) * otPi (V : Matrix n n ℂ))) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hcont j i)
    have hmed0 := (otMed2_continuous (n := n)).comp
      (Continuous.prodMk_right (Y := Matrix.unitaryGroup n ℂ) U)
    have hmed : Continuous (fun V : Matrix.unitaryGroup n ℂ =>
        med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ)) := hmed0
    have hre := integral_re (omc_integrable (μ := μB) hc2)
    simp only [RCLike.re_to_complex] at hre
    have e2 : ∫ V, (trace (otPi (U : Matrix n n ℂ) * otPi (V : Matrix n n ℂ))).re ∂μB =
        ∫ V, (Fintype.card n : ℝ) *
          (1 - med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ)) ∂μB :=
      integral_congr_ae (ae_of_all _ fun V => otPi_trace_mul _ _)
    rw [e1, ← hre, e2, integral_const_mul,
      integral_sub (integrable_const (μ := μB) (1 : ℝ)) (omc_integrable hmed),
      integral_const, probReal_univ, one_smul, mul_div_cancel_left₀ _ hd, sub_sub_cancel]
  have hreint : Integrable (fun U : Matrix.unitaryGroup n ℂ =>
      (trace (otPi (U : Matrix n n ℂ) * otCross B)).re / (Fintype.card n : ℝ)) μA :=
    omc_integrable ((Complex.continuous_re.comp hhc).div_const _)
  have hvis : visibility A B =
      1 - (∫ U, (trace (otPi (U : Matrix n n ℂ) * otCross B)).re ∂μA) /
        (Fintype.card n : ℝ) := by
    rw [otMix_visibility hA hB]
    simp only [h2]
    rw [integral_sub (integrable_const (μ := μA) (1 : ℝ)) hreint, integral_const, probReal_univ,
      one_smul, integral_div]
  have hre := integral_re (omc_integrable (μ := μA) hhc)
  simp only [RCLike.re_to_complex] at hre
  rw [h1, ← hre, hvis, sub_sub_cancel, mul_div_cancel₀ _ hd]

/-- `S(C,C) ≥ S(A,B)/2` for `C = (A+B)/2`: by bilinearity
`S(C,C) = (S(A,A) + S(A,B) + S(B,A) + S(B,B))/4`, and for mixtures `S ≥ 0`,
`S(B,A) = S(A,B)`. -/
theorem otMix_half_vis [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) :
    visibility A B / 2 ≤ visibility ((1 / 2 : ℂ) • (A + B)) ((1 / 2 : ℂ) • (A + B)) := by
  have hC : (1 / 2 : ℂ) • (A + B) = (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B := by
    refine LinearMap.ext fun X => ?_
    ext i j
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  obtain ⟨hAA, -⟩ := otMix_visibility_nonneg_comm hA hA
  obtain ⟨hBB, -⟩ := otMix_visibility_nonneg_comm hB hB
  obtain ⟨-, hBA⟩ := otMix_visibility_nonneg_comm hA hB
  rw [hC, visibility_convex_left, visibility_convex_right, visibility_convex_right, ← hBA]
  linarith

end

end OrdTest
end Indefinite
