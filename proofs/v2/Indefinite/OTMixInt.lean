import Indefinite.OTCrossOp

/-!
# Proposition 13 blueprint: mixtures of measurements (integrals)

`OTMix μ A` says that `A` is the `μ`-average of the measurement channels `Δ_U`, entrywise.  This
is the main file's `IsMeasurementMixture A` with the measure made explicit (the main file cannot
be imported here).

Main facts:
* the visibility of two mixtures is the double average of `MED²` (`otMix_visibility`), hence it
  is nonnegative and symmetric;
* the half-sum of two mixtures is a mixture (`otMix_half`);
* mixtures are unital and trace preserving;
* `Δ_W` (Dirac measure) and `Λ` (Haar measure) are mixtures.

Integrability: every function below is continuous on the compact unitary group, so it is
integrable for a finite measure (`Continuous.integrable_of_hasCompactSupport` with
`HasCompactSupport.of_compactSpace`, as in `haar_average_dephasing`).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
namespace OrdTest

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `A` is the `μ`-average of the measurements `Δ_U` (entrywise Bochner integrals). -/
def OTMix (μ : Measure (Matrix.unitaryGroup n ℂ)) (A : MatrixMap n n) : Prop :=
  ∀ (X : Matrix n n ℂ) (a b : n), A X a b = ∫ U, dephasing (U : Matrix n n ℂ) X a b ∂μ

/-- The entries of `Δ_U X` are continuous in `U` (they are polynomials in the entries of `U` and
their conjugates). -/
theorem otDephasing_entry_continuous (X : Matrix n n ℂ) (a b : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) X a b) := by
  have hU : Continuous (fun U : Matrix.unitaryGroup n ℂ => (U : Matrix n n ℂ)) :=
    continuous_subtype_val
  have hP : ∀ i : n, Continuous
      (fun U : Matrix.unitaryGroup n ℂ => basisProjection (U : Matrix n n ℂ) i) := by
    intro i
    show Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      (U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ)
    exact (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
  have hD : Continuous (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) X) := by
    show Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      ∑ i, basisProjection (U : Matrix n n ℂ) i * X * (basisProjection (U : Matrix n n ℂ) i)ᴴ)
    exact continuous_finsetSum _ fun i _ =>
      ((hP i).matrix_mul continuous_const).matrix_mul (hP i).matrix_conjTranspose
  exact hD.matrix_elem a b

/-- `MED²(U,V)` is jointly continuous. -/
theorem otMed2_continuous :
    Continuous (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
      med2 (UV.1 : Matrix n n ℂ) (UV.2 : Matrix n n ℂ)) := by
  have h1 : Continuous (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
      (UV.1 : Matrix n n ℂ)) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
      (UV.2 : Matrix n n ℂ)) := continuous_subtype_val.comp continuous_snd
  have hM : Continuous (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
      (UV.1 : Matrix n n ℂ)ᴴ * (UV.2 : Matrix n n ℂ)) := h1.matrix_conjTranspose.matrix_mul h2
  have hE : ∀ i j : n, Continuous (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
      Complex.normSq (((UV.1 : Matrix n n ℂ)ᴴ * (UV.2 : Matrix n n ℂ)) i j) ^ 2) := fun i j =>
    (Complex.continuous_normSq.comp (hM.matrix_elem i j)).pow 2
  show Continuous (fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
    1 - (∑ i, ∑ j, Complex.normSq (((UV.1 : Matrix n n ℂ)ᴴ * (UV.2 : Matrix n n ℂ)) i j) ^ 2) /
      (Fintype.card n : ℝ))
  exact continuous_const.sub ((continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => hE i j).div_const _)

/-- `Δ_W` is a mixture (Dirac measure at `W`). -/
theorem otMix_dirac (W : Matrix.unitaryGroup n ℂ) :
    OTMix (Measure.dirac W) (dephasing (W : Matrix n n ℂ)) := by
  intro X a b
  exact (integral_dirac' (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) X a b)
    W (otDephasing_entry_continuous X a b).stronglyMeasurable).symm

/-- `Λ` is a mixture (Haar measure), by eq. (validation-pair) `haar_average_dephasing`. -/
theorem otMix_haar [Nontrivial n] :
    OTMix (unitaryHaarMeasure (a := n)) (twirledDephasing (n := n)) := by
  intro X a b
  exact (haar_average_dephasing X a b).symm

/-- A continuous function on the (compact) unitary group is integrable for a finite measure. -/
private theorem omi_integrable [Nonempty n] {μ : Measure (Matrix.unitaryGroup n ℂ)}
    [IsFiniteMeasure μ] {E : Type} [NormedAddCommGroup E]
    {f : Matrix.unitaryGroup n ℂ → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The half-sum `(A + B)/2` of two mixtures is the mixture for `(μA + μB)/2`. -/
theorem otMix_half [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) :
    IsProbabilityMeasure ((1 / 2 : ENNReal) • μA + (1 / 2 : ENNReal) • μB) ∧
      OTMix ((1 / 2 : ENNReal) • μA + (1 / 2 : ENNReal) • μB) ((1 / 2 : ℂ) • (A + B)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.add_halves]
  · intro X a b
    have hc : (1 / 2 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero
    have hiA : Integrable
        (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) X a b) μA :=
      omi_integrable (otDephasing_entry_continuous X a b)
    have hiB : Integrable
        (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) X a b) μB :=
      omi_integrable (otDephasing_entry_continuous X a b)
    have h2 : (1 / 2 : ENNReal).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [integral_add_measure (hiA.smul_measure hc) (hiB.smul_measure hc), integral_smul_measure,
      integral_smul_measure, ← hA X a b, ← hB X a b, h2]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Complex.real_smul]
    push_cast
    ring

/-- `Δ_U(1) = Σ_i P_i = 1` for a unitary `U`. -/
private theorem omi_dephasing_one (U : Matrix.unitaryGroup n ℂ) :
    dephasing (U : Matrix n n ℂ) 1 = 1 := by
  have hl : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := U.2.1
  have hr : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := U.2.2
  show ∑ i, basisProjection (U : Matrix n n ℂ) i * 1 * (basisProjection (U : Matrix n n ℂ) i)ᴴ = 1
  simpa only [Matrix.mul_one, basisProjection_hermitian, basisProjection_mul _ hl, if_pos rfl]
    using basisProjection_complete _ hr

/-- A mixture of measurements is unital and trace preserving. -/
theorem otMix_unital_tp [Nonempty n] {μ : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μ] {A : MatrixMap n n} (hA : OTMix μ A) :
    A 1 = 1 ∧ MatrixMap.IsTracePreserving A := by
  refine ⟨?_, ?_⟩
  · ext a b
    rw [hA 1 a b]
    simp only [omi_dephasing_one, integral_const, probReal_univ, one_smul]
  · intro X
    have h2 : ∀ U : Matrix.unitaryGroup n ℂ, ∑ a, dephasing (U : Matrix n n ℂ) X a a = X.trace :=
      fun U => dephasing_isTracePreserving U X
    calc (A X).trace = ∑ a, A X a a := rfl
      _ = ∑ a, ∫ U, dephasing (U : Matrix n n ℂ) X a a ∂μ :=
          Finset.sum_congr rfl fun a _ => hA X a a
      _ = ∫ U, ∑ a, dephasing (U : Matrix n n ℂ) X a a ∂μ :=
          (integral_finsetSum _ fun a _ => omi_integrable (otDephasing_entry_continuous X a a)).symm
      _ = ∫ _U, X.trace ∂μ := by simp only [h2]
      _ = X.trace := by simp only [integral_const, probReal_univ, one_smul]

/-- One average of `1 - Re(Σ_k F_k)/D` for continuous `F_k`. -/
private theorem omi_one {κ : Type} [Fintype κ] [Nonempty n]
    {μ : Measure (Matrix.unitaryGroup n ℂ)} [IsProbabilityMeasure μ]
    (F : κ → Matrix.unitaryGroup n ℂ → ℂ) (hF : ∀ k, Continuous (F k)) (D : ℝ) :
    ∫ x, (1 - (∑ k, F k x).re / D) ∂μ = 1 - (∑ k, ∫ x, F k x ∂μ).re / D := by
  have hS : Continuous (fun x => ∑ k, F k x) := continuous_finsetSum _ fun k _ => hF k
  have hre : Integrable (fun x => (∑ k, F k x).re / D) μ :=
    omi_integrable ((Complex.continuous_re.comp hS).div_const D)
  have h1 : ∫ x, (1 - (∑ k, F k x).re / D) ∂μ =
      ∫ _x, (1 : ℝ) ∂μ - ∫ x, (∑ k, F k x).re / D ∂μ :=
    integral_sub (integrable_const 1) hre
  have h2 : ∫ x, (∑ k, F k x).re / D ∂μ = (∫ x, (∑ k, F k x).re ∂μ) / D :=
    integral_div D _
  have h3 : ∫ x, (∑ k, F k x).re ∂μ = (∫ x, ∑ k, F k x ∂μ).re :=
    integral_re (omi_integrable hS)
  have h4 : ∫ x, ∑ k, F k x ∂μ = ∑ k, ∫ x, F k x ∂μ :=
    integral_finsetSum _ fun k _ => omi_integrable (hF k)
  rw [h1, h2, h3, h4]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Double average of `1 - Re(Σ_k f_k(x) g_k(y))/D`, inner variable `y`. -/
private theorem omi_two {κ : Type} [Fintype κ] [Nonempty n]
    {μ ν : Measure (Matrix.unitaryGroup n ℂ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : κ → Matrix.unitaryGroup n ℂ → ℂ) (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k)) (D : ℝ) :
    ∫ x, ∫ y, (1 - (∑ k, f k x * g k y).re / D) ∂ν ∂μ =
      1 - (∑ k, (∫ x, f k x ∂μ) * ∫ y, g k y ∂ν).re / D := by
  have hin : ∀ x, ∫ y, (1 - (∑ k, f k x * g k y).re / D) ∂ν =
      1 - (∑ k, f k x * ∫ y, g k y ∂ν).re / D := by
    intro x
    refine (omi_one (μ := ν) (fun k y => f k x * g k y)
      (fun k => continuous_const.mul (hg k)) D).trans ?_
    simp only [integral_const_mul]
  simp only [hin]
  refine (omi_one (μ := μ) (fun k x => f k x * ∫ y, g k y ∂ν)
    (fun k => (hf k).mul continuous_const) D).trans ?_
  simp only [integral_mul_const]

/-- Double average of `1 - Re(Σ_k f_k(x) g_k(y))/D`, inner variable `x`. -/
private theorem omi_two_swap {κ : Type} [Fintype κ] [Nonempty n]
    {μ ν : Measure (Matrix.unitaryGroup n ℂ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : κ → Matrix.unitaryGroup n ℂ → ℂ) (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k)) (D : ℝ) :
    ∫ y, ∫ x, (1 - (∑ k, f k x * g k y).re / D) ∂μ ∂ν =
      1 - (∑ k, (∫ x, f k x ∂μ) * ∫ y, g k y ∂ν).re / D := by
  have hin : ∀ y, ∫ x, (1 - (∑ k, f k x * g k y).re / D) ∂μ =
      1 - (∑ k, (∫ x, f k x ∂μ) * g k y).re / D := by
    intro y
    refine (omi_one (μ := μ) (fun k x => f k x * g k y)
      (fun k => (hf k).mul continuous_const) D).trans ?_
    simp only [integral_mul_const]
  simp only [hin]
  refine (omi_one (μ := ν) (fun k y => (∫ x, f k x ∂μ) * g k y)
    (fun k => continuous_const.mul (hg k)) D).trans ?_
  simp only [integral_const_mul]

/-- The sum defining `visibility`, indexed by `k = (a, b, c, e)`. -/
private theorem omi_visibility_eq (Φ Ψ : MatrixMap n n) :
    visibility Φ Ψ = 1 - (∑ k : n × n × n × n,
      Φ (Matrix.single k.2.2.1 k.2.2.2 1) k.2.1 k.1 *
        Ψ (Matrix.single k.2.1 k.2.2.1 1) k.1 k.2.2.2).re / (Fintype.card n : ℝ) := by
  unfold visibility
  simp only [Fintype.sum_prod_type]

/-- `MED²(U,V) = S(Δ_U, Δ_V)` written as a separable sum. -/
private theorem omi_med2_eq [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) = 1 - (∑ k : n × n × n × n,
      dephasing (U : Matrix n n ℂ) (Matrix.single k.2.2.1 k.2.2.2 1) k.2.1 k.1 *
        dephasing (V : Matrix n n ℂ) (Matrix.single k.2.1 k.2.2.1 1) k.1 k.2.2.2).re /
          (Fintype.card n : ℝ) := by
  rw [← visibility_dephasing_dephasing U V, omi_visibility_eq]

/-- The visibility of two mixtures through the averaged entries. -/
private theorem omi_vis_mix {μA μB : Measure (Matrix.unitaryGroup n ℂ)} {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) :
    visibility A B = 1 - (∑ k : n × n × n × n,
      (∫ U, dephasing (U : Matrix n n ℂ) (Matrix.single k.2.2.1 k.2.2.2 1) k.2.1 k.1 ∂μA) *
        ∫ V, dephasing (V : Matrix n n ℂ) (Matrix.single k.2.1 k.2.2.1 1) k.1 k.2.2.2 ∂μB).re /
          (Fintype.card n : ℝ) := by
  have hA' : ∀ (X : Matrix n n ℂ) (a b : n),
      A X a b = ∫ U, dephasing (U : Matrix n n ℂ) X a b ∂μA := hA
  have hB' : ∀ (X : Matrix n n ℂ) (a b : n),
      B X a b = ∫ U, dephasing (U : Matrix n n ℂ) X a b ∂μB := hB
  rw [omi_visibility_eq]
  simp only [hA', hB']

/-- The visibility of two mixtures is the double average of `MED²`:
`S(A,B) = ∫∫ MED²(U,V) dμ_B(V) dμ_A(U)`.  (The sum defining `visibility` is bilinear in the two
maps, each entry is an integral, and `S(Δ_U, Δ_V) = MED²(U,V)` by
`visibility_dephasing_dephasing`.) -/
theorem otMix_visibility [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) :
    visibility A B = ∫ U, ∫ V, med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) ∂μB ∂μA := by
  rw [omi_vis_mix hA hB]
  simp only [omi_med2_eq]
  exact (omi_two (μ := μA) (ν := μB)
    (fun (k : n × n × n × n) (U : Matrix.unitaryGroup n ℂ) =>
      dephasing (U : Matrix n n ℂ) (Matrix.single k.2.2.1 k.2.2.2 1) k.2.1 k.1)
    (fun (k : n × n × n × n) (V : Matrix.unitaryGroup n ℂ) =>
      dephasing (V : Matrix n n ℂ) (Matrix.single k.2.1 k.2.2.1 1) k.1 k.2.2.2)
    (fun _ => otDephasing_entry_continuous _ _ _) (fun _ => otDephasing_entry_continuous _ _ _)
    (Fintype.card n : ℝ)).symm

/-- For mixtures, `S(A,B) ≥ 0` and `S(A,B) = S(B,A)` (from `otMix_visibility`, `MED² ≥ 0`,
`MED²` symmetric, and Fubini on the compact product). -/
theorem otMix_visibility_nonneg_comm [Nonempty n] {μA μB : Measure (Matrix.unitaryGroup n ℂ)}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] {A B : MatrixMap n n}
    (hA : OTMix μA A) (hB : OTMix μB B) :
    0 ≤ visibility A B ∧ visibility A B = visibility B A := by
  refine ⟨?_, ?_⟩
  · rw [otMix_visibility hA hB]
    exact integral_nonneg fun U => integral_nonneg fun V => otMed2_nonneg U V
  · have hsw : ∀ U V : Matrix.unitaryGroup n ℂ, med2 (U : Matrix n n ℂ) (V : Matrix n n ℂ) =
        1 - (∑ k : n × n × n × n,
          dephasing (V : Matrix n n ℂ) (Matrix.single k.2.2.1 k.2.2.2 1) k.2.1 k.1 *
            dephasing (U : Matrix n n ℂ) (Matrix.single k.2.1 k.2.2.1 1) k.1 k.2.2.2).re /
              (Fintype.card n : ℝ) := fun U V => by
      rw [otMed2_comm, omi_med2_eq]
    rw [otMix_visibility hB hA, omi_vis_mix hA hB]
    simp only [hsw]
    exact (omi_two_swap (μ := μA) (ν := μB)
      (fun (k : n × n × n × n) (U : Matrix.unitaryGroup n ℂ) =>
        dephasing (U : Matrix n n ℂ) (Matrix.single k.2.2.1 k.2.2.2 1) k.2.1 k.1)
      (fun (k : n × n × n × n) (V : Matrix.unitaryGroup n ℂ) =>
        dephasing (V : Matrix n n ℂ) (Matrix.single k.2.1 k.2.2.1 1) k.1 k.2.2.2)
      (fun _ => otDephasing_entry_continuous _ _ _) (fun _ => otDephasing_entry_continuous _ _ _)
      (Fintype.card n : ℝ)).symm

end

end OrdTest
end Indefinite
