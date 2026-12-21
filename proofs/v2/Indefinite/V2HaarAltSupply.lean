import Indefinite.LAppSupply

/-!
For the sampled inverse on both lists, the budget is a bound averaged over
records. We may take that average in the ordinary protocol by integrating the
counter history against Gaussian supply vectors. This identity works for an
arbitrary fixed family of linear coefficient maps on all counter sectors.
-/

set_option autoImplicit false
namespace Indefinite.LApp.Sampled
open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker
noncomputable section

variable {c : Type} [Fintype c] [DecidableEq c] [Nonempty c] {m : ℕ} {Ω : Type*} [Fintype Ω]

private theorem sum_normSq_tpVec_local {c : Type} [Fintype c] [DecidableEq c]
    (v : c × c → ℂ) (k : ℕ) :
    ∑ w : QIT.TensorPower (c × c) k, ‖tpVec v k w‖ ^ 2 = (∑ x, ‖v x‖ ^ 2) ^ k := by
  rw [← Equiv.sum_comp (QIT.tensorPowerEquiv (a := c × c) k).symm]
  have h : ∀ f : Fin k → c × c,
      ‖tpVec v k ((QIT.tensorPowerEquiv (a := c × c) k).symm f)‖ ^ 2 = ∏ t, ‖v (f t)‖ ^ 2 := by
    intro f
    simp only [tpVec_apply, Equiv.apply_symm_apply, norm_prod, Finset.prod_pow]
  simp_rw [h]
  rw [← Fintype.prod_sum fun (_ : Fin k) x => ‖v x‖ ^ 2, Finset.prod_const, Finset.card_fin]

omit [Fintype Ω] in
private theorem gaussRow_normSq_eq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Matrix Ω (TensorPowerProfile ι n) ℂ) (y : Ω) (g : ι → ℂ) :
    ‖(A *ᵥ gaussQ n g) y‖ ^ 2 = ‖gaussAmp n (star (A y)) g‖ ^ 2 := by
  have he : gaussAmp n (star (A y)) g = star ((A *ᵥ gaussQ n g) y) := by
    simp only [gaussAmp, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul]
  rw [he, norm_star]

theorem integrable_gaussMat_normSq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Matrix Ω (TensorPowerProfile ι n) ℂ) :
    Integrable (fun g => ∑ y, ‖(A *ᵥ gaussQ n g) y‖ ^ 2) (cgaussPi ι) := by
  simp_rw [gaussRow_normSq_eq]
  exact integrable_finsetSum _ fun y _ => integrable_normSq_gaussAmp n (star (A y))

theorem integral_gaussMat_normSq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Matrix Ω (TensorPowerProfile ι n) ℂ) :
    ∫ g, ∑ y, ‖(A *ᵥ gaussQ n g) y‖ ^ 2 ∂cgaussPi ι = ∑ y, ∑ p, ‖A y p‖ ^ 2 := by
  simp_rw [gaussRow_normSq_eq]
  rw [integral_finsetSum _ fun y _ => integrable_normSq_gaussAmp n (star (A y))]
  simp only [integral_normSq_gaussAmp, Pi.star_apply, norm_star]

private theorem integral_tpVec_unitary (Z : Matrix Ω (QIT.TensorPower (c × c) (2 * m)) ℂ) :
    ∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
      ∂QIT.unitaryHaarMeasure (a := c) =
    ∑ y, ∑ p, ‖(Z * ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *
      supplySqrt (c := c) (2 * m)) y p‖ ^ 2 := by
  let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m)
  let B := Z * E
  let S := supplySqrt (c := c) (2 * m)
  have h3 : ∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) =
      ∑ y, ∑ p, ‖(B * S) y p‖ ^ 2 := by
    have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
        ((∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2 : ℝ) : ℂ) =
          star (supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
            ((Bᴴ * B) *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) := by
      intro U
      rw [← occupationEmbedding_mulVec_supplyVec (2 * m) (U : Matrix c c ℂ), Matrix.mulVec_mulVec]
      symm
      calc star (supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
              ((Bᴴ * B) *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ))
          = star (supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
              (Bᴴ *ᵥ (B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ))) := by
            rw [Matrix.mulVec_mulVec]
        _ = star (B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
              (B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = ((∑ y, ‖(B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) y‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
            exact Finset.sum_congr rfl fun y _ => by
              change conj _ * _ = _
              rw [Complex.conj_mul']
    have hceq : ((∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
          ∂QIT.unitaryHaarMeasure (a := c) : ℝ) : ℂ) =
        ((∑ y, ∑ p, ‖(B * S) y p‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ((∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
          ∂QIT.unitaryHaarMeasure (a := c) : ℝ) : ℂ) =
          ∫ U, ((∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2 : ℝ) : ℂ)
            ∂QIT.unitaryHaarMeasure (a := c) from integral_ofReal.symm]
      simp_rw [hpt]
      rw [← trace_mul_supplyState, ← supplySqrt_mul_self]
      have htr : (Bᴴ * B * (S * S)).trace = ((B * S)ᴴ * (B * S)).trace := by
        have hSH : Sᴴ = S := (supplySqrt_isHermitian (c := c) (2 * m)).eq
        calc (Bᴴ * B * (S * S)).trace
            = (S * (Bᴴ * B * S)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (Sᴴ * Bᴴ * (B * S)).trace := by rw [hSH]; simp only [Matrix.mul_assoc]
          _ = ((B * S)ᴴ * (B * S)).trace := by rw [Matrix.conjTranspose_mul B S]
      rw [htr, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
        Complex.ofReal_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
      change conj _ * _ = _
      rw [Complex.conj_mul']
    exact Complex.ofReal_injective hceq
  exact h3

omit [Nonempty c] [Fintype Ω] in
theorem continuous_supplyHistPart (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (k : Fin (m + 1)) (x : Ω) :
    Continuous fun U : Matrix c c ℂ => supplyHistPart L k U x := by
  have hp : Continuous (supplyPair (c := c)) :=
    continuous_pi fun z => continuous_const.mul ((continuous_apply z.1).comp (continuous_apply z.2))
  have htp : ∀ w : QIT.TensorPower (c × c) k,
      Continuous fun U : Matrix c c ℂ => tpVec (supplyPair U) k w := fun w =>
    continuous_finsetProd _ fun s _ => (continuous_apply _).comp hp
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (htp w)

theorem integrable_supplyHist (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup c ℂ => ∑ x, ‖supplyHist L (U : Matrix c c ℂ) x‖ ^ 2)
      (QIT.unitaryHaarMeasure (a := c)) := by
  simp_rw [supplyHist, Finset.sum_apply]
  exact (continuous_finsetSum _ fun x _ =>
    (continuous_finsetSum _ fun k _ => (continuous_supplyHistPart L k x).comp
      continuous_subtype_val).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem integrable_supplyIso (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ) :
    Integrable (fun g => ∑ y, ‖(supplyIso L *ᵥ
      (ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
        (supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g))) y‖ ^ 2)
        (cgaussPi (c × c)) := by
  simp_rw [Matrix.mulVec_mulVec]
  exact integrable_gaussMat_normSq _

/-- Gaussian averaging of a supply history equals Haar averaging of the ordinary history.
The degree sectors separate under scalar phases and the unused tensor factors have norm one. -/
theorem integral_supplyIso_eq_integral_supplyHist
    (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ) :
    ∫ g, ∑ y, ‖(supplyIso L *ᵥ
      (ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
        (supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g))) y‖ ^ 2 ∂cgaussPi (c × c) =
    ∫ U, ∑ x, ‖supplyHist L (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) := by
  simp_rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [integral_gaussMat_normSq, ← integral_tpVec_unitary]
  simp_rw [supplyHist, Finset.sum_apply]
  rw [integral_normSq_sum_homogeneous (supplyHistPart L)
    (fun k U ζ _ => supplyHistPart_smul L k ζ U) (continuous_supplyHistPart L)]
  have hsep :
      (∫ U, ∑ k, ∑ x, ‖supplyHistPart L k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c)) =
        ∑ k, ∫ U, ∑ x, ‖supplyHistPart L k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) :=
    integral_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun x _ =>
        ((continuous_supplyHistPart L k x).comp continuous_subtype_val).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [← hsep]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [supply_decomp L (U : Matrix c c ℂ), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, sum_normSq_tpVec_local, sum_normSq_supplyPair U.2,
    one_pow, mul_one]

end
end Indefinite.LApp.Sampled
