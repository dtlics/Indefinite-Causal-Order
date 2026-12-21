import Indefinite.V2HaarLift
import Indefinite.V2HaarRotMix
import Indefinite.V2HaarCompressCook

/-!
# Continuous Haar measurements and classical shadows

The reference measure is the law of one column of a Haar unitary. A state ρ
weights this law by n ⟨g,ρg⟩. The resulting measurement is normalized and the
recorded shadow has mean ρ. At a conjugated output the mean is ρᵀ. The Kraus
operator used by the joint experiment has exactly this POVM density.
-/

set_option autoImplicit false

open MeasureTheory Matrix QIT
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Indefinite.LApp.Haar

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i₀ : ι)

/-- A single-observation identity valid for every design also holds under the
continuous reference law. Average the identity over rotations of one design. -/
theorem integral_unitLaw_eq_of_design {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : (ι → ℂ) → E} {z : E}
    (hf : Continuous f)
    (h : ∀ D : Design ι, ∑ j, D.w j • f (D.g j) = z) :
    (∫ g, f g ∂unitLaw i₀) = z := by
  let D := Design.std ι
  let F (j : Fin D.K) (U : LC.U ι) := f ((U : CMatrix ι) *ᵥ D.g j)
  have hi (j) : Integrable (F j) (LC.haar ι) := by
    apply LC.integrable_compact_of_continuous
    exact hf.comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have he (j) : (∫ U, F j U ∂LC.haar ι) = ∫ g, f g ∂unitLaw i₀ := by
    have hp := measurePreserving_mulVec i₀ (D.g_unit j)
    rw [← hp.map_eq]
    exact (integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable).symm
  calc
    _ = ∑ j, D.w j • (∫ g, f g ∂unitLaw i₀) := by
      rw [← Finset.sum_smul, D.sum_w, one_smul]
    _ = ∑ j, ∫ U, D.w j • F j U ∂LC.haar ι := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul, he]
    _ = ∫ U, (∑ j, D.w j • F j U) ∂LC.haar ι :=
      (integral_finsetSum _ fun j _ => (hi j).smul (D.w j)).symm
    _ = ∫ _ : LC.U ι, z ∂LC.haar ι := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      let D' : Design ι :=
        { K := D.K
          w := D.w
          g := fun j => (U : CMatrix ι) *ᵥ D.g j
          w_nonneg := D.w_nonneg
          g_unit := fun j => LAppDesignAux.unit_mulVec U (D.g_unit j)
          third_moment := D.third_moment_rot U }
      exact h D'
    _ = z := by simp

/-- The POVM density n |g⟩⟨g| against the Haar unit-vector law. -/
def effect (g : ι → ℂ) : CMatrix ι :=
  (Fintype.card ι : ℂ) • vecMulVec g (star g)

/-- The outcome density at input ρ, extended linearly to arbitrary matrices. -/
def born (ρ : CMatrix ι) (g : ι → ℂ) : ℂ :=
  (Fintype.card ι : ℂ) * (star g ⬝ᵥ (ρ *ᵥ g))

omit [Nonempty ι] [DecidableEq ι] in
theorem effect_posSemidef (g : ι → ℂ) : (effect g).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star g).smul (Nat.cast_nonneg _)

omit [Nonempty ι] [DecidableEq ι] in
theorem trace_effect_mul (ρ : CMatrix ι) (g : ι → ℂ) :
    (effect g * ρ).trace = born ρ g := by
  rw [effect, born, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, smul_eq_mul]

omit [Nonempty ι] [DecidableEq ι] in
theorem born_nonneg {ρ : CMatrix ι} (hρ : ρ.PosSemidef) (g : ι → ℂ) :
    0 ≤ born ρ g :=
  mul_nonneg (Nat.cast_nonneg _) (hρ.dotProduct_mulVec_nonneg g)

omit [Nonempty ι] [DecidableEq ι] in
theorem continuous_born (ρ : CMatrix ι) : Continuous (born ρ) :=
  continuous_const.mul (continuous_id.star.dotProduct (continuous_const.matrix_mulVec continuous_id))

omit [Nonempty ι] in
theorem shadow_continuous : Continuous (shadow : (ι → ℂ) → CMatrix ι) :=
  ((continuous_id.matrix_vecMulVec continuous_id.star).const_smul _).sub continuous_const

/-- Completeness of the continuous Haar POVM. -/
theorem integral_effect :
    (∫ g, effect g ∂unitLaw i₀) = (1 : CMatrix ι) := by
  refine integral_unitLaw_eq_of_design i₀
    ((continuous_id.matrix_vecMulVec continuous_id.star).const_smul _) ?_
  intro D
  refine Eq.trans ?_ D.povm_sum
  refine Finset.sum_congr rfl fun j _ => ?_
  change (D.w j : ℂ) • effect (D.g j) = _
  rw [effect, Design.povm, smul_smul, mul_comm]

/-- Total mass of the outcome law, also for a subnormalized state. -/
theorem integral_born (ρ : CMatrix ι) :
    (∫ g, born ρ g ∂unitLaw i₀) = ρ.trace := by
  refine integral_unitLaw_eq_of_design i₀ (continuous_born ρ) ?_
  intro D
  refine Eq.trans ?_ (D.sum_prob ρ)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul, born]
  ring

/-- The ordinary recorded estimator is unbiased. -/
theorem integral_born_shadow (ρ : CMatrix ι) :
    (∫ g, born ρ g • shadow g ∂unitLaw i₀) = ρ := by
  refine integral_unitLaw_eq_of_design i₀ ((continuous_born ρ).smul shadow_continuous) ?_
  intro D
  refine Eq.trans ?_ (D.shadow_mean ρ)
  refine Finset.sum_congr rfl fun j _ => ?_
  change (D.w j : ℂ) • (born ρ (D.g j) • shadow (D.g j)) = _
  rw [smul_smul, born, ← mul_assoc, mul_comm (D.w j : ℂ)]

/-- At a B output the Bell test uses the conjugated estimator. -/
theorem integral_born_shadow_conj (ρ : CMatrix ι) :
    (∫ g, born ρ g • shadow (star g) ∂unitLaw i₀) = ρᵀ := by
  refine integral_unitLaw_eq_of_design i₀
    ((continuous_born ρ).smul (shadow_continuous.comp continuous_id.star)) ?_
  intro D
  refine Eq.trans ?_ (D.shadow_mean_conj ρ)
  refine Finset.sum_congr rfl fun j _ => ?_
  change (D.w j : ℂ) • (born ρ (D.g j) • shadow (star (D.g j))) = _
  rw [smul_smul, born, ← mul_assoc, mul_comm (D.w j : ℂ)]

section Instrument

variable {k : ℕ}

/-- Each measured wire of the sampling instrument realizes the stated effect. -/
theorem dirK_adjoint_mul {g : TC.Dat k → ℂ} (hg : star g ⬝ᵥ g = 1) :
    (dirK g)ᴴ * dirK g = effect g := by
  rw [dirK, effect, Matrix.conjTranspose_smul,
    LAppDesignAux.vecMulVec_self_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    LAppDesignAux.vecMulVec_self_mul_self hg, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The actual continuous one-wire instrument preserves total probability. -/
theorem integral_dirK_adjoint_mul (i : TC.Dat k) :
    (∫ g, (dirK g)ᴴ * dirK g ∂unitLaw i) = 1 := by
  refine Eq.trans ?_ (integral_effect i)
  exact integral_congr_ae ((ae_unitLaw i).mono fun _ hg => dirK_adjoint_mul hg)

end Instrument

end

end Indefinite.LApp.Haar
