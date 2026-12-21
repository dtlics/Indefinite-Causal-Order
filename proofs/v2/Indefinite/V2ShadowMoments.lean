import Indefinite.LAppDesign

/-!
# The Haar and finite shadow moments used in the weighted tests

The sampling appendix uses a Haar measurement on one register of dimension n.
Write its outcome as Ue for any fixed unit vector e and a Haar unitary U.
For subnormalized input ρ the outcome density is n ⟨Ue, ρ Ue⟩. The equations
below compare this prescription with the finite weighted design used in
the protocol. They concern moments of one outcome. No equality between
continuous and discrete probability laws is assumed.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator
open Matrix QIT MeasureTheory

namespace Indefinite.LApp.Design
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (D : Design ι) {e : ι → ℂ}

private theorem cubature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (he : star e ⬝ᵥ e = 1)
    (L : CMatrix (QIT.TensorPower ι 3) →L[ℝ] E) (f : (ι → ℂ) → E)
    (hf : ∀ g : ι → ℂ, star g ⬝ᵥ g = 1 →
      L (tpow (vecMulVec g (star g)) 3) = f g) :
    ∑ k, D.w k • f (D.g k) =
      ∫ U : Matrix.unitaryGroup ι ℂ, f ((U : CMatrix ι) *ᵥ e)
        ∂unitaryHaarMeasure (a := ι) := by
  let P := tpow (vecMulVec e (star e)) 3
  have h3 : ∑ k, D.w k • tpow (vecMulVec (D.g k) (star (D.g k))) 3 =
      unitaryTwirl 3 P := by
    dsimp only [P]
    rw [haar_tpow_proj he 3, show 3 + Fintype.card ι - 1 = Fintype.card ι + 2 by omega]
    exact D.third_moment
  calc
    _ = L (∑ k, D.w k • tpow (vecMulVec (D.g k) (star (D.g k))) 3) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hf _ (D.g_unit k)]
    _ = L (unitaryTwirl 3 P) := congrArg L h3
    _ = ∫ U : Matrix.unitaryGroup ι ℂ, L (unitaryTwirlIntegrand 3 P U)
            ∂unitaryHaarMeasure (a := ι) :=
      (L.integral_comp_comm (unitaryTwirl_integrand_integrable 3 P)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun U => ?_
      dsimp only [P]
      rw [LAppDesignAux.integrand_eq, hf _ (LAppDesignAux.unit_mulVec U he)]

private def traceTriple (A B C : CMatrix ι) : CMatrix (QIT.TensorPower ι 3) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * LAppDesignAux.K3 A B C).trace
      map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X => by
        change ((r • X) * LAppDesignAux.K3 A B C).trace =
          r • (X * LAppDesignAux.K3 A B C).trace
        rw [Matrix.smul_mul, Matrix.trace_smul] }

omit [Nonempty ι] in
private theorem traceTriple_apply (A B C : CMatrix ι) (g : ι → ℂ) :
    traceTriple A B C (tpow (vecMulVec g (star g)) 3) =
      (star g ⬝ᵥ (A *ᵥ g)) * (star g ⬝ᵥ (B *ᵥ g)) * (star g ⬝ᵥ (C *ᵥ g)) := by
  change (tpow (vecMulVec g (star g)) 3 * LAppDesignAux.K3 A B C).trace = _
  rw [LAppDesignAux.trace_tpow3_mul_K3, LAppDesignAux.quad_eq_trace g A,
    LAppDesignAux.quad_eq_trace g B, LAppDesignAux.quad_eq_trace g C]

/-- Any three quadratic forms have the same joint moment for the design and Haar.
Choosing one or two identity matrices gives the lower moments. -/
theorem moment3_eq_haar (he : star e ⬝ᵥ e = 1) (A B C : CMatrix ι) :
    ∑ k, (D.w k : ℂ) * ((star (D.g k) ⬝ᵥ (A *ᵥ D.g k)) *
      (star (D.g k) ⬝ᵥ (B *ᵥ D.g k)) * (star (D.g k) ⬝ᵥ (C *ᵥ D.g k))) =
      ∫ U : Matrix.unitaryGroup ι ℂ,
        (let g := (U : CMatrix ι) *ᵥ e
         (star g ⬝ᵥ (A *ᵥ g)) * (star g ⬝ᵥ (B *ᵥ g)) * (star g ⬝ᵥ (C *ᵥ g)))
        ∂unitaryHaarMeasure (a := ι) :=
  D.cubature he ((traceTriple A B C).restrictScalars ℝ)
    (fun g => (star g ⬝ᵥ (A *ᵥ g)) * (star g ⬝ᵥ (B *ᵥ g)) * (star g ⬝ᵥ (C *ᵥ g)))
    (fun g _ => traceTriple_apply A B C g)

/-- The quartic overlap integral in the sampling appendix, for a unit test direction. -/
theorem quartic_moment_haar (he : star e ⬝ᵥ e = 1) (ρ : CMatrix ι) {z : ι → ℂ}
    (hz : star z ⬝ᵥ z = 1) :
    (∫ U : Matrix.unitaryGroup ι ℂ,
       (let g := (U : CMatrix ι) *ᵥ e
        (Fintype.card ι : ℂ) * (star g ⬝ᵥ (ρ *ᵥ g)) *
          ((star z ⬝ᵥ g) * (star g ⬝ᵥ z)) ^ 2)
       ∂unitaryHaarMeasure (a := ι)) =
      (2 * ρ.trace + 4 * (star z ⬝ᵥ (ρ *ᵥ z))) /
        (((Fintype.card ι : ℂ) + 1) * ((Fintype.card ι : ℂ) + 2)) := by
  let D := Design.std ι
  have h := D.cubature he
    (((Fintype.card ι : ℂ) •
      traceTriple ρ (vecMulVec z (star z)) (vecMulVec z (star z))).restrictScalars ℝ)
    (fun g => (Fintype.card ι : ℂ) * (star g ⬝ᵥ (ρ *ᵥ g)) *
      ((star z ⬝ᵥ g) * (star g ⬝ᵥ z)) ^ 2) (by
      intro g _
      change (Fintype.card ι : ℂ) * traceTriple ρ (vecMulVec z (star z))
        (vecMulVec z (star z)) (tpow (vecMulVec g (star g)) 3) = _
      rw [traceTriple_apply, LAppDesignAux.quad_proj]
      ring)
  rw [← h]
  have hq := D.quartic_moment ρ z
  rw [hz, one_pow, mul_one, mul_one] at hq
  refine Eq.trans ?_ hq
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul]
  ring

private def directionObservable (y : ι → ℂ) : CMatrix ι :=
  ((Fintype.card ι : ℂ) + 1) • vecMulVec y (star y) - (star y ⬝ᵥ y) • (1 : CMatrix ι)

omit [Nonempty ι] in
private theorem directionObservable_apply (y g : ι → ℂ) (hg : star g ⬝ᵥ g = 1) :
    star g ⬝ᵥ (directionObservable y *ᵥ g) = star y ⬝ᵥ (shadow g *ᵥ y) := by
  simp only [directionObservable, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, LAppDesignAux.quad_proj, hg, mul_one, shadow_quad]

/-- The actual finite shadow estimator and the Haar POVM have equal directional
means, including the Born density for the pre-measurement state. -/
theorem shadow_mean_eq_haar (he : star e ⬝ᵥ e = 1) (ρ : CMatrix ι) (y : ι → ℂ) :
    ∑ k, ((Fintype.card ι : ℝ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)).re) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)).re =
      ∫ U : Matrix.unitaryGroup ι ℂ,
        (let g := (U : CMatrix ι) *ᵥ e
         (Fintype.card ι : ℝ) * (star g ⬝ᵥ (ρ *ᵥ g)).re * (star y ⬝ᵥ (shadow g *ᵥ y)).re)
        ∂unitaryHaarMeasure (a := ι) := by
  have h := D.cubature he ((Fintype.card ι : ℝ) • Complex.reCLM.comp
    ((traceTriple ρ (directionObservable y) 1).restrictScalars ℝ))
    (fun g => (Fintype.card ι : ℝ) * (star g ⬝ᵥ (ρ *ᵥ g)).re *
      (star y ⬝ᵥ (shadow g *ᵥ y)).re) (by
      intro g hg
      change (Fintype.card ι : ℝ) *
        (traceTriple ρ (directionObservable y) 1 (tpow (vecMulVec g (star g)) 3)).re = _
      rw [traceTriple_apply, directionObservable_apply y g hg, Matrix.one_mulVec, hg, mul_one,
        Complex.mul_re, LAppDesignAux.quad_shadow_im, mul_zero, sub_zero, ← mul_assoc])
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  ring

/-- The second moment of the real directional shadow agrees exactly under both
measurements. The direction may be nonunit, as when it is chosen from the past. -/
theorem shadow_second_eq_haar (he : star e ⬝ᵥ e = 1) (ρ : CMatrix ι) (y : ι → ℂ) :
    ∑ k, ((Fintype.card ι : ℝ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)).re) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)).re ^ 2 =
      ∫ U : Matrix.unitaryGroup ι ℂ,
        (let g := (U : CMatrix ι) *ᵥ e
         (Fintype.card ι : ℝ) * (star g ⬝ᵥ (ρ *ᵥ g)).re * (star y ⬝ᵥ (shadow g *ᵥ y)).re ^ 2)
        ∂unitaryHaarMeasure (a := ι) := by
  have h := D.cubature he ((Fintype.card ι : ℝ) • Complex.reCLM.comp
    ((traceTriple ρ (directionObservable y) (directionObservable y)).restrictScalars ℝ))
    (fun g => (Fintype.card ι : ℝ) * (star g ⬝ᵥ (ρ *ᵥ g)).re *
      (star y ⬝ᵥ (shadow g *ᵥ y)).re ^ 2) (by
      intro g hg
      change (Fintype.card ι : ℝ) * (traceTriple ρ (directionObservable y) (directionObservable y)
        (tpow (vecMulVec g (star g)) 3)).re = _
      rw [traceTriple_apply, directionObservable_apply y g hg, mul_assoc, ← sq,
        LAppDesignAux.re_mul_sq_of_im_eq_zero _ _ (LAppDesignAux.quad_shadow_im _ y), ← mul_assoc])
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  ring

end
end Indefinite.LApp.Design
