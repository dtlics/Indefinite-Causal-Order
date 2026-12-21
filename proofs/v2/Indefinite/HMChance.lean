import Indefinite.HMLinProj
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lemma 7 blueprint: the cost of a chance repeat (`sec:chance`)

Conditionally on the columns in `T = S \ {i}`, the column `u_i` is uniform on the unit sphere of
the `n`-dimensional complement, `n = d - |T| ≥ d/2`.

* `integral_resample`: the Haar integral equals the integral of the resampled average;
* `sphere_moments`: `E |⟨u_i, u'_i⟩|² = 1/n`, `E |⟨u_i, u'_i⟩|⁴ = 2/(n(n+1))`;
* `l6_bound`: `‖(I - L_i) P_i L_i‖ ≤ 2/√d` (first part of eq. `noise-conditional`; the
  non-affine part of `P_i g` for `g` affine in `P_i` has relative norm `≤ √(2/(n+2))`);
* `err_l2_le`: a `Q`-traceless tensor gives `‖P_i Γ_S w₀‖ ≤ 4/√d ‖w₀‖` (the slot estimate
  `slot_norm_le` with the column `i` twice in the conjugated list);
* `err_lin_le`: its projection is smaller, `‖L_i P_i Γ_S w₀‖ ≤ 8/d ‖w₀‖`.
-/

open Matrix QIT MeasureTheory

/-! ### Auxiliary lemmas -/

namespace Indefinite.HMChanceAux

open Indefinite.HM ComplexConjugate

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]


scoped instance secondCountable_unitary {n : Type} [Fintype n] [DecidableEq n] :
    SecondCountableTopology (Matrix.unitaryGroup n ℂ) := by
  haveI : SecondCountableTopology (Matrix n n ℂ) := by
    change SecondCountableTopology (n → n → ℂ)
    infer_instance
  change SecondCountableTopology ({x // x ∈ (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ))})
  infer_instance

scoped instance haar_isHaar {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] :
    (unitaryHaarMeasure (a := n)).IsHaarMeasure := by
  dsimp [unitaryHaarMeasure]; infer_instance

theorem probability_left_unique {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (ν : Measure (Matrix.unitaryGroup n ℂ))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] : ν = unitaryHaarMeasure (a := n) := by
  have h := Measure.isMulLeftInvariant_eq_smul ν (unitaryHaarMeasure (a := n))
  have hc := congrArg (fun μ : Measure (Matrix.unitaryGroup n ℂ) => μ Set.univ) h
  have hs : Measure.haarScalarFactor ν (unitaryHaarMeasure (a := n)) = 1 := by
    simpa using hc.symm
  simpa [hs] using h

scoped instance haar_isMulRightInvariant {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] :
    (unitaryHaarMeasure (a := n)).IsMulRightInvariant := by
  constructor
  intro U
  haveI : IsProbabilityMeasure ((unitaryHaarMeasure (a := n)).map (fun x => x * U)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const U) MeasurableSet.univ]; simp⟩
  exact probability_left_unique _

theorem integrable_of_cont {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {E : Type} [NormedAddCommGroup E] {g : Matrix.unitaryGroup n ℂ → E} (hg : Continuous g) :
    Integrable g (unitaryHaarMeasure (a := n)) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem col_norm {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ x, ‖(W : Matrix ι ι ℂ) x j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp W.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply, Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

/-- The block embedding as a unitary of `U(d)`. -/
def embU (T : Finset (Fin d)) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) : UG d :=
  ⟨embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ), by
    have h := mul_embC_mem T (1 : UG d) W
    rwa [show ((1 : UG d) : Matrix (Fin d) (Fin d) ℂ) = 1 from rfl, one_mul] at h⟩

theorem continuous_embU (T : Finset (Fin d)) : Continuous (embU (d := d) T) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun a b => ?_
  by_cases ha : a ∈ T
  · simp only [embC, ha, dif_pos]
    exact continuous_const
  · by_cases hb : b ∈ T
    · simp only [embC, ha, hb, dif_neg, dif_pos, not_false_eq_true]
      exact continuous_const
    · simp only [embC, ha, hb, dif_neg, not_false_eq_true]
      exact (continuous_subtype_val.matrix_elem _ _)

theorem extU_mul_embC {X : Type} [Zero X] (T : Finset (Fin d)) (F : UG d → X) (U : UG d)
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    extU F ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) =
      F (U * embU T W) := by
  unfold extU
  rw [dif_pos (mul_embC_mem T U W)]
  rfl

theorem integral_resample_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (F : UG d → E)
    (hF : Continuous F) :
    ∫ U, F U ∂haar d = ∫ U, (∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      F (U * embU T W) ∂unitaryHaarMeasure (a := {l // l ∉ T})) ∂haar d := by
  have hc : Continuous (Function.uncurry fun (U : UG d)
      (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) => F (U * embU T W)) :=
    hF.comp (continuous_fst.mul ((continuous_embU T).comp continuous_snd))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_mul_right_eq_self (μ := haar d) F]
  simp


section TwoLevel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A two-level matrix acting on the rows `p, q`. -/
def tl (p q : ι) (α β γ δ : ℂ) : Matrix ι ι ℂ := fun r c =>
  if r = p then (if c = p then α else if c = q then β else 0)
  else if r = q then (if c = p then γ else if c = q then δ else 0)
  else if r = c then 1 else 0

theorem tl_mul_apply_p (p q : ι) (hpq : p ≠ q) (α β γ δ : ℂ) (W : Matrix ι ι ℂ) (c : ι) :
    (tl p q α β γ δ * W) p c = α * W p c + β * W q c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add p q hpq]
  · simp [tl, Ne.symm hpq]
  · intro k hk
    simp [tl, hk.1, hk.2]

theorem tl_mul_apply_q (p q : ι) (hpq : p ≠ q) (α β γ δ : ℂ) (W : Matrix ι ι ℂ) (c : ι) :
    (tl p q α β γ δ * W) q c = γ * W p c + δ * W q c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add p q hpq]
  · simp [tl, Ne.symm hpq]
  · intro k hk
    simp [tl, hk.1, hk.2, Ne.symm hpq]

theorem tl_mul_apply_other (p q : ι) (α β γ δ : ℂ) (W : Matrix ι ι ℂ) (r c : ι)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    (tl p q α β γ δ * W) r c = W r c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single r]
  · simp [tl, hrp, hrq]
  · intro k hk
    simp [tl, hrp, hrq, Ne.symm hk]

theorem tl_mem (p q : ι) (hpq : p ≠ q) (α β γ δ : ℂ)
    (h1 : α * star α + β * star β = 1) (h2 : γ * star γ + δ * star δ = 1)
    (h3 : α * star γ + β * star δ = 0) :
    tl p q α β γ δ ∈ Matrix.unitaryGroup ι ℂ := by
  have h3' : γ * star α + δ * star β = 0 := by
    have := congrArg star h3
    simp only [star_add, star_mul, star_star, star_zero] at this
    exact this
  simp only [Complex.star_def] at h1 h2 h3 h3'
  rw [Matrix.mem_unitaryGroup_iff]
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply]
  by_cases hrp : r = p
  · subst hrp
    rw [Fintype.sum_eq_add r q hpq (fun k hk => by simp [tl, hk.1, hk.2])]
    by_cases hcp : c = r
    · subst hcp
      simp [tl, Ne.symm hpq, h1]
    · by_cases hcq : c = q
      · subst hcq
        simp [tl, hpq, Ne.symm hpq, h3]
      · simp [tl, hcp, hcq, Ne.symm hcp, Ne.symm hpq]
  · by_cases hrq : r = q
    · subst hrq
      rw [Fintype.sum_eq_add p r (Ne.symm hrp) (fun k hk => by simp [tl, hk.1, hk.2, hrp])]
      by_cases hcp : c = p
      · subst hcp
        simp [tl, hrp, Ne.symm hrp, h3']
      · by_cases hcq : c = r
        · subst hcq
          simp [tl, hrp, Ne.symm hrp, h2]
        · simp [tl, hcp, hcq, Ne.symm hcq, hrp, Ne.symm hrp]
    · rw [Fintype.sum_eq_single r (fun k hk => by simp [tl, hrp, hrq, Ne.symm hk])]
      by_cases hcp : c = p
      · subst hcp
        simp [tl, hrp, hrq, Ne.symm hrp]
      · by_cases hcq : c = q
        · subst hcq
          simp [tl, hrp, hrq, hcp]
        · by_cases hrc : r = c
          · subst hrc
            simp [tl, hrp, hrq]
          · simp [tl, hrp, hrq, hcp, hcq, hrc, Ne.symm hrc]

end TwoLevel

section Moments

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem cont_entry (r c : ι) :
    Continuous (fun W : Matrix.unitaryGroup ι ℂ => (W : Matrix ι ι ℂ) r c) :=
  continuous_subtype_val.matrix_elem r c

/-- Unitary group element from a two-level matrix. -/
def tlU (p q : ι) (hpq : p ≠ q) (α β γ δ : ℂ)
    (h1 : α * star α + β * star β = 1) (h2 : γ * star γ + δ * star δ = 1)
    (h3 : α * star γ + β * star δ = 0) : Matrix.unitaryGroup ι ℂ :=
  ⟨tl p q α β γ δ, tl_mem p q hpq α β γ δ h1 h2 h3⟩

theorem integral_tl_invariant (p q : ι) (hpq : p ≠ q) (α β γ δ : ℂ)
    (h1 : α * star α + β * star β = 1) (h2 : γ * star γ + δ * star δ = 1)
    (h3 : α * star γ + β * star δ = 0) (F : Matrix ι ι ℂ → ℝ) :
    ∫ W : Matrix.unitaryGroup ι ℂ, F (tl p q α β γ δ * (W : Matrix ι ι ℂ))
        ∂unitaryHaarMeasure (a := ι) =
      ∫ W : Matrix.unitaryGroup ι ℂ, F (W : Matrix ι ι ℂ) ∂unitaryHaarMeasure (a := ι) :=
  integral_mul_left_eq_self (μ := unitaryHaarMeasure (a := ι))
    (fun W : Matrix.unitaryGroup ι ℂ => F (W : Matrix ι ι ℂ)) (tlU p q hpq α β γ δ h1 h2 h3)

/-- Swapping two rows. -/
theorem integral_swap_rows (p q : ι) (hpq : p ≠ q) (F : ℂ → ℂ → ℝ) (c : ι) :
    ∫ W : Matrix.unitaryGroup ι ℂ, F ((W : Matrix ι ι ℂ) q c) ((W : Matrix ι ι ℂ) p c)
        ∂unitaryHaarMeasure (a := ι) =
      ∫ W : Matrix.unitaryGroup ι ℂ, F ((W : Matrix ι ι ℂ) p c) ((W : Matrix ι ι ℂ) q c)
        ∂unitaryHaarMeasure (a := ι) := by
  have := integral_tl_invariant p q hpq 0 1 1 0 (by simp) (by simp) (by simp)
    (fun A => F (A p c) (A q c))
  simp only [tl_mul_apply_p p q hpq, tl_mul_apply_q p q hpq] at this
  simpa using this

/-- A phase on one row. -/
theorem integral_phase_row (p q : ι) (hpq : p ≠ q) (z : ℂ) (hz : z * star z = 1)
    (F : ℂ → ℂ → ℝ) (c : ι) :
    ∫ W : Matrix.unitaryGroup ι ℂ, F ((W : Matrix ι ι ℂ) p c) (z * (W : Matrix ι ι ℂ) q c)
        ∂unitaryHaarMeasure (a := ι) =
      ∫ W : Matrix.unitaryGroup ι ℂ, F ((W : Matrix ι ι ℂ) p c) ((W : Matrix ι ι ℂ) q c)
        ∂unitaryHaarMeasure (a := ι) := by
  have := integral_tl_invariant p q hpq 1 0 0 z (by simp) (by simpa using hz) (by simp)
    (fun A => F (A p c) (A q c))
  simp only [tl_mul_apply_p p q hpq, tl_mul_apply_q p q hpq] at this
  simpa using this

/-- The Hadamard mixing of two rows. -/
theorem integral_hadamard_row (p q : ι) (hpq : p ≠ q) (F : ℂ → ℝ) (c : ι) :
    ∫ W : Matrix.unitaryGroup ι ℂ,
        F (((Real.sqrt 2)⁻¹ : ℂ) * ((W : Matrix ι ι ℂ) p c + (W : Matrix ι ι ℂ) q c))
        ∂unitaryHaarMeasure (a := ι) =
      ∫ W : Matrix.unitaryGroup ι ℂ, F ((W : Matrix ι ι ℂ) p c) ∂unitaryHaarMeasure (a := ι) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ) with hs
  have hss : s * star s = 1 / 2 := by
    rw [hs]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, ← sq, h2]
    norm_num
  have := integral_tl_invariant p q hpq s s s (-s) (by rw [hss]; norm_num)
    (by simp only [star_neg, neg_mul_neg]; rw [hss]; norm_num)
    (by simp only [star_neg, mul_neg]; ring)
    (fun A => F (A p c))
  simp only [tl_mul_apply_p p q hpq] at this
  rw [← this]
  congr 1
  ext W
  congr 1
  ring

/-- Second moment of a single entry: `E |W_{jj}|² = 1/n`. -/
theorem moment_two (j : ι) :
    ∫ W : Matrix.unitaryGroup ι ℂ, ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 ∂unitaryHaarMeasure (a := ι) =
      1 / (Fintype.card ι : ℝ) := by
  have hswap : ∀ x : ι, ∫ W : Matrix.unitaryGroup ι ℂ, ‖(W : Matrix ι ι ℂ) x j‖ ^ 2
      ∂unitaryHaarMeasure (a := ι) =
      ∫ W : Matrix.unitaryGroup ι ℂ, ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 ∂unitaryHaarMeasure (a := ι) := by
    intro x
    by_cases hx : x = j
    · rw [hx]
    · exact integral_swap_rows j x (Ne.symm hx) (fun a _ => ‖a‖ ^ 2) j
  have hsum : ∫ W : Matrix.unitaryGroup ι ℂ, ∑ x, ‖(W : Matrix ι ι ℂ) x j‖ ^ 2
      ∂unitaryHaarMeasure (a := ι) = 1 := by
    simp [col_norm]
  rw [integral_finset_sum _ (fun x _ => integrable_of_cont
    ((cont_entry x j).norm.pow 2))] at hsum
  simp_rw [hswap] at hsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  linarith

theorem norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_inv_sqrt_two_pow_four : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 4 = 1 / 4 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [show ((Real.sqrt 2)⁻¹ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  rw [show ((Real.sqrt 2)⁻¹) ^ 4 = ((Real.sqrt 2 ^ 2) ^ 2)⁻¹ by
    rw [← pow_mul, inv_pow]]
  rw [h2]; norm_num

/-- Fourth moment of a single entry: `E |W_{jj}|⁴ = 2/(n(n+1))`. -/
theorem moment_four (j : ι) :
    ∫ W : Matrix.unitaryGroup ι ℂ, ‖(W : Matrix ι ι ℂ) j j‖ ^ 4 ∂unitaryHaarMeasure (a := ι) =
      2 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) := by
  set μ := unitaryHaarMeasure (a := ι) with hμ
  set m2 := ∫ W : Matrix.unitaryGroup ι ℂ, ‖(W : Matrix ι ι ℂ) j j‖ ^ 4 ∂μ with hm2
  have ce := fun (r : ι) => cont_entry (ι := ι) r j
  have hp : ∀ x : ι, x ≠ j → ∫ W : Matrix.unitaryGroup ι ℂ,
      ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2 ∂μ = m2 / 2 := by
    intro x hx
    have E1 := integral_hadamard_row j x (Ne.symm hx) (fun z => ‖z‖ ^ 4) j
    have E2 := integral_swap_rows j x (Ne.symm hx) (fun a _ => ‖a‖ ^ 4) j
    have E3 := integral_phase_row j x (Ne.symm hx) (-1) (by simp)
      (fun a b => (‖a‖ ^ 2 + ‖b‖ ^ 2) * (a * conj b).re) j
    have E4 := integral_phase_row j x (Ne.symm hx) Complex.I
      (by simp [Complex.star_def])
      (fun a b => (a * conj b).re ^ 2) j
    simp only at E1 E2 E3 E4
    -- simplify the transformed integrands
    have hE3 : ∫ W : Matrix.unitaryGroup ι ℂ, (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 +
        ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) * ((W : Matrix ι ι ℂ) j j *
          conj ((W : Matrix ι ι ℂ) x j)).re ∂μ = 0 := by
      have h' : ∀ W : Matrix.unitaryGroup ι ℂ, (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 +
          ‖(-1 : ℂ) * (W : Matrix ι ι ℂ) x j‖ ^ 2) * ((W : Matrix ι ι ℂ) j j *
            conj ((-1 : ℂ) * (W : Matrix ι ι ℂ) x j)).re =
          -((‖(W : Matrix ι ι ℂ) j j‖ ^ 2 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) *
            ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re) := by
        intro W; simp [norm_neg]; ring
      simp_rw [h', integral_neg] at E3
      linarith
    have hE4 : ∫ W : Matrix.unitaryGroup ι ℂ, ((W : Matrix ι ι ℂ) j j *
          conj ((W : Matrix ι ι ℂ) x j)).im ^ 2 ∂μ =
        ∫ W : Matrix.unitaryGroup ι ℂ, ((W : Matrix ι ι ℂ) j j *
          conj ((W : Matrix ι ι ℂ) x j)).re ^ 2 ∂μ := by
      rw [← E4]
      congr 1; ext W
      simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    -- the pointwise identity
    have hpt : ∀ W : Matrix.unitaryGroup ι ℂ,
        ‖((Real.sqrt 2)⁻¹ : ℂ) * ((W : Matrix ι ι ℂ) j j + (W : Matrix ι ι ℂ) x j)‖ ^ 4 =
          (1 / 4) * (‖(W : Matrix ι ι ℂ) j j‖ ^ 4 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 4 +
            4 * (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) +
            4 * ((‖(W : Matrix ι ι ℂ) j j‖ ^ 2 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) *
              ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re) +
            2 * (((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re ^ 2 -
              ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).im ^ 2)) := by
      intro W
      rw [norm_mul, mul_pow, norm_inv_sqrt_two_pow_four]
      have e1 : ∀ z : ℂ, ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
        intro z; rw [← norm_sq_eq_re_im]; ring
      rw [e1, e1, e1, norm_sq_eq_re_im, norm_sq_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt] at E1
    have i1 : Integrable (fun W : Matrix.unitaryGroup ι ℂ => ‖(W : Matrix ι ι ℂ) j j‖ ^ 4) μ :=
      integrable_of_cont ((ce j).norm.pow 4)
    have i2 : Integrable (fun W : Matrix.unitaryGroup ι ℂ => ‖(W : Matrix ι ι ℂ) x j‖ ^ 4) μ :=
      integrable_of_cont ((ce x).norm.pow 4)
    have i3 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) μ :=
      integrable_of_cont (((ce j).norm.pow 2).mul ((ce x).norm.pow 2))
    have i4 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) *
          ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re) μ :=
      integrable_of_cont ((((ce j).norm.pow 2).add ((ce x).norm.pow 2)).mul
        (Complex.continuous_re.comp ((ce j).mul (Complex.continuous_conj.comp (ce x)))))
    have i5 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re ^ 2) μ :=
      integrable_of_cont ((Complex.continuous_re.comp
        ((ce j).mul (Complex.continuous_conj.comp (ce x)))).pow 2)
    have i6 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).im ^ 2) μ :=
      integrable_of_cont ((Complex.continuous_im.comp
        ((ce j).mul (Complex.continuous_conj.comp (ce x)))).pow 2)
    have j12 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ‖(W : Matrix ι ι ℂ) j j‖ ^ 4 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 4) μ := i1.add i2
    have j123 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ‖(W : Matrix ι ι ℂ) j j‖ ^ 4 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 4 +
          4 * (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2)) μ :=
      j12.add (i3.const_mul 4)
    have j1234 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ‖(W : Matrix ι ι ℂ) j j‖ ^ 4 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 4 +
          4 * (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) +
          4 * ((‖(W : Matrix ι ι ℂ) j j‖ ^ 2 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) *
            ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re)) μ :=
      j123.add (i4.const_mul 4)
    have j56 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        2 * (((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re ^ 2 -
          ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).im ^ 2)) μ :=
      (i5.sub i6).const_mul 2
    have j3 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        4 * (‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2)) μ := i3.const_mul 4
    have j4 : Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        4 * ((‖(W : Matrix ι ι ℂ) j j‖ ^ 2 + ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) *
            ((W : Matrix ι ι ℂ) j j * conj ((W : Matrix ι ι ℂ) x j)).re)) μ := i4.const_mul 4
    rw [integral_const_mul, integral_add j1234 j56, integral_add j123 j4,
      integral_add j12 j3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_sub i5 i6,
      hE3, hE4, E2] at E1
    linarith
  -- sum over the column
  have hsum : ∑ x : ι, ∫ W : Matrix.unitaryGroup ι ℂ,
      ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2 ∂μ =
        1 / (Fintype.card ι : ℝ) := by
    have hint : ∀ x ∈ (Finset.univ : Finset ι), Integrable (fun W : Matrix.unitaryGroup ι ℂ =>
        ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2) μ :=
      fun x _ => integrable_of_cont (((ce j).norm.pow 2).mul ((ce x).norm.pow 2))
    rw [← integral_finset_sum _ hint]
    simp_rw [← Finset.mul_sum, col_norm, mul_one]
    exact moment_two j
  have hval : ∀ x : ι, ∫ W : Matrix.unitaryGroup ι ℂ,
      ‖(W : Matrix ι ι ℂ) j j‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x j‖ ^ 2 ∂μ =
        m2 / 2 + if x = j then m2 / 2 else 0 := by
    intro x
    by_cases hx : x = j
    · subst hx
      simp only [if_true]
      rw [hm2]
      have : ∀ W : Matrix.unitaryGroup ι ℂ,
          ‖(W : Matrix ι ι ℂ) x x‖ ^ 2 * ‖(W : Matrix ι ι ℂ) x x‖ ^ 2 =
            ‖(W : Matrix ι ι ℂ) x x‖ ^ 4 := fun W => by ring
      simp_rw [this]
      ring
    · rw [hp x hx, if_neg hx, add_zero]
  simp_rw [hval] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, if_true] at hsum
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  field_simp at hsum ⊢
  nlinarith [hsum]

end Moments

/-- The overlap of column `i` before and after resampling the complement of `T` is `W_{ii}`. -/
theorem inner_col_embC (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T) (U : UG d)
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    ∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a i) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i =
      (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) ⟨i, hi⟩ ⟨i, hi⟩ := by
  have hU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have h1 : ∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a i) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i =
      ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * ((U : Matrix (Fin d) (Fin d) ℂ) *
        embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ))) i i := by
    rw [Matrix.mul_apply]; rfl
  rw [h1, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp [embC, hi]

theorem card_compl_eq (T : Finset (Fin d)) : Fintype.card {l // l ∉ T} = d - T.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  congr 1
  exact Fintype.card_coe T


/-! ### Column projectors -/

theorem basisProjection_apply (U : Matrix (Fin d) (Fin d) ℂ) (j a b : Fin d) :
    ICO.SwitchObservable.basisProjection U j a b = U a j * star (U b j) := by
  simp [ICO.SwitchObservable.basisProjection, Matrix.mul_apply, Matrix.single,
    Matrix.conjTranspose_apply, ite_and]

theorem pj_apply (U : UG d) (j : Fin d) (v : Vis d M) (a : Fin d) (m : M) :
    pj U j v (a, m) = (U : Matrix (Fin d) (Fin d) ℂ) a j *
      ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b j) * v (b, m) := by
  have h1 : pj U j v (a, m) = ∑ p : Fin d × M, colProj (M := M) U j (a, m) p * v p := rfl
  have h2 : ∀ (b : Fin d) (m' : M), colProj (M := M) U j (a, m) (b, m') =
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) b j)) *
        (if m = m' then 1 else 0) := by
    intro b m'
    simp only [colProj, Matrix.kronecker, Matrix.kroneckerMap_apply, basisProjection_apply,
      Matrix.one_apply]
  rw [h1, Fintype.sum_prod_type]
  simp only [h2, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The contraction `⟨u_i|_Q v`. -/
def contrQ (U : UG d) (i : Fin d) (v : Vis d M) : EuclideanSpace ℂ M :=
  WithLp.toLp 2 (fun m => ∑ c, star ((U : Matrix (Fin d) (Fin d) ℂ) c i) * v (c, m))

theorem norm_pj_sq (U : UG d) (i : Fin d) (v : Vis d M) :
    ‖pj U i v‖ ^ 2 = ‖contrQ U i v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [pj_apply, norm_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, col_norm U i, one_mul]
  rfl

theorem norm_pj_eq (U : UG d) (i : Fin d) (v : Vis d M) : ‖pj U i v‖ = ‖contrQ U i v‖ := by
  have h := norm_pj_sq U i v
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-! ### Padded tensors versus slot tensors -/

theorem mem_suppSub_apply {S : Finset (Fin d)} {w : Ten d M} (hw : w ∈ suppSub (M := M) S)
    (z : Idx d M) (hz : ¬ Good S z.1) : w z = 0 := by
  have h1 := (Submodule.mem_iInf _).mp hw z
  have h2 := (Submodule.mem_iInf _).mp h1 hz
  simpa [coord] using h2

theorem enumS_mem (S : Finset (Fin d)) (s : Fin S.card) : enumS S s ∈ S :=
  Finset.orderEmbOfFin_mem S rfl s

theorem enumS_injective (S : Finset (Fin d)) : Function.Injective (enumS S) :=
  (S.orderEmbOfFin rfl).injective

theorem iso_symm_enumS (S : Finset (Fin d)) (s : Fin S.card) :
    (S.orderIsoOfFin rfl).symm ⟨enumS S s, enumS_mem S s⟩ = s := by
  apply (S.orderIsoOfFin rfl).injective
  rw [OrderIso.apply_symm_apply]
  ext
  simp [enumS, Finset.coe_orderIsoOfFin_apply]

theorem enumS_iso_symm (S : Finset (Fin d)) (l : Fin d) (h : l ∈ S) :
    enumS S ((S.orderIsoOfFin rfl).symm ⟨l, h⟩) = l := by
  simp only [enumS, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem padFun_enumS (S : Finset (Fin d)) (x : Fin S.card → Fin d) (s : Fin S.card) :
    padFun S x (enumS S s) = x s := by
  simp [padFun, enumS_mem, iso_symm_enumS]

theorem padFun_update (S : Finset (Fin d)) (x : Fin S.card → Fin d) (s : Fin S.card)
    (a : Fin d) :
    padFun S (Function.update x s a) = Function.update (padFun S x) (enumS S s) a := by
  funext l
  by_cases hl : l ∈ S
  · by_cases hls : l = enumS S s
    · subst hls
      rw [padFun_enumS, Function.update_self, Function.update_self]
    · have hne : (S.orderIsoOfFin rfl).symm ⟨l, hl⟩ ≠ s := by
        intro h
        apply hls
        rw [← h, enumS_iso_symm]
      simp [padFun, hl, hls, hne]
  · have hls : l ≠ enumS S s := fun h => hl (h ▸ enumS_mem S s)
    simp [padFun, hl, hls]

theorem padFun_injective (S : Finset (Fin d)) : Function.Injective (padFun S) := by
  intro x y h
  funext s
  have := congrFun h (enumS S s)
  rwa [padFun_enumS, padFun_enumS] at this

theorem good_eq_pad (S : Finset (Fin d)) (z : Hid d) (hz : Good S z) :
    z = (padFun S (z.1 ∘ enumS S), padFun S (z.2 ∘ enumS S)) := by
  ext l
  · by_cases hl : l ∈ S
    · simp [padFun, hl, enumS_iso_symm]
    · simp [padFun, hl, (hz l hl).1]
  · by_cases hl : l ∈ S
    · simp [padFun, hl, enumS_iso_symm]
    · simp [padFun, hl, (hz l hl).2]

/-- Sums over hidden indices of a tensor supported on `S` run over padded slot indices. -/
theorem sum_pad (S : Finset (Fin d)) (w : Ten d M) (hw : w ∈ suppSub (M := M) S)
    (c : Fin d × M) (G : Hid d → ℂ) :
    ∑ z : Hid d, w (z, c) * G z =
      ∑ x : Fin S.card → Fin d, ∑ y : Fin S.card → Fin d,
        w ((padFun S x, padFun S y), c) * G (padFun S x, padFun S y) := by
  rw [← Fintype.sum_prod_type']
  have hinj : Function.Injective (fun p : (Fin S.card → Fin d) × (Fin S.card → Fin d) =>
      ((padFun S p.1, padFun S p.2) : Hid d)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (padFun_injective S h.1) (padFun_injective S h.2)
  rw [← Finset.sum_image (f := fun z : Hid d => w (z, c) * G z)
    (fun p _ q _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  have hng : ¬ Good S z := by
    intro hg
    apply hz
    rw [Finset.mem_image]
    exact ⟨(z.1 ∘ enumS S, z.2 ∘ enumS S), Finset.mem_univ _, (good_eq_pad S z hg).symm⟩
  rw [mem_suppSub_apply hw (z, c) hng, zero_mul]

theorem prod_pad (S : Finset (Fin d)) (F : Fin d → Fin d → Fin d → ℂ)
    (x y : Fin S.card → Fin d) :
    ∏ l ∈ S, F l (padFun S x l) (padFun S y l) = ∏ s : Fin S.card, F (enumS S s) (x s) (y s) := by
  have himg : Finset.image (enumS S) Finset.univ = S := Finset.image_orderEmbOfFin_univ S rfl
  calc ∏ l ∈ S, F l (padFun S x l) (padFun S y l)
      = ∏ l ∈ Finset.image (enumS S) Finset.univ, F l (padFun S x l) (padFun S y l) := by
        rw [himg]
    _ = ∏ s : Fin S.card, F (enumS S s) (padFun S x (enumS S s)) (padFun S y (enumS S s)) :=
        Finset.prod_image (fun a _ b _ h => enumS_injective S h)
    _ = ∏ s : Fin S.card, F (enumS S s) (x s) (y s) := by
        simp only [padFun_enumS]

/-- Moving the query register into an extra conjugated slot. -/
def eQ (k : ℕ) : ((Fin k → Fin d) × (Fin (k + 1) → Fin d)) × M ≃
    ((Fin k → Fin d) × (Fin k → Fin d)) × (Fin d × M) where
  toFun p := ((p.1.1, Fin.init p.1.2), (p.1.2 (Fin.last k), p.2))
  invFun q := ((q.1.1, Fin.snoc q.1.2 q.2.1), q.2.2)
  left_inv p := by simp [Fin.snoc_init_self]
  right_inv q := by simp [Fin.init_snoc, Fin.snoc_last]

/-- The slot tensor of `w` with the query register as an extra conjugated slot. -/
def wQ (S : Finset (Fin d)) (w : Ten d M) : STen d S.card (S.card + 1) M :=
  WithLp.toLp 2 (fun p => toSlot S w (eQ S.card p))

theorem norm_wQ (S : Finset (Fin d)) (w : Ten d M) : ‖wQ S w‖ = ‖toSlot S w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (eQ S.card) (fun q => ‖toSlot S w q‖ ^ 2)

theorem isTL_suppSub {S : Finset (Fin d)} {w : Ten d M} (hw : IsTL S w) :
    w ∈ suppSub (M := M) S :=
  (Submodule.mem_inf.mp hw).1

theorem wQ_slotTL (S : Finset (Fin d)) (w : Ten d M) (hw : IsQTL S w) : SlotTL (wQ S w) := by
  have hTL := (toSlot_props S w hw.1).2
  intro s t x c
  rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
  · have := hTL s t' (x.1, Fin.init x.2) (x.2 (Fin.last _), c)
    simp only [wQ, PiLp.toLp_apply, eQ, Equiv.coe_fn_mk, Fin.init_update_castSucc]
    simpa [Function.update_of_ne (Fin.castSucc_lt_last t').ne'] using this
  · simp only [wQ, PiLp.toLp_apply, eQ, Equiv.coe_fn_mk, Fin.init_update_last,
      Function.update_self, toSlot]
    have h := hw.2 (enumS S s) (enumS_mem S s)
      ((padFun S x.1, padFun S (Fin.init x.2)), (0, c))
    simp only [contrQF, LinearMap.coeFn_sum, Finset.sum_apply, coord] at h
    simpa [padFun_update] using h

/-- Padded evaluation with column maps and the query register contracted with column `κQ`. -/
def pevQ (S : Finset (Fin d)) (κ1 κ2 : Fin d → Fin d) (κQ : Fin d) (w : Ten d M) (U : UG d) :
    EuclideanSpace ℂ M :=
  WithLp.toLp 2 (fun m => ∑ c : Fin d, star ((U : Matrix (Fin d) (Fin d) ℂ) c κQ) *
    ∑ z : Hid d, w (z, (c, m)) * ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) (κ1 l) *
      star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) (κ2 l))))

theorem pevQ_eq_slotEv (S : Finset (Fin d)) (κ1 κ2 : Fin d → Fin d) (κQ : Fin d) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) (U : UG d) :
    pevQ S κ1 κ2 κQ w U =
      slotEv (κ1 ∘ enumS S) (Fin.snoc (κ2 ∘ enumS S) κQ) (wQ S w) U := by
  ext m
  simp only [pevQ, slotEv, PiLp.toLp_apply]
  simp_rw [sum_pad S w hw]
  simp only [prod_pad S (fun l a b => (U : Matrix (Fin d) (Fin d) ℂ) a (κ1 l) *
    star ((U : Matrix (Fin d) (Fin d) ℂ) b (κ2 l)))]
  rw [Fintype.sum_prod_type]
  simp_rw [← (Fin.snocEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  have hsn : ∀ q : Fin d × (Fin S.card → Fin d),
      (Fin.snocEquiv (fun _ => Fin d)) q = Fin.snoc q.2 q.1 := fun q => rfl
  simp only [hsn]
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.init_snoc, wQ, PiLp.toLp_apply, eQ, Equiv.coe_fn_mk, toSlot, Function.comp_apply,
    Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-! ### Stabilizers -/

theorem stabCard_le_two {N : ℕ} (c : Fin N → Fin d) (p q : Fin N)
    (h : ∀ x y, x ≠ y → c x = c y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) :
    stabCard c ≤ 2 := by
  have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin N) => c ∘ π = c) ⊆
      {1, Equiv.swap p q} := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hc : ∀ x, c (π x) = c x := fun x => congrFun hπ x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hp : π p = p
    · left
      refine Equiv.ext fun x => ?_
      rw [Equiv.Perm.one_apply]
      by_contra hx
      rcases h (π x) x hx (hc x) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hx (by rw [h2] at h1 ⊢; rw [π.injective (h1.trans hp.symm)]; exact hp)
      · exact hx (by rw [h2]; exact hp)
    · right
      have hpq : π p = q := by
        rcases h (π p) p hp (hc p) with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact absurd h1 hp
        · exact h1
      have hpq' : p ≠ q := fun e => hp (hpq.trans e.symm)
      have hqp : π q = p := by
        have hq : π q ≠ q := fun e => hpq' (π.injective (hpq.trans e.symm))
        rcases h (π q) q hq (hc q) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2.symm hpq'
      refine Equiv.ext fun x => ?_
      by_cases hxp : x = p
      · rw [hxp, Equiv.swap_apply_left, hpq]
      · by_cases hxq : x = q
        · rw [hxq, Equiv.swap_apply_right, hqp]
        · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
          by_contra hx
          rcases h (π x) x hx (hc x) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hxq h2
          · exact hxp h2
  calc stabCard c ≤ ({1, Equiv.swap p q} : Finset (Equiv.Perm (Fin N))).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

theorem stabCard_le_one {N : ℕ} (c : Fin N → Fin d) (hc : Function.Injective c) :
    stabCard c ≤ 1 := by
  have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin N) => c ∘ π = c) ⊆ {1} := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    simp only [Finset.mem_singleton]
    ext x
    exact congrArg Fin.val (hc (congrFun hπ x))
  calc stabCard c ≤ ({1} : Finset (Equiv.Perm (Fin N))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

theorem stabCard_snoc_le (k : ℕ) (c' : Fin k → Fin d) (hc' : Function.Injective c') (a : Fin d) :
    stabCard (Fin.snoc c' a : Fin (k + 1) → Fin d) ≤ 2 := by
  by_cases ha : ∃ s₀, c' s₀ = a
  · obtain ⟨s₀, hs₀⟩ := ha
    apply stabCard_le_two _ (Fin.castSucc s₀) (Fin.last k)
    intro x y hxy hc
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last y with ⟨y', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hc
      exact absurd (congrArg Fin.castSucc (hc' hc)) hxy
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
      left; exact ⟨congrArg Fin.castSucc (hc' (hc.trans hs₀.symm)), rfl⟩
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
      right; exact ⟨rfl, congrArg Fin.castSucc (hc' (hc.symm.trans hs₀.symm))⟩
    · exact absurd rfl hxy
  · apply stabCard_le_two _ (Fin.last k) (Fin.last k)
    intro x y hxy hc
    exfalso
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last y with ⟨y', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hc
      exact hxy (congrArg Fin.castSucc (hc' hc))
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
      exact ha ⟨x', hc⟩
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
      exact ha ⟨y', hc.symm⟩
    · exact hxy rfl

theorem contrQ_gam (S : Finset (Fin d)) (w : Ten d M) (U : UG d) (i : Fin d) :
    contrQ U i (gam S w U) = ((d : ℂ) ^ S.card) • pevQ S id id i w U := by
  ext m
  simp only [contrQ, gam, pevQ, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, id]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### Transport of Haar measure along a reindexing -/

section Transport

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem submatrix_mem_unitary (e : ι ≃ κ) (W : Matrix.unitaryGroup ι ℂ) :
    (W : Matrix ι ι ℂ).submatrix e.symm e.symm ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hW := Matrix.mem_unitaryGroup_iff'.mp W.2
  rw [Matrix.star_eq_conjTranspose] at hW ⊢
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hW, Matrix.submatrix_one_equiv]

/-- Reindexing a unitary along an equivalence. -/
def reU (e : ι ≃ κ) : Matrix.unitaryGroup ι ℂ →* Matrix.unitaryGroup κ ℂ where
  toFun W := ⟨(W : Matrix ι ι ℂ).submatrix e.symm e.symm, submatrix_mem_unitary e W⟩
  map_one' := Subtype.ext (by
    change (1 : Matrix ι ι ℂ).submatrix e.symm e.symm = 1
    exact Matrix.submatrix_one_equiv e.symm)
  map_mul' W V := Subtype.ext (by
    change ((W : Matrix ι ι ℂ) * V).submatrix e.symm e.symm =
      (W : Matrix ι ι ℂ).submatrix e.symm e.symm * (V : Matrix ι ι ℂ).submatrix e.symm e.symm
    rw [Matrix.submatrix_mul_equiv])

theorem reU_apply (e : ι ≃ κ) (W : Matrix.unitaryGroup ι ℂ) (a b : κ) :
    ((reU e W : Matrix.unitaryGroup κ ℂ) : Matrix κ κ ℂ) a b =
      (W : Matrix ι ι ℂ) (e.symm a) (e.symm b) :=
  rfl

theorem continuous_reU (e : ι ≃ κ) : Continuous (reU e) :=
  Continuous.subtype_mk (continuous_subtype_val.matrix_submatrix _ _) _

theorem reU_reU_symm (e : ι ≃ κ) (V : Matrix.unitaryGroup κ ℂ) : reU e (reU e.symm V) = V := by
  apply Subtype.ext
  ext a b
  simp only [reU_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem map_reU [Nonempty ι] [Nonempty κ] (e : ι ≃ κ) :
    (unitaryHaarMeasure (a := ι)).map (reU e) = unitaryHaarMeasure (a := κ) := by
  have hm : Measurable (reU e) := (continuous_reU e).measurable
  haveI : IsProbabilityMeasure ((unitaryHaarMeasure (a := ι)).map (reU e)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : ((unitaryHaarMeasure (a := ι)).map (reU e)).IsMulLeftInvariant := by
    constructor
    intro g
    rw [Measure.map_map (measurable_const_mul g) hm]
    have h : (fun x => g * x) ∘ (reU e) = (reU e) ∘ (fun x => reU e.symm g * x) := by
      funext x
      simp only [Function.comp_apply, map_mul, reU_reU_symm]
    rw [h, ← Measure.map_map hm (measurable_const_mul _), map_mul_left_eq_self]
  exact probability_left_unique _

theorem integral_reU [Nonempty ι] [Nonempty κ] (e : ι ≃ κ) (G : Matrix.unitaryGroup κ ℂ → ℂ)
    (hG : Continuous G) :
    ∫ W, G (reU e W) ∂unitaryHaarMeasure (a := ι) = ∫ V, G V ∂unitaryHaarMeasure (a := κ) := by
  rw [← map_reU e, integral_map (continuous_reU e).measurable.aemeasurable
    hG.aestronglyMeasurable]

end Transport

/-! ### Finite enumerations -/

theorem sum_fin_cons {α R : Type} [Fintype α] [AddCommMonoid R] {k : ℕ}
    (G : (Fin (k + 1) → α) → R) :
    ∑ q, G q = ∑ a, ∑ t : Fin k → α, G (Fin.cons a t) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_fin_zero' {α R : Type} [Fintype α] [AddCommMonoid R] (G : (Fin 0 → α) → R) :
    ∑ q, G q = G ![] := by
  rw [Fintype.sum_unique]
  congr 1

theorem sum_fin1 {α R : Type} [Fintype α] [AddCommMonoid R] (G : (Fin 1 → α) → R) :
    ∑ q, G q = ∑ a, G ![a] := by
  rw [sum_fin_cons]
  simp only [sum_fin_zero']
  rfl

theorem sum_fin2 {α R : Type} [Fintype α] [AddCommMonoid R] (G : (Fin 2 → α) → R) :
    ∑ q, G q = ∑ a, ∑ b, G ![a, b] := by
  rw [sum_fin_cons]
  simp only [sum_fin_cons, sum_fin_zero']
  rfl

theorem sum_fin3 {α R : Type} [Fintype α] [AddCommMonoid R] (G : (Fin 3 → α) → R) :
    ∑ q, G q = ∑ a, ∑ b, ∑ c, G ![a, b, c] := by
  rw [sum_fin_cons]
  simp only [sum_fin_cons, sum_fin_zero']
  rfl

theorem sum_perm1 (F : Equiv.Perm (Fin 1) → ℂ) : ∑ σ, F σ = F 1 := by
  rw [Fintype.sum_unique]
  exact congrArg F (Subsingleton.elim _ _)

theorem sum_perm2 (F : Equiv.Perm (Fin 2) → ℂ) : ∑ σ, F σ = F 1 + F (Equiv.swap 0 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

theorem sum_perm3 (F : Equiv.Perm (Fin 3) → ℂ) :
    ∑ σ, F σ = F 1 + F (Equiv.swap 0 1) + F (Equiv.swap 0 2) + F (Equiv.swap 1 2) +
      F (Equiv.swap 0 1 * Equiv.swap 0 2) + F (Equiv.swap 0 2 * Equiv.swap 0 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

theorem fin2_ext {α : Type} {f g : Fin 2 → α} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

theorem fin3_ext {α : Type} {f g : Fin 3 → α} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption

/-! ### Moments of a column -/

section ColMoments

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Sum of the Weingarten function over the symmetric group. -/
def wsum (n N : ℕ) : ℂ := ∑ ρ : Equiv.Perm (Fin N), ((wg n N ρ : ℝ) : ℂ)

theorem col_norm_c (W : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ x, (W : Matrix ι ι ℂ) x j * star ((W : Matrix ι ι ℂ) x j) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp W.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa [Matrix.star_apply, mul_comm] using h

theorem cont_mono {N : ℕ} (j₀ : ι) (p q : Fin N → ι) :
    Continuous (fun W : Matrix.unitaryGroup ι ℂ =>
      ∏ s, ((W : Matrix ι ι ℂ) (p s) j₀ * star ((W : Matrix ι ι ℂ) (q s) j₀))) :=
  continuous_finset_prod _ fun s _ => (cont_entry _ _).mul (cont_entry _ _).star

theorem col_moment (N : ℕ) (hN : 4 * N ^ 2 ≤ Fintype.card ι) (j₀ : ι) (p q : Fin N → ι) :
    ∫ W, ∏ s, ((W : Matrix ι ι ℂ) (p s) j₀ * star ((W : Matrix ι ι ℂ) (q s) j₀))
        ∂unitaryHaarMeasure (a := ι) =
      (∑ σ : Equiv.Perm (Fin N), if p = q ∘ σ then (1 : ℂ) else 0) *
        wsum (Fintype.card ι) N := by
  haveI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  set e := Fintype.equivFin ι
  have h1 : ∀ W : Matrix.unitaryGroup ι ℂ,
      ∏ s, ((W : Matrix ι ι ℂ) (p s) j₀ * star ((W : Matrix ι ι ℂ) (q s) j₀)) =
        (fun V : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ =>
          ∏ s, ((V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (e (p s)) (e j₀) *
            star ((V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)
              (e (q s)) (e j₀)))) (reU e W) := by
    intro W
    simp only [reU_apply, Equiv.symm_apply_apply]
  simp_rw [h1]
  rw [integral_reU e (fun V : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ =>
    ∏ s, ((V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (e (p s)) (e j₀) *
      star ((V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (e (q s)) (e j₀))))
    (cont_mono (ι := Fin (Fintype.card ι)) (e j₀) (e ∘ p) (e ∘ q))]
  have hw : ∫ V : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ,
      ∏ s, ((V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (e (p s)) (e j₀) *
        star ((V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (e (q s)) (e j₀)))
        ∂unitaryHaarMeasure (a := Fin (Fintype.card ι)) = _ :=
    weingarten (d := Fintype.card ι) N hN (e ∘ p) (fun _ => e j₀) (e ∘ q) (fun _ => e j₀)
  rw [hw]
  have hc : ∀ σ τ : Equiv.Perm (Fin N),
      (e ∘ p = (e ∘ q) ∘ σ ∧ (fun _ : Fin N => e j₀) = (fun _ => e j₀) ∘ τ) ↔ p = q ∘ σ := by
    intro σ τ
    constructor
    · rintro ⟨h, -⟩
      funext s
      exact e.injective (congrFun h s)
    · intro h
      refine ⟨?_, rfl⟩
      rw [h]
      rfl
  simp only [hc]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hp : p = q ∘ σ
  · simp only [hp, if_true, one_mul, wsum]
    exact Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun ρ => ((wg (Fintype.card ι) N ρ : ℝ) : ℂ))
  · simp [hp]

theorem wick (N : ℕ) (hN : 4 * N ^ 2 ≤ Fintype.card ι) (j₀ : ι)
    (f : (Fin N → ι) → (Fin N → ι) → ℂ) :
    ∫ W, (∑ p, ∑ q, f p q *
        ∏ s, ((W : Matrix ι ι ℂ) (p s) j₀ * star ((W : Matrix ι ι ℂ) (q s) j₀)))
        ∂unitaryHaarMeasure (a := ι) =
      wsum (Fintype.card ι) N * ∑ σ : Equiv.Perm (Fin N), ∑ q, f (q ∘ σ) q := by
  have hcont : ∀ p q : Fin N → ι, Continuous (fun W : Matrix.unitaryGroup ι ℂ =>
      f p q * ∏ s, ((W : Matrix ι ι ℂ) (p s) j₀ * star ((W : Matrix ι ι ℂ) (q s) j₀))) :=
    fun p q => continuous_const.mul (cont_mono j₀ p q)
  have h2 : ∀ p : Fin N → ι, ∫ W, (∑ q, f p q *
        ∏ s, ((W : Matrix ι ι ℂ) (p s) j₀ * star ((W : Matrix ι ι ℂ) (q s) j₀)))
        ∂unitaryHaarMeasure (a := ι) =
      ∑ q, f p q * ((∑ σ : Equiv.Perm (Fin N), if p = q ∘ σ then (1 : ℂ) else 0) *
        wsum (Fintype.card ι) N) := by
    intro p
    rw [integral_finset_sum _ fun q _ => integrable_of_cont (hcont p q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, col_moment N hN j₀ p q]
  rw [integral_finset_sum _ fun p _ =>
    integrable_of_cont (continuous_finset_sum _ fun q _ => hcont p q)]
  simp_rw [h2]
  calc ∑ p, ∑ q, f p q * ((∑ σ : Equiv.Perm (Fin N), if p = q ∘ σ then (1 : ℂ) else 0) *
          wsum (Fintype.card ι) N)
      = ∑ p, ∑ q, ∑ σ : Equiv.Perm (Fin N),
          wsum (Fintype.card ι) N * (if p = q ∘ σ then f p q else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
    _ = ∑ q, ∑ p, ∑ σ : Equiv.Perm (Fin N),
          wsum (Fintype.card ι) N * (if p = q ∘ σ then f p q else 0) := Finset.sum_comm
    _ = ∑ q, ∑ σ : Equiv.Perm (Fin N), ∑ p,
          wsum (Fintype.card ι) N * (if p = q ∘ σ then f p q else 0) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ q, ∑ p,
          wsum (Fintype.card ι) N * (if p = q ∘ σ then f p q else 0) := Finset.sum_comm
    _ = wsum (Fintype.card ι) N * ∑ σ : Equiv.Perm (Fin N), ∑ q, f (q ∘ σ) q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, Finset.sum_ite_eq']
        simp

/-! #### The values of the Weingarten sums -/

theorem integral_one_c :
    ∫ _W : Matrix.unitaryGroup ι ℂ, (1 : ℂ) ∂unitaryHaarMeasure (a := ι) = 1 := by
  simp

theorem wsum_one (hn : 4 ≤ Fintype.card ι) (j₀ : ι) :
    wsum (Fintype.card ι) 1 * (Fintype.card ι : ℂ) = 1 := by
  have hm : ∀ a : ι, ∫ W, ∏ s : Fin 1, ((W : Matrix ι ι ℂ) (![a] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![a] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        wsum (Fintype.card ι) 1 := by
    intro a
    rw [col_moment (ι := ι) 1 (by norm_num; omega) j₀ ![a] ![a], sum_perm1]
    simp
  have hsum : ∑ a : ι, ∫ W, ∏ s : Fin 1, ((W : Matrix ι ι ℂ) (![a] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![a] s) j₀)) ∂unitaryHaarMeasure (a := ι) = 1 := by
    rw [← integral_finset_sum _ fun a _ => integrable_of_cont (cont_mono j₀ ![a] ![a])]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    simp_rw [col_norm_c]
    exact integral_one_c
  simp_rw [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [mul_comm]
  exact hsum

theorem wsum_two (hn : 16 ≤ Fintype.card ι) (j₀ : ι) :
    wsum (Fintype.card ι) 2 * ((Fintype.card ι : ℂ) + 1) = wsum (Fintype.card ι) 1 := by
  have h1 : ∫ W, ∏ s : Fin 1, ((W : Matrix ι ι ℂ) (![j₀] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![j₀] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        wsum (Fintype.card ι) 1 := by
    rw [col_moment (ι := ι) 1 (by norm_num; omega) j₀ ![j₀] ![j₀], sum_perm1]
    simp
  have hm : ∀ b : ι, ∫ W, ∏ s : Fin 2, ((W : Matrix ι ι ℂ) (![j₀, b] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![j₀, b] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        (1 + if b = j₀ then 1 else 0) * wsum (Fintype.card ι) 2 := by
    intro b
    rw [col_moment (ι := ι) 2 (by norm_num; omega) j₀ ![j₀, b] ![j₀, b], sum_perm2]
    congr 1
    by_cases hb : b = j₀
    · subst hb
      simp [fin2_ext]
    · simp [fin2_ext, hb, Ne.symm hb]
  have hsum : ∑ b : ι, ∫ W, ∏ s : Fin 2, ((W : Matrix ι ι ℂ) (![j₀, b] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![j₀, b] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        wsum (Fintype.card ι) 1 := by
    rw [← integral_finset_sum _ fun b _ => integrable_of_cont (cont_mono j₀ ![j₀, b] ![j₀, b])]
    rw [← h1]
    congr 1
    funext W
    simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [← Finset.mul_sum, col_norm_c, mul_one]
  simp_rw [hm] at hsum
  rw [← hsum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [mul_comm]

theorem wsum_three (hn : 36 ≤ Fintype.card ι) (j₀ : ι) :
    wsum (Fintype.card ι) 3 * ((Fintype.card ι : ℂ) + 2) = wsum (Fintype.card ι) 2 := by
  obtain ⟨a₀, a₁, h01⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have h2 : ∫ W, ∏ s : Fin 2, ((W : Matrix ι ι ℂ) (![a₀, a₁] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![a₀, a₁] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        wsum (Fintype.card ι) 2 := by
    rw [col_moment (ι := ι) 2 (by norm_num; omega) j₀ ![a₀, a₁] ![a₀, a₁], sum_perm2]
    simp [fin2_ext, h01, Ne.symm h01]
  have hm : ∀ b : ι, ∫ W, ∏ s : Fin 3, ((W : Matrix ι ι ℂ) (![a₀, a₁, b] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![a₀, a₁, b] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        (1 + (if b = a₀ then 1 else 0) + (if b = a₁ then 1 else 0)) *
          wsum (Fintype.card ι) 3 := by
    intro b
    rw [col_moment (ι := ι) 3 (by norm_num; omega) j₀ ![a₀, a₁, b] ![a₀, a₁, b], sum_perm3]
    congr 1
    by_cases hb0 : b = a₀
    · subst hb0
      simp [fin3_ext, Equiv.swap_apply_def, h01, Ne.symm h01]
    · by_cases hb1 : b = a₁
      · subst hb1
        simp [fin3_ext, Equiv.swap_apply_def, h01, Ne.symm h01, hb0, Ne.symm hb0]
      · simp [fin3_ext, Equiv.swap_apply_def, h01, Ne.symm h01, hb0, Ne.symm hb0, hb1,
          Ne.symm hb1]
  have hsum : ∑ b : ι, ∫ W, ∏ s : Fin 3, ((W : Matrix ι ι ℂ) (![a₀, a₁, b] s) j₀ *
      star ((W : Matrix ι ι ℂ) (![a₀, a₁, b] s) j₀)) ∂unitaryHaarMeasure (a := ι) =
        wsum (Fintype.card ι) 2 := by
    rw [← integral_finset_sum _ fun b _ =>
      integrable_of_cont (cont_mono j₀ ![a₀, a₁, b] ![a₀, a₁, b])]
    rw [← h2]
    congr 1
    funext W
    simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [← Finset.mul_sum, col_norm_c, mul_one]
  simp_rw [hm] at hsum
  rw [← hsum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mem_univ, if_true,
    mul_one]
  ring

end ColMoments


/-! ### Polynomials of a uniform column and their moments -/

section Fiber

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The column `j₀` of `W`. -/
def colW (j₀ : ι) (W : Matrix.unitaryGroup ι ℂ) : ι → ℂ := fun x => (W : Matrix ι ι ℂ) x j₀

/-- `Σ_z conj(w_z) t_z`. -/
def L1 (t w : ι → ℂ) : ℂ := ∑ z, star (w z) * t z

/-- `Σ_{xy} w_x conj(w_y) Y_{xy}`. -/
def Q2 (Y : ι → ι → ℂ) (w : ι → ℂ) : ℂ := ∑ x, ∑ y, w x * star (w y) * Y x y

/-- `Σ_{xyz} w_x conj(w_y) conj(w_z) y_{xyz}`. -/
def Q3 (y : ι → ι → ι → ℂ) (w : ι → ℂ) : ℂ :=
  ∑ x, ∑ y', ∑ z, w x * star (w y') * star (w z) * y x y' z

def tr1 (y : ι → ι → ι → ℂ) (z : ι) : ℂ := ∑ x, y x z x

def tr2 (y : ι → ι → ι → ℂ) (z : ι) : ℂ := ∑ x, y x x z

/-- The trace vector `t_z = Σ_x (y_{xzx} + y_{xxz})`. -/
def trv (y : ι → ι → ι → ℂ) (z : ι) : ℂ := ∑ x, (y x z x + y x x z)

omit [Nonempty ι] in
theorem trv_eq (y : ι → ι → ι → ℂ) (z : ι) : trv y z = tr1 y z + tr2 y z :=
  Finset.sum_add_distrib

omit [DecidableEq ι] [Nonempty ι] in
theorem sum_comm3 {R : Type} [AddCommMonoid R] (G : ι → ι → ι → R) :
    ∑ c, ∑ a, ∑ b, G c a b = ∑ a, ∑ b, ∑ c, G c a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [DecidableEq ι] [Nonempty ι] in
theorem sum_comm4 {R : Type} [AddCommMonoid R] (G : ι → ι → ι → ι → R) :
    ∑ c, ∑ a, ∑ b, ∑ e, G c a b e = ∑ a, ∑ b, ∑ e, ∑ c, G c a b e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

theorem re_star_mul_le (u v : ℂ) : (star u * v).re ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have h1 : (star u * v).re = u.re * v.re + u.im * v.im := by
    simp [Complex.mul_re]
  rw [h1, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]

theorem integral_normSq_eq (f : Matrix.unitaryGroup ι ℂ → ℂ) :
    ((∫ W, ‖f W‖ ^ 2 ∂unitaryHaarMeasure (a := ι) : ℝ) : ℂ) =
      ∫ W, star (f W) * f W ∂unitaryHaarMeasure (a := ι) := by
  rw [← integral_complex_ofReal]
  congr 1
  funext W
  rw [star_mul_self_c]

theorem cont_colW (j₀ x : ι) : Continuous (fun W : Matrix.unitaryGroup ι ℂ => colW j₀ W x) :=
  cont_entry x j₀

theorem cont_L1 (j₀ : ι) (t : ι → ℂ) : Continuous (fun W => L1 t (colW j₀ W)) :=
  continuous_finset_sum _ fun z _ => (cont_colW j₀ z).star.mul continuous_const

theorem cont_Q2 (j₀ : ι) (Y : ι → ι → ℂ) : Continuous (fun W => Q2 Y (colW j₀ W)) :=
  continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
    ((cont_colW j₀ x).mul (cont_colW j₀ y).star).mul continuous_const

theorem cont_Q3 (j₀ : ι) (y : ι → ι → ι → ℂ) : Continuous (fun W => Q3 y (colW j₀ W)) :=
  continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y' _ =>
    continuous_finset_sum _ fun z _ =>
      (((cont_colW j₀ x).mul (cont_colW j₀ y').star).mul (cont_colW j₀ z).star).mul
        continuous_const

theorem mom_LL (hn : 4 ≤ Fintype.card ι) (j₀ : ι) (s t : ι → ℂ) :
    ∫ W, star (L1 s (colW j₀ W)) * L1 t (colW j₀ W) ∂unitaryHaarMeasure (a := ι) =
      wsum (Fintype.card ι) 1 * ∑ z, star (s z) * t z := by
  have hL : ∀ W : Matrix.unitaryGroup ι ℂ, star (L1 s (colW j₀ W)) * L1 t (colW j₀ W) =
      ∑ p : Fin 1 → ι, ∑ q : Fin 1 → ι, (star (s (p 0)) * t (q 0)) *
        ∏ i, ((W : Matrix ι ι ℂ) (p i) j₀ * star ((W : Matrix ι ι ℂ) (q i) j₀)) := by
    intro W
    simp only [L1, colW, star_sum, star_mul', star_star, Finset.sum_mul_sum, sum_fin1,
      Fin.prod_univ_one, Matrix.cons_val_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hL]
  rw [wick 1 (by norm_num; omega) j₀, sum_perm1]
  simp [sum_fin1]

theorem mom_LQ3 (hn : 16 ≤ Fintype.card ι) (j₀ : ι) (s : ι → ℂ) (y : ι → ι → ι → ℂ) :
    ∫ W, star (L1 s (colW j₀ W)) * Q3 y (colW j₀ W) ∂unitaryHaarMeasure (a := ι) =
      wsum (Fintype.card ι) 2 * ∑ z, star (s z) * trv y z := by
  have hL : ∀ W : Matrix.unitaryGroup ι ℂ, star (L1 s (colW j₀ W)) * Q3 y (colW j₀ W) =
      ∑ p : Fin 2 → ι, ∑ q : Fin 2 → ι, (star (s (p 0)) * y (p 1) (q 0) (q 1)) *
        ∏ i, ((W : Matrix ι ι ℂ) (p i) j₀ * star ((W : Matrix ι ι ℂ) (q i) j₀)) := by
    intro W
    simp only [L1, Q3, colW, star_sum, star_mul', star_star]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, sum_fin2, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hL]
  rw [wick 2 (by norm_num; omega) j₀, sum_perm2]
  congr 1
  simp only [sum_fin2, Function.comp_apply, Equiv.Perm.coe_one, id, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp only [trv, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem mom_Q2Q2 (hn : 16 ≤ Fintype.card ι) (j₀ : ι) (Y : ι → ι → ℂ) :
    ∫ W, star (Q2 Y (colW j₀ W)) * Q2 Y (colW j₀ W) ∂unitaryHaarMeasure (a := ι) =
      wsum (Fintype.card ι) 2 * (star (∑ x, Y x x) * ∑ x, Y x x +
        ∑ x, ∑ y, star (Y x y) * Y x y) := by
  have hL : ∀ W : Matrix.unitaryGroup ι ℂ, star (Q2 Y (colW j₀ W)) * Q2 Y (colW j₀ W) =
      ∑ p : Fin 2 → ι, ∑ q : Fin 2 → ι, (star (Y (q 0) (p 1)) * Y (p 0) (q 1)) *
        ∏ i, ((W : Matrix ι ι ℂ) (p i) j₀ * star ((W : Matrix ι ι ℂ) (q i) j₀)) := by
    intro W
    simp only [Q2, colW, star_sum, star_mul', star_star, Finset.sum_mul_sum]
    conv_lhs => rw [sum_comm3]
    simp only [sum_fin2, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hL]
  rw [wick 2 (by norm_num; omega) j₀, sum_perm2]
  congr 1
  simp only [sum_fin2, Function.comp_apply, Equiv.Perm.coe_one, id, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [star_sum, Finset.sum_mul_sum, add_comm]

theorem mom_Q3Q3 (hn : 36 ≤ Fintype.card ι) (j₀ : ι) (y : ι → ι → ι → ℂ) :
    ∫ W, star (Q3 y (colW j₀ W)) * Q3 y (colW j₀ W) ∂unitaryHaarMeasure (a := ι) =
      wsum (Fintype.card ι) 3 * (∑ a, ∑ b, ∑ c, star (y a b c) * y a b c +
        ∑ a, ∑ b, ∑ c, star (y a c b) * y a b c + ∑ z, star (trv y z) * trv y z) := by
  have hL : ∀ W : Matrix.unitaryGroup ι ℂ, star (Q3 y (colW j₀ W)) * Q3 y (colW j₀ W) =
      ∑ p : Fin 3 → ι, ∑ q : Fin 3 → ι, (star (y (q 0) (p 1) (p 2)) * y (p 0) (q 1) (q 2)) *
        ∏ i, ((W : Matrix ι ι ℂ) (p i) j₀ * star ((W : Matrix ι ι ℂ) (q i) j₀)) := by
    intro W
    simp only [Q3, colW, star_sum, star_mul', star_star, Finset.sum_mul_sum]
    conv_lhs => rw [sum_comm3]; enter [2, x', 2, y']; rw [← sum_comm3]
    simp only [sum_fin3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  simp_rw [hL]
  rw [wick 3 (by norm_num; omega) j₀, sum_perm3]
  congr 1
  simp only [sum_fin3, Function.comp_apply, Equiv.Perm.coe_one, id, Equiv.Perm.coe_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Equiv.swap_apply_def]
  simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  have e1 : ∑ a, ∑ b, ∑ c, star (y a a b) * y c b c = ∑ z, star (tr2 y z) * tr1 y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [tr1, tr2, star_sum, Finset.sum_mul_sum]
  have e2 : ∑ a, ∑ b, ∑ c, star (y a b a) * y c b c = ∑ z, star (tr1 y z) * tr1 y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [tr1, star_sum, Finset.sum_mul_sum]
  have e4 : ∑ a, ∑ b, ∑ c, star (y a a c) * y b b c = ∑ z, star (tr2 y z) * tr2 y z := by
    rw [← sum_comm3]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [tr2, star_sum, Finset.sum_mul_sum]
  have e5 : ∑ a, ∑ b, ∑ c, star (y a c a) * y b b c = ∑ z, star (tr1 y z) * tr2 y z := by
    rw [← sum_comm3]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [tr1, tr2, star_sum, Finset.sum_mul_sum]
  have ht : ∑ z, star (trv y z) * trv y z = ∑ z, star (tr1 y z) * tr1 y z +
      ∑ z, star (tr1 y z) * tr2 y z + ∑ z, star (tr2 y z) * tr1 y z +
      ∑ z, star (tr2 y z) * tr2 y z := by
    simp only [trv_eq, star_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [e1, e2, e4, e5, ht]
  ring

/-! #### The fiber estimates -/

theorem wsum_vals (hn : 36 ≤ Fintype.card ι) (j₀ : ι) :
    wsum (Fintype.card ι) 1 = (((Fintype.card ι : ℝ))⁻¹ : ℝ) ∧
    wsum (Fintype.card ι) 2 =
      ((((Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) + 1))⁻¹ : ℝ) ∧
    wsum (Fintype.card ι) 3 =
      ((((Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) + 1) *
        ((Fintype.card ι : ℝ) + 2))⁻¹ : ℝ) := by
  have h1 := wsum_one (ι := ι) (by omega) j₀
  have h2 := wsum_two (ι := ι) (by omega) j₀
  have h3 := wsum_three (ι := ι) hn j₀
  have hn0 : (Fintype.card ι : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
    exact_mod_cast this.ne'
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    exact_mod_cast this.ne'
  have hn2 : (Fintype.card ι : ℂ) + 2 ≠ 0 := by
    have : (0 : ℝ) < Fintype.card ι + 2 := by positivity
    exact_mod_cast this.ne'
  have e1 : wsum (Fintype.card ι) 1 = ((Fintype.card ι : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  have e2 : wsum (Fintype.card ι) 2 = ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1))⁻¹ := by
    rw [mul_inv, ← e1, ← h2, mul_assoc, mul_inv_cancel₀ hn1, mul_one]
  have e3 : wsum (Fintype.card ι) 3 = ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) *
      ((Fintype.card ι : ℂ) + 2))⁻¹ := by
    rw [mul_inv _ ((Fintype.card ι : ℂ) + 2), ← e2, ← h3, mul_assoc, mul_inv_cancel₀ hn2,
      mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring
  · rw [e3]; push_cast; ring

/-- Lower bound for the norm of a quadratic polynomial on the sphere. -/
theorem fib_Q2 (hn : 36 ≤ Fintype.card ι) (j₀ : ι) (Y : ι → ι → ℂ) :
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))⁻¹ * ∑ x, ∑ y, ‖Y x y‖ ^ 2 ≤
      ∫ W, ‖Q2 Y (colW j₀ W)‖ ^ 2 ∂unitaryHaarMeasure (a := ι) := by
  have h := mom_Q2Q2 (ι := ι) (by omega) j₀ Y
  rw [← integral_normSq_eq, (wsum_vals hn j₀).2.1, star_mul_self_c] at h
  simp_rw [star_mul_self_c] at h
  have h' : (∫ W, ‖Q2 Y (colW j₀ W)‖ ^ 2 ∂unitaryHaarMeasure (a := ι)) =
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))⁻¹ *
        (‖∑ x, Y x x‖ ^ 2 + ∑ x, ∑ y, ‖Y x y‖ ^ 2) := by
    exact_mod_cast h
  rw [h']
  have : 0 ≤ ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))⁻¹ := by positivity
  nlinarith [sq_nonneg ‖∑ x, Y x x‖]

/-- The `(1,2)`-harmonic part of a cubic polynomial is small. -/
theorem fib_D3 (hn : 36 ≤ Fintype.card ι) (j₀ : ι) (y : ι → ι → ι → ℂ) :
    ∫ W, ‖Q3 y (colW j₀ W) - L1 (fun z => ((((Fintype.card ι : ℝ) + 1)⁻¹ : ℝ) : ℂ) * trv y z)
        (colW j₀ W)‖ ^ 2 ∂unitaryHaarMeasure (a := ι) ≤
      2 * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 2))⁻¹ *
        ∑ a, ∑ b, ∑ c, ‖y a b c‖ ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set c : ℝ := (n + 1)⁻¹ with hc
  set t := trv y with ht
  have hnpos : 0 < n := by rw [hn_def]; exact_mod_cast (by omega : 0 < Fintype.card ι)
  obtain ⟨w1, w2, w3⟩ := wsum_vals (ι := ι) hn j₀
  have hA := mom_Q3Q3 (ι := ι) hn j₀ y
  have hBA := mom_LQ3 (ι := ι) (by omega) j₀ (fun z => (c : ℂ) * t z) y
  have hBB := mom_LL (ι := ι) (by omega) j₀ (fun z => (c : ℂ) * t z) (fun z => (c : ℂ) * t z)
  rw [w3] at hA
  rw [w2] at hBA
  rw [w1] at hBB
  have hcA := cont_Q3 j₀ y
  have hcB := cont_L1 j₀ (fun z => (c : ℂ) * t z)
  have i1 : Integrable (fun W => star (Q3 y (colW j₀ W)) * Q3 y (colW j₀ W))
      (unitaryHaarMeasure (a := ι)) := integrable_of_cont (hcA.star.mul hcA)
  have i2 : Integrable (fun W => star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) *
      Q3 y (colW j₀ W)) (unitaryHaarMeasure (a := ι)) := integrable_of_cont (hcB.star.mul hcA)
  have i3 : Integrable (fun W => star (star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) *
      Q3 y (colW j₀ W))) (unitaryHaarMeasure (a := ι)) :=
    integrable_of_cont (hcB.star.mul hcA).star
  have i4 : Integrable (fun W => star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) *
      L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) (unitaryHaarMeasure (a := ι)) :=
    integrable_of_cont (hcB.star.mul hcB)
  have hexp : ∀ W : Matrix.unitaryGroup ι ℂ,
      star (Q3 y (colW j₀ W) - L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) *
        (Q3 y (colW j₀ W) - L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) =
      star (Q3 y (colW j₀ W)) * Q3 y (colW j₀ W) -
        star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) * Q3 y (colW j₀ W) -
        star (star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) * Q3 y (colW j₀ W)) +
        star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) *
          L1 (fun z => (c : ℂ) * t z) (colW j₀ W) := by
    intro W
    simp only [star_sub, star_mul', star_star]
    ring
  have hI := integral_normSq_eq (ι := ι)
    (fun W => Q3 y (colW j₀ W) - L1 (fun z => (c : ℂ) * t z) (colW j₀ W))
  simp only [hexp] at hI
  have i12 : Integrable (fun W => star (Q3 y (colW j₀ W)) * Q3 y (colW j₀ W) -
      star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) * Q3 y (colW j₀ W))
      (unitaryHaarMeasure (a := ι)) := i1.sub i2
  have i123 : Integrable (fun W => star (Q3 y (colW j₀ W)) * Q3 y (colW j₀ W) -
      star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) * Q3 y (colW j₀ W) -
      star (star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) * Q3 y (colW j₀ W)))
      (unitaryHaarMeasure (a := ι)) := i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2] at hI
  have hconj : ∫ W, star (star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) * Q3 y (colW j₀ W))
      ∂unitaryHaarMeasure (a := ι) = star (∫ W, star (L1 (fun z => (c : ℂ) * t z) (colW j₀ W)) *
        Q3 y (colW j₀ W) ∂unitaryHaarMeasure (a := ι)) := integral_conj
  rw [hconj, hA, hBA, hBB] at hI
  -- convert the sums to real numbers
  set Sy : ℝ := ∑ a, ∑ b, ∑ c, ‖y a b c‖ ^ 2 with hSy
  set St : ℝ := ∑ z, ‖t z‖ ^ 2 with hSt
  set X : ℂ := ∑ a, ∑ b, ∑ c, star (y a c b) * y a b c with hX
  have hy : ∑ a, ∑ b, ∑ c, star (y a b c) * y a b c = (Sy : ℂ) := by
    simp only [hSy, star_mul_self_c]; push_cast; rfl
  have htt : ∑ z, star (t z) * t z = (St : ℂ) := by
    simp only [hSt, star_mul_self_c]; push_cast; rfl
  have hct : ∑ z, star ((c : ℂ) * t z) * t z = ((c * St : ℝ) : ℂ) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ z, (starRingEnd ℂ) (t z) * t z = (St : ℂ) from htt]
    push_cast; ring
  have hcc : ∑ z, star ((c : ℂ) * t z) * ((c : ℂ) * t z) = ((c ^ 2 * St : ℝ) : ℂ) := by
    have : ∀ z, star ((c : ℂ) * t z) * ((c : ℂ) * t z) = (c : ℂ) ^ 2 * (star (t z) * t z) := by
      intro z
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [this, ← Finset.mul_sum]
    rw [htt]
    push_cast; ring
  have htt' : ∑ z, star (trv y z) * trv y z = (St : ℂ) := htt
  rw [hy, hct, hcc, htt'] at hI
  have hre := congrArg Complex.re hI
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero,
    mul_zero, Complex.add_im, Complex.ofReal_re] at hre
  rw [← hn_def] at hre
  -- Re X ≤ Sy
  have hXle : X.re ≤ Sy := by
    have : ∀ a b c', (star (y a c' b) * y a b c').re ≤ (‖y a c' b‖ ^ 2 + ‖y a b c'‖ ^ 2) / 2 :=
      fun a b c' => re_star_mul_le _ _
    have hsum : X.re ≤ ∑ a, ∑ b, ∑ c', (‖y a c' b‖ ^ 2 + ‖y a b c'‖ ^ 2) / 2 := by
      rw [hX, Complex.re_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_le_sum fun c' _ => this a b c'
    have hsw : ∑ a, ∑ b, ∑ c', ‖y a c' b‖ ^ 2 = Sy := by
      rw [hSy]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_comm
    have hsplit : ∑ a, ∑ b, ∑ c', (‖y a c' b‖ ^ 2 + ‖y a b c'‖ ^ 2) / 2 =
        (∑ a, ∑ b, ∑ c', ‖y a c' b‖ ^ 2 + Sy) / 2 := by
      rw [hSy]
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
    rw [hsplit, hsw] at hsum
    linarith
  have hSt0 : 0 ≤ St := Finset.sum_nonneg fun z _ => by positivity
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => by positivity
  rw [hre]
  have hc' : c = (n + 1)⁻¹ := hc
  rw [hc']
  have key : (n * (n + 1) * (n + 2))⁻¹ - 2 * ((n * (n + 1))⁻¹ * (n + 1)⁻¹) +
      n⁻¹ * ((n + 1)⁻¹) ^ 2 ≤ 0 := by
    have h1 : (n * (n + 1) * (n + 2))⁻¹ - 2 * ((n * (n + 1))⁻¹ * (n + 1)⁻¹) +
        n⁻¹ * ((n + 1)⁻¹) ^ 2 = -(n * (n + 1) ^ 2 * (n + 2))⁻¹ := by
      field_simp
      ring
    rw [h1]
    have : 0 < n * (n + 1) ^ 2 * (n + 2) := by positivity
    have := inv_pos.mpr this
    linarith
  have hpos : 0 ≤ (n * (n + 1) * (n + 2))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hXle hpos, mul_nonneg (neg_nonneg.mpr key) hSt0]

/-- Orthogonality of the `(0,1)` part and the `(1,2)`-harmonic part. -/
theorem fib_orth (hn : 36 ≤ Fintype.card ι) (j₀ : ι) (s : ι → ℂ) (y : ι → ι → ι → ℂ) :
    ∫ W, star (L1 s (colW j₀ W)) * (Q3 y (colW j₀ W) -
        L1 (fun z => ((((Fintype.card ι : ℝ) + 1)⁻¹ : ℝ) : ℂ) * trv y z) (colW j₀ W))
        ∂unitaryHaarMeasure (a := ι) = 0 := by
  obtain ⟨w1, w2, -⟩ := wsum_vals (ι := ι) hn j₀
  have hcA := cont_Q3 j₀ y
  have hcB := cont_L1 j₀ (fun z => ((((Fintype.card ι : ℝ) + 1)⁻¹ : ℝ) : ℂ) * trv y z)
  have hcS := cont_L1 j₀ s
  have i1 : Integrable (fun W => star (L1 s (colW j₀ W)) * Q3 y (colW j₀ W))
      (unitaryHaarMeasure (a := ι)) := integrable_of_cont (hcS.star.mul hcA)
  have i2 : Integrable (fun W => star (L1 s (colW j₀ W)) *
      L1 (fun z => ((((Fintype.card ι : ℝ) + 1)⁻¹ : ℝ) : ℂ) * trv y z) (colW j₀ W))
      (unitaryHaarMeasure (a := ι)) := integrable_of_cont (hcS.star.mul hcB)
  simp_rw [mul_sub]
  rw [integral_sub i1 i2, mom_LQ3 (by omega) j₀ s y,
    mom_LL (by omega) j₀ s, w1, w2]
  have : ∀ z, star (s z) * (((((Fintype.card ι : ℝ) + 1)⁻¹ : ℝ) : ℂ) * trv y z) =
      ((((Fintype.card ι : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (star (s z) * trv y z) := fun z => by ring
  simp_rw [this, ← Finset.mul_sum]
  rw [mul_inv]
  push_cast
  ring

end Fiber


/-! ### Generic helpers -/

theorem cont_coord {X ι : Type} [TopologicalSpace X] [Fintype ι] {F : X → EuclideanSpace ℂ ι}
    (hF : Continuous F) (k : ι) : Continuous (fun x => F x k) :=
  (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hF)

theorem cont_of_coord {X ι : Type} [TopologicalSpace X] [Fintype ι] {F : X → EuclideanSpace ℂ ι}
    (h : ∀ k, Continuous (fun x => F x k)) : Continuous F :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp (continuous_pi h)

theorem sum_rot3 {α β γ R : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R]
    (G : α → β → γ → R) : ∑ x, ∑ a, ∑ b, G x a b = ∑ a, ∑ b, ∑ x, G x a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem sum_rot4 {α β γ δ R : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid R] (G : α → β → γ → δ → R) :
    ∑ x, ∑ e, ∑ a, ∑ b, G x e a b = ∑ e, ∑ a, ∑ b, ∑ x, G x e a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => sum_rot3 _

section Subst

variable {κ ι : Type} [Fintype κ] [Fintype ι]

theorem subst1 (R : κ → ι → ℂ) (w : ι → ℂ) (β : κ → ℂ) :
    ∑ b, star (∑ z, R b z * w z) * β b = L1 (fun z => ∑ b, star (R b z) * β b) w := by
  unfold L1
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul']
  ring

theorem subst2 (R : κ → ι → ℂ) (w : ι → ℂ) (K : κ → κ → ℂ) :
    ∑ a, ∑ b, (∑ x, R a x * w x) * star (∑ y, R b y * w y) * K a b =
      Q2 (fun x y => ∑ a, ∑ b, R a x * star (R b y) * K a b) w := by
  unfold Q2
  have h1 : ∀ a b, (∑ x, R a x * w x) * star (∑ y, R b y * w y) * K a b =
      ∑ x, ∑ y, w x * star (w y) * (R a x * star (R b y) * K a b) := by
    intro a b
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul']
    ring
  simp_rw [h1]
  rw [sum_rot4, sum_rot4]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

theorem subst3 (R : κ → ι → ℂ) (w : ι → ℂ) (Y : κ → ι → ι → ℂ) :
    ∑ e, star (∑ z, R e z * w z) * Q2 (Y e) w =
      Q3 (fun x y z => ∑ e, star (R e z) * Y e x y) w := by
  unfold Q2 Q3
  have h1 : ∀ e, star (∑ z, R e z * w z) * ∑ x, ∑ y, w x * star (w y) * Y e x y =
      ∑ x, ∑ y, ∑ z, w x * star (w y) * star (w z) * (star (R e z) * Y e x y) := by
    intro e
    rw [star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_rot3]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul']
    ring
  simp_rw [h1]
  rw [sum_rot4]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]

end Subst

/-! ### The fiber `U · diag(1_T, W)` -/

section FiberGeom

variable (T : Finset (Fin d))

theorem coe_mul_embU (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    ((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) :=
  rfl

theorem mulEmb_col_notin (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (i : Fin d)
    (hi : i ∉ T) (a : Fin d) :
    ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i =
      ∑ x : {l // l ∉ T}, (U : Matrix (Fin d) (Fin d) ℂ) a x.1 * colW ⟨i, hi⟩ W x := by
  rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl T]
  have h1 : ∑ b ∈ T, (U : Matrix (Fin d) (Fin d) ℂ) a b *
      embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ) b i = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbi : b ≠ i := fun h => hi (h ▸ hb)
    simp [embC, hb, hbi]
  rw [h1, zero_add, Finset.sum_subtype (Tᶜ) (fun x => Finset.mem_compl)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [embC, b.2, hi, colW]

theorem mulEmb_col_in (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (j : Fin d)
    (hj : j ∈ T) (a : Fin d) :
    ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a j =
      (U : Matrix (Fin d) (Fin d) ℂ) a j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [embC, hj]
  · intro b _ hb
    by_cases hbT : b ∈ T
    · simp [embC, hbT, hb]
    · simp [embC, hbT, hj]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem dep_fiber {X : Type} (f : UG d → X) (hf : DependsOn T f) (U : UG d)
    (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) : f (U * embU T W) = f U :=
  hf _ _ fun l hl a => mulEmb_col_in T U W l hl a

/-- `J = 1 - Σ_{j ∈ T} P_j`. -/
def Jm (U : UG d) (a b : Fin d) : ℂ :=
  (if a = b then 1 else 0) - ∑ j ∈ T, (U : Matrix (Fin d) (Fin d) ℂ) a j *
    star ((U : Matrix (Fin d) (Fin d) ℂ) b j)

theorem Jm_eq (U : UG d) (a b : Fin d) :
    Jm T U a b = ∑ x : {l // l ∉ T}, (U : Matrix (Fin d) (Fin d) ℂ) a x.1 *
      star ((U : Matrix (Fin d) (Fin d) ℂ) b x.1) := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.star_apply] at h
  rw [Jm, ← h, ← Finset.sum_add_sum_compl T,
    Finset.sum_subtype (Tᶜ) (fun x => Finset.mem_compl)]
  ring

theorem Jm_dep (a b : Fin d) : DependsOn T (fun U => Jm T U a b) := by
  intro U V h
  simp only [Jm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j hj a, h j hj b]

theorem Jm_cont (a b : Fin d) : Continuous (fun U : UG d => Jm T U a b) :=
  continuous_const.sub (continuous_finset_sum _ fun j _ =>
    (cont_entry a j).mul (cont_entry b j).star)

end FiberGeom

/-! ### The approximant -/

/-- `β_b(m) = c_n (Σ_{a,c} J_{ac} Z_{ab}(c,m) + Σ_{a,a'} J_{aa'} Z_{aa'}(b,m))`. -/
def betaF (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d)
    (b : Fin d) (m : M) : ℂ :=
  cn * (∑ e, ∑ a, Jm T U a e * Z a b U (e, m) + ∑ a, ∑ a', Jm T U a a' * Z a a' U (b, m))

/-- The coefficients of the approximant `q`. -/
def Zq (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M) (a b : Fin d)
    (U : UG d) : Vis d M :=
  WithLp.toLp 2 (fun cm : Fin d × M => if cm.1 = a then betaF T cn Z U b cm.2 else 0)

/-- `Σ_{a,b} (P_i)_{ab} Z_{ab}`. -/
def affF (i : Fin d) (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) : Vis d M :=
  ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) •
    Z a b U

theorem affF_apply (i : Fin d) (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) (cm : Fin d × M) :
    affF i Z U cm = ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
      star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) * Z a b U cm := by
  simp only [affF, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]

theorem Zq_apply (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M)
    (a b : Fin d) (U : UG d) (cm : Fin d × M) :
    Zq T cn Z a b U cm = if cm.1 = a then betaF T cn Z U b cm.2 else 0 :=
  rfl

theorem cont_affF (i : Fin d) (Z : Fin d → Fin d → UG d → Vis d M) (hZ : ∀ a b, Continuous (Z a b)) :
    Continuous (affF i Z) :=
  continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
    ((cont_entry a i).mul (cont_entry b i).star).smul (hZ a b)

theorem betaF_cont (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZ : ∀ a b, Continuous (Z a b)) (b : Fin d) (m : M) :
    Continuous (fun U => betaF T cn Z U b m) :=
  continuous_const.mul ((continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun a _ =>
    (Jm_cont T a e).mul (cont_coord (hZ a b) (e, m))).add
    (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun a' _ =>
      (Jm_cont T a a').mul (cont_coord (hZ a a') (b, m))))

theorem betaF_dep (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZd : ∀ a b, DependsOn T (Z a b)) (b : Fin d) (m : M) :
    DependsOn T (fun U => betaF T cn Z U b m) := by
  intro U V h
  simp only [betaF]
  have hJ : ∀ a e, Jm T U a e = Jm T V a e := fun a e => Jm_dep T a e U V h
  have hZ : ∀ a e, Z a e U = Z a e V := fun a e => hZd a e U V h
  simp only [hJ, hZ]

theorem Zq_cont (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZ : ∀ a b, Continuous (Z a b)) (a b : Fin d) : Continuous (Zq T cn Z a b) := by
  refine cont_of_coord fun cm => ?_
  simp only [Zq_apply]
  split_ifs
  · exact betaF_cont T cn Z hZ b cm.2
  · exact continuous_const

theorem Zq_dep (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZd : ∀ a b, DependsOn T (Z a b)) (a b : Fin d) : DependsOn T (Zq T cn Z a b) := by
  intro U V h
  have hb : ∀ m, betaF T cn Z U b m = betaF T cn Z V b m :=
    fun m => betaF_dep T cn Z hZd b m U V h
  simp only [Zq, hb]

/-! ### Coordinates in the fiber -/

/-- `Y_{xy}(c,m) = Σ_{ab} R_{ax} conj(R_{by}) Z_{ab}(c,m)`. -/
def Ycoef (T : Finset (Fin d)) (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) (c : Fin d)
    (m : M) (x y : {l // l ∉ T}) : ℂ :=
  ∑ a, ∑ b, (U : Matrix (Fin d) (Fin d) ℂ) a x.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) b y.1) *
    Z a b U (c, m)

/-- `y_{xyz}(m) = Σ_e conj(R_{ez}) Y_{xy}(e,m)`. -/
def ycoef (T : Finset (Fin d)) (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) (m : M)
    (x y z : {l // l ∉ T}) : ℂ :=
  ∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z.1) * Ycoef T Z U e m x y

theorem Kid (T : Finset (Fin d)) (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d)
    (m : M) (z : {l // l ∉ T}) :
    ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) * betaF T cn Z U b m =
      cn * trv (ycoef T Z U m) z := by
  have hJ := Jm_eq T U
  have hA : ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) *
      (∑ e, ∑ a, Jm T U a e * Z a b U (e, m)) = ∑ x, ycoef T Z U m x z x := by
    have r1 : ∀ x, ycoef T Z U m x z x = ∑ e, ∑ a, ∑ b,
        star ((U : Matrix (Fin d) (Fin d) ℂ) e x.1) * ((U : Matrix (Fin d) (Fin d) ℂ) a x.1 *
          star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) * Z a b U (e, m)) := by
      intro x
      simp only [ycoef, Ycoef, Finset.mul_sum]
    simp_rw [r1]
    rw [sum_rot4]
    have r2 : ∀ e a b, ∑ x : {l // l ∉ T}, star ((U : Matrix (Fin d) (Fin d) ℂ) e x.1) *
        ((U : Matrix (Fin d) (Fin d) ℂ) a x.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) *
          Z a b U (e, m)) =
        star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) * (Jm T U a e * Z a b U (e, m)) := by
      intro e a b
      rw [hJ, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    simp_rw [r2]
    rw [← sum_rot3]
    simp only [Finset.mul_sum]
  have hB : ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) *
      (∑ a, ∑ a', Jm T U a a' * Z a a' U (b, m)) = ∑ x, ycoef T Z U m x x z := by
    have r1 : ∀ x, ycoef T Z U m x x z = ∑ e, ∑ a, ∑ b,
        star ((U : Matrix (Fin d) (Fin d) ℂ) e z.1) * ((U : Matrix (Fin d) (Fin d) ℂ) a x.1 *
          star ((U : Matrix (Fin d) (Fin d) ℂ) b x.1) * Z a b U (e, m)) := by
      intro x
      simp only [ycoef, Ycoef, Finset.mul_sum]
    simp_rw [r1]
    rw [sum_rot4]
    have r2 : ∀ e a b, ∑ x : {l // l ∉ T}, star ((U : Matrix (Fin d) (Fin d) ℂ) e z.1) *
        ((U : Matrix (Fin d) (Fin d) ℂ) a x.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) b x.1) *
          Z a b U (e, m)) =
        star ((U : Matrix (Fin d) (Fin d) ℂ) e z.1) * (Jm T U a b * Z a b U (e, m)) := by
      intro e a b
      rw [hJ, Finset.sum_mul, Finset.mul_sum]
    simp_rw [r2]
    simp only [Finset.mul_sum]
  calc ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) * betaF T cn Z U b m
      = cn * (∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) *
          (∑ e, ∑ a, Jm T U a e * Z a b U (e, m)) +
        ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b z.1) *
          (∑ a, ∑ a', Jm T U a a' * Z a a' U (b, m))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [betaF]
        ring
    _ = cn * trv (ycoef T Z U m) z := by
        rw [hA, hB, trv, Finset.sum_add_distrib]

section FiberId

variable (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T)

theorem fiber_aff (Z : Fin d → Fin d → UG d → Vis d M) (hZd : ∀ a b, DependsOn T (Z a b))
    (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (c : Fin d) (m : M) :
    affF i Z (U * embU T W) (c, m) = Q2 (Ycoef T Z U c m) (colW ⟨i, hi⟩ W) := by
  have hZV : ∀ a b, Z a b (U * embU T W) = Z a b U := fun a b => dep_fiber T _ (hZd a b) U W
  rw [affF_apply]
  simp only [hZV, coe_mul_embU, mulEmb_col_notin T U W i hi]
  exact subst2 (fun a x => (U : Matrix (Fin d) (Fin d) ℂ) a x.1) (colW ⟨i, hi⟩ W)
    (fun a b => Z a b U (c, m))

theorem fiber_pj (Z : Fin d → Fin d → UG d → Vis d M) (hZd : ∀ a b, DependsOn T (Z a b))
    (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (c : Fin d) (m : M) :
    pj (U * embU T W) i (affF i Z (U * embU T W)) (c, m) =
      ((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i *
        Q3 (ycoef T Z U m) (colW ⟨i, hi⟩ W) := by
  rw [pj_apply]
  simp_rw [fiber_aff T i hi Z hZd U W]
  have h : ∑ b, star (((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) b i) *
      Q2 (Ycoef T Z U b m) (colW ⟨i, hi⟩ W) = Q3 (ycoef T Z U m) (colW ⟨i, hi⟩ W) := by
    simp only [coe_mul_embU, mulEmb_col_notin T U W i hi]
    rw [subst3 (fun (e : Fin d) (x : {l // l ∉ T}) => (U : Matrix (Fin d) (Fin d) ℂ) e x.1)
      (colW ⟨i, hi⟩ W) (fun e => Ycoef T Z U e m)]
    rfl
  rw [h]

theorem fiber_q (cn : ℂ) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZd : ∀ a b, DependsOn T (Z a b))
    (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) (c : Fin d) (m : M) :
    affF i (Zq T cn Z) (U * embU T W) (c, m) =
      ((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i *
        L1 (fun z => cn * trv (ycoef T Z U m) z) (colW ⟨i, hi⟩ W) := by
  have hβ : ∀ b, betaF T cn Z (U * embU T W) b m = betaF T cn Z U b m :=
    fun b => dep_fiber T (fun V => betaF T cn Z V b m) (betaF_dep T cn Z hZd b m) U W
  rw [affF_apply, Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero fun b _ => by
    simp [Zq_apply, Ne.symm ha]) (by simp)]
  simp only [Zq_apply, if_true, hβ, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [coe_mul_embU, mulEmb_col_notin T U W i hi]
  rw [subst1 (fun (b : Fin d) (x : {l // l ∉ T}) => (U : Matrix (Fin d) (Fin d) ℂ) b x.1)
    (colW ⟨i, hi⟩ W) (fun b => betaF T cn Z U b m)]
  congr 1
  funext z
  exact Kid T cn Z U m z

end FiberId


/-! ### Generic L² facts -/

theorem l2sq_nn {E : Type} [NormedAddCommGroup E] (F : UG d → E) : 0 ≤ l2sq F :=
  integral_nonneg fun _ => sq_nonneg _

theorem integrable_resample (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (F : UG d → ℝ)
    (hF : Continuous F) :
    Integrable (fun U => ∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      F (U * embU T W) ∂unitaryHaarMeasure (a := {l // l ∉ T})) (haar d) := by
  have hc : Continuous (Function.uncurry fun (U : UG d)
      (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) => F (U * embU T W)) :=
    hF.comp (continuous_fst.mul ((continuous_embU T).comp continuous_snd))
  exact (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).integral_prod_left

theorem cont_pj (i : Fin d) {F : UG d → Vis d M} (hF : Continuous F) :
    Continuous (fun U => pj U i (F U)) := by
  refine cont_of_coord fun cm => ?_
  have h : (fun U => pj U i (F U) cm) = fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) cm.1 i *
      ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * F U (b, cm.2) := by
    funext U
    exact pj_apply U i (F U) cm.1 cm.2
  rw [h]
  exact (cont_entry cm.1 i).mul (continuous_finset_sum _ fun b _ =>
    (cont_entry b i).star.mul (cont_coord hF (b, cm.2)))

theorem extU_sub (F G : UG d → Vis d M) (A : Matrix (Fin d) (Fin d) ℂ) :
    extU (fun U => F U - G U) A = extU F A - extU G A := by
  unfold extU
  split_ifs <;> simp

theorem kerK_cont (T : Finset (Fin d)) (n : ℕ) (U : UG d) (i : Fin d) :
    Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      kerK n (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a i)
        (fun a => ((U : Matrix (Fin d) (Fin d) ℂ) *
          embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i)) := by
  have he : ∀ a, Continuous (fun W : Matrix.unitaryGroup {l // l ∉ T} ℂ =>
      ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i) :=
    fun a => (cont_entry a i).comp (continuous_const.mul (continuous_embU T))
  unfold kerK
  exact (continuous_const.mul ((continuous_finset_sum _ fun a _ =>
    continuous_const.mul (he a)).norm.pow 2)).sub continuous_const

theorem linProj_sub (S : Finset (Fin d)) (i : Fin d) (F G : UG d → Vis d M)
    (hF : Continuous F) (hG : Continuous G) (U : UG d) :
    linProj S i (fun V => F V - G V) U = linProj S i F U - linProj S i G U := by
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, Finset.notMem_erase i S⟩⟩
  have hint : ∀ H : UG d → Vis d M, Continuous H →
      Integrable (fun W : Matrix.unitaryGroup {l // l ∉ S.erase i} ℂ =>
        ((kerK (d - (S.erase i).card) (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a i)
          (fun a => ((U : Matrix (Fin d) (Fin d) ℂ) *
            embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ)) a i) : ℝ) :
              ℂ) •
          extU H ((U : Matrix (Fin d) (Fin d) ℂ) *
            embC (S.erase i) (W : Matrix {l // l ∉ S.erase i} {l // l ∉ S.erase i} ℂ)))
        (unitaryHaarMeasure (a := {l // l ∉ S.erase i})) := by
    intro H hH
    refine integrable_of_cont ?_
    simp_rw [extU_mul_embC]
    exact (Complex.continuous_ofReal.comp (kerK_cont _ _ U i)).smul
      (hH.comp (continuous_const.mul (continuous_embU _)))
  unfold linProj
  rw [← integral_sub (hint F hF) (hint G hG)]
  congr 1
  funext W
  rw [extU_sub, smul_sub]

theorem bessel (U : UG d) (T : Finset (Fin d)) (v : Fin d → ℂ) :
    ∑ z : {l // l ∉ T}, ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z.1) * v e‖ ^ 2 ≤
      ∑ e, ‖v e‖ ^ 2 := by
  have hU : ∀ e e' : Fin d, ∑ z, (U : Matrix (Fin d) (Fin d) ℂ) e z *
      star ((U : Matrix (Fin d) (Fin d) ℂ) e' z) = if e = e' then 1 else 0 := by
    intro e e'
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) e) e'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.star_apply] using h
  have hfull : ∑ z : Fin d, ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z) * v e‖ ^ 2 =
      ∑ e, ‖v e‖ ^ 2 := by
    have hc : ((∑ z : Fin d, ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z) * v e‖ ^ 2 : ℝ) :
        ℂ) = ((∑ e, ‖v e‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [← star_mul_self_c]
      simp only [star_sum, star_mul', star_star, Finset.sum_mul_sum]
      rw [sum_rot3]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : ∀ e', ∑ z, (U : Matrix (Fin d) (Fin d) ℂ) e z * star (v e) *
          (star ((U : Matrix (Fin d) (Fin d) ℂ) e' z) * v e') =
          star (v e) * v e' * (if e = e' then 1 else 0) := by
        intro e'
        rw [← hU e e', Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
      simp_rw [h1]
      simp
    exact Complex.ofReal_injective hc
  calc ∑ z : {l // l ∉ T}, ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z.1) * v e‖ ^ 2
      = ∑ z ∈ Tᶜ, ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z) * v e‖ ^ 2 :=
        (Finset.sum_subtype (Tᶜ) (fun x => Finset.mem_compl)
          (fun z => ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z) * v e‖ ^ 2)).symm
    _ ≤ ∑ z : Fin d, ‖∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e z) * v e‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ e, ‖v e‖ ^ 2 := hfull

/-! ### The modified coefficients -/

def hatZ (z : UG d → Vis d M) (Z : Fin d → Fin d → UG d → Vis d M) (a b : Fin d) (U : UG d) :
    Vis d M :=
  Z a b U + if a = b then z U else 0

theorem hatZ_cont {z : UG d → Vis d M} {Z : Fin d → Fin d → UG d → Vis d M}
    (hz : Continuous z) (hZ : ∀ a b, Continuous (Z a b)) (a b : Fin d) :
    Continuous (hatZ z Z a b) := by
  unfold hatZ
  by_cases h : a = b
  · simp only [h, if_true]
    exact (hZ b b).add hz
  · simp only [h, if_false, add_zero]
    exact hZ a b

theorem hatZ_dep {T : Finset (Fin d)} {z : UG d → Vis d M} {Z : Fin d → Fin d → UG d → Vis d M}
    (hzd : DependsOn T z) (hZd : ∀ a b, DependsOn T (Z a b)) (a b : Fin d) :
    DependsOn T (hatZ z Z a b) := by
  intro U V h
  simp only [hatZ, hzd U V h, hZd a b U V h]

theorem affF_hatZ (i : Fin d) (z : UG d → Vis d M) (Z : Fin d → Fin d → UG d → Vis d M)
    (U : UG d) :
    z U + ∑ a, ∑ b, ((U : Matrix (Fin d) (Fin d) ℂ) a i *
      star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) • Z a b U = affF i (hatZ z Z) U := by
  simp only [affF, hatZ, smul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_smul, col_norm_c U i, one_smul]

/-- The constant `1/(n+1)`. -/
def cnT (T : Finset (Fin d)) : ℂ := ((((Fintype.card {l // l ∉ T} : ℝ) + 1)⁻¹ : ℝ) : ℂ)

/-! ### The fiber bound -/

set_option maxHeartbeats 1000000 in
theorem fiber_bound (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T) [Nonempty {l // l ∉ T}]
    (hn : 36 ≤ Fintype.card {l // l ∉ T})
    (Z : Fin d → Fin d → UG d → Vis d M) (hZd : ∀ a b, DependsOn T (Z a b)) (U : UG d) :
    ∫ W, ‖pj (U * embU T W) i (affF i Z (U * embU T W)) -
        affF i (Zq T (cnT T) Z) (U * embU T W)‖ ^ 2 ∂unitaryHaarMeasure (a := {l // l ∉ T}) ≤
      2 / ((Fintype.card {l // l ∉ T} : ℝ) + 2) *
        ∫ W, ‖affF i Z (U * embU T W)‖ ^ 2 ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
  have hD : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ‖pj (U * embU T W) i (affF i Z (U * embU T W)) - affF i (Zq T (cnT T) Z) (U * embU T W)‖ ^ 2 =
        ∑ m, ‖Q3 (ycoef T Z U m) (colW ⟨i, hi⟩ W) -
          L1 (fun z => cnT T * trv (ycoef T Z U m) z) (colW ⟨i, hi⟩ W)‖ ^ 2 := by
    intro W
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [PiLp.sub_apply]
    simp_rw [fiber_pj T i hi Z hZd U W, fiber_q T i hi (cnT T) Z hZd U W, ← mul_sub,
      norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul, col_norm (U * embU T W) i, one_mul]
  have hP : ∀ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      ‖affF i Z (U * embU T W)‖ ^ 2 =
        ∑ c, ∑ m, ‖Q2 (Ycoef T Z U c m) (colW ⟨i, hi⟩ W)‖ ^ 2 := by
    intro W
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [fiber_aff T i hi Z hZd U W]
  simp_rw [hD, hP]
  have hL : ∫ W, ∑ m, ‖Q3 (ycoef T Z U m) (colW ⟨i, hi⟩ W) -
          L1 (fun z => cnT T * trv (ycoef T Z U m) z) (colW ⟨i, hi⟩ W)‖ ^ 2
          ∂unitaryHaarMeasure (a := {l // l ∉ T}) =
      ∑ m, ∫ W, ‖Q3 (ycoef T Z U m) (colW ⟨i, hi⟩ W) -
          L1 (fun z => cnT T * trv (ycoef T Z U m) z) (colW ⟨i, hi⟩ W)‖ ^ 2
          ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
    rw [integral_finset_sum]
    intro m _
    exact integrable_of_cont (((cont_Q3 _ _).sub (cont_L1 _ _)).norm.pow 2)
  have hR : ∫ W, ∑ c, ∑ m, ‖Q2 (Ycoef T Z U c m) (colW ⟨i, hi⟩ W)‖ ^ 2
        ∂unitaryHaarMeasure (a := {l // l ∉ T}) =
      ∑ c, ∑ m, ∫ W, ‖Q2 (Ycoef T Z U c m) (colW ⟨i, hi⟩ W)‖ ^ 2
        ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finset_sum]
      intro m _
      exact integrable_of_cont ((cont_Q2 _ _).norm.pow 2)
    · intro c _
      exact integrable_of_cont (continuous_finset_sum _ fun m _ => (cont_Q2 _ _).norm.pow 2)
  rw [hL, hR]
  calc ∑ m, ∫ W, ‖Q3 (ycoef T Z U m) (colW ⟨i, hi⟩ W) -
          L1 (fun z => cnT T * trv (ycoef T Z U m) z) (colW ⟨i, hi⟩ W)‖ ^ 2
          ∂unitaryHaarMeasure (a := {l // l ∉ T})
      ≤ ∑ m : M, 2 * ((Fintype.card {l // l ∉ T} : ℝ) * ((Fintype.card {l // l ∉ T} : ℝ) + 1) *
          ((Fintype.card {l // l ∉ T} : ℝ) + 2))⁻¹ *
          ∑ a, ∑ b, ∑ c, ‖ycoef T Z U m a b c‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => fib_D3 hn ⟨i, hi⟩ (ycoef T Z U m)
    _ ≤ ∑ m : M, 2 * ((Fintype.card {l // l ∉ T} : ℝ) * ((Fintype.card {l // l ∉ T} : ℝ) + 1) *
          ((Fintype.card {l // l ∉ T} : ℝ) + 2))⁻¹ *
          ∑ a, ∑ b, ∑ e, ‖Ycoef T Z U e m a b‖ ^ 2 := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          bessel U T (fun e => Ycoef T Z U e m a b)
    _ = 2 / ((Fintype.card {l // l ∉ T} : ℝ) + 2) * ∑ c, ∑ m,
          ((Fintype.card {l // l ∉ T} : ℝ) * ((Fintype.card {l // l ∉ T} : ℝ) + 1))⁻¹ *
            ∑ a, ∑ b, ‖Ycoef T Z U c m a b‖ ^ 2 := by
        rw [← Finset.mul_sum, (sum_rot4 (fun e m a b => ‖Ycoef T Z U e m a b‖ ^ 2)).symm]
        simp_rw [← Finset.mul_sum]
        rw [mul_inv ((Fintype.card {l // l ∉ T} : ℝ) * ((Fintype.card {l // l ∉ T} : ℝ) + 1))
          ((Fintype.card {l // l ∉ T} : ℝ) + 2), div_eq_mul_inv]
        ring
    _ ≤ 2 / ((Fintype.card {l // l ∉ T} : ℝ) + 2) * ∑ c, ∑ m,
          ∫ W, ‖Q2 (Ycoef T Z U c m) (colW ⟨i, hi⟩ W)‖ ^ 2
            ∂unitaryHaarMeasure (a := {l // l ∉ T}) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun m _ => fib_Q2 hn ⟨i, hi⟩ _) (by positivity)

/-! ### Assembly of `l6_bound` -/

set_option maxHeartbeats 1000000 in
theorem l6_main (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (f : UG d → Vis d M) (hf : Continuous f) :
    l2 (fun U => pj U i (linProj S i f U) -
        linProj S i (fun U => pj U i (linProj S i f U)) U) ≤ 2 / Real.sqrt d * l2 f := by
  have hiT : i ∉ S.erase i := Finset.notMem_erase i S
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, hiT⟩⟩
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hkd : 400 * S.card ≤ d := by nlinarith
  have hTc : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
  have hnc : Fintype.card {l // l ∉ S.erase i} = d - (S.erase i).card := card_compl_eq _
  have hn36 : 36 ≤ Fintype.card {l // l ∉ S.erase i} := by rw [hnc, hTc]; omega
  have hdn : d ≤ 2 * Fintype.card {l // l ∉ S.erase i} + 4 := by rw [hnc, hTc]; omega
  obtain ⟨z, Z, hz, hZ, hzd, hZd, hR⟩ := linProj_range S i f hf
  have hφ : linProj S i f = affF i (hatZ z Z) := by
    rw [hR]; funext U; exact affF_hatZ i z Z U
  have hZc : ∀ a b, Continuous (hatZ z Z a b) := hatZ_cont hz hZ
  have hZd' : ∀ a b, DependsOn (S.erase i) (hatZ z Z a b) := hatZ_dep hzd hZd
  have hφc : Continuous (affF i (hatZ z Z)) := cont_affF i _ hZc
  have hφf : l2sq (affF i (hatZ z Z)) ≤ l2sq f := by
    have h := (linProj_idem_pythag S i f hf).2
    rw [hφ] at h
    linarith [l2sq_nn (fun U => f U - affF i (hatZ z Z) U)]
  rw [hφ]
  have hgc : Continuous (fun U => pj U i (affF i (hatZ z Z) U)) := cont_pj i hφc
  have hqc : Continuous (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z))) :=
    cont_affF i _ (Zq_cont _ _ _ hZc)
  have hqfix : linProj S i (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z))) =
      affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) := by
    have h := linProj_fix_affine S i (fun _ => 0) (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z))
      continuous_const (Zq_cont _ _ _ hZc) (fun _ _ _ => rfl) (Zq_dep _ _ _ hZd')
    have he : (fun U : UG d => (fun _ => (0 : Vis d M)) U + ∑ a, ∑ b,
        ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) •
          Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z) a b U) =
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) := by
      funext U
      rw [zero_add]
      rfl
    rw [he] at h
    exact h
  have hbest : l2sq (fun U => pj U i (affF i (hatZ z Z) U) -
        linProj S i (fun U => pj U i (affF i (hatZ z Z) U)) U) ≤
      l2sq (fun U => pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U) := by
    have hpy := (linProj_idem_pythag S i (fun U => pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U) (hgc.sub hqc)).2
    have hlin : linProj S i (fun U => pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U) =
        fun U => linProj S i (fun U => pj U i (affF i (hatZ z Z) U)) U -
          affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U := by
      funext U
      rw [linProj_sub S i _ _ hgc hqc U, hqfix]
    rw [hlin] at hpy
    have heq : (fun U => pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U -
        (linProj S i (fun U => pj U i (affF i (hatZ z Z) U)) U -
          affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U)) =
        fun U => pj U i (affF i (hatZ z Z) U) -
          linProj S i (fun U => pj U i (affF i (hatZ z Z) U)) U := by
      funext U
      abel
    rw [heq] at hpy
    linarith [l2sq_nn (fun U => linProj S i (fun U => pj U i (affF i (hatZ z Z) U)) U -
      affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U)]
  have hmain : l2sq (fun U => pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U) ≤
      2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2) * l2sq (affF i (hatZ z Z)) := by
    simp only [l2sq]
    rw [integral_resample_aux (S.erase i) (fun U => ‖pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U‖ ^ 2) ((hgc.sub hqc).norm.pow 2),
      integral_resample_aux (S.erase i) (fun U => ‖affF i (hatZ z Z) U‖ ^ 2) (hφc.norm.pow 2),
      ← integral_const_mul]
    refine integral_mono (integrable_resample (S.erase i) (fun U => ‖pj U i (affF i (hatZ z Z) U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z Z)) U‖ ^ 2) ((hgc.sub hqc).norm.pow 2))
      ((integrable_resample (S.erase i) (fun U => ‖affF i (hatZ z Z) U‖ ^ 2)
        (hφc.norm.pow 2)).const_mul _) fun U => ?_
    exact fiber_bound (S.erase i) i hiT hn36 (hatZ z Z) hZd' U
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hc4 : 2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2) ≤ (2 / Real.sqrt d) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd0.le, div_le_div_iff₀ (by positivity) hd0]
    have : (d : ℝ) ≤ 2 * (Fintype.card {l // l ∉ S.erase i} : ℝ) + 4 := by exact_mod_cast hdn
    nlinarith
  have hfin : l2sq (fun U => pj U i (affF i (hatZ z Z) U) -
        linProj S i (fun U => pj U i (affF i (hatZ z Z) U)) U) ≤
      (2 / Real.sqrt d) ^ 2 * l2sq f :=
    hbest.trans (hmain.trans (mul_le_mul hc4 hφf (l2sq_nn _) (by positivity)))
  unfold l2
  rw [show 2 / Real.sqrt d * Real.sqrt (l2sq f) = Real.sqrt ((2 / Real.sqrt d) ^ 2 * l2sq f) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt hfin


/-! ### The `D`-part bound as a lemma -/

theorem l2sq_D_le (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T) [Nonempty {l // l ∉ T}]
    (hn : 36 ≤ Fintype.card {l // l ∉ T}) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZc : ∀ a b, Continuous (Z a b)) (hZd : ∀ a b, DependsOn T (Z a b)) :
    l2sq (fun U => pj U i (affF i Z U) - affF i (Zq T (cnT T) Z) U) ≤
      2 / ((Fintype.card {l // l ∉ T} : ℝ) + 2) * l2sq (affF i Z) := by
  have hφc : Continuous (affF i Z) := cont_affF i Z hZc
  have hgc : Continuous (fun U => pj U i (affF i Z U)) := cont_pj i hφc
  have hqc : Continuous (affF i (Zq T (cnT T) Z)) := cont_affF i _ (Zq_cont T _ Z hZc)
  simp only [l2sq]
  rw [integral_resample_aux T (fun U => ‖pj U i (affF i Z U) - affF i (Zq T (cnT T) Z) U‖ ^ 2)
      ((hgc.sub hqc).norm.pow 2),
    integral_resample_aux T (fun U => ‖affF i Z U‖ ^ 2) (hφc.norm.pow 2), ← integral_const_mul]
  refine integral_mono (integrable_resample T (fun U => ‖pj U i (affF i Z U) -
      affF i (Zq T (cnT T) Z) U‖ ^ 2) ((hgc.sub hqc).norm.pow 2))
    ((integrable_resample T (fun U => ‖affF i Z U‖ ^ 2) (hφc.norm.pow 2)).const_mul _) fun U => ?_
  exact fiber_bound T i hi hn Z hZd U

/-! ### Orthogonality of the decomposition -/

theorem affF_Zq_apply (i : Fin d) (T : Finset (Fin d)) (cn : ℂ)
    (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) (c : Fin d) (m : M) :
    affF i (Zq T cn Z) U (c, m) = (U : Matrix (Fin d) (Fin d) ℂ) c i *
      ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * betaF T cn Z U b m := by
  rw [affF_apply, Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero fun b _ => by
    simp [Zq_apply, Ne.symm ha]) (by simp)]
  simp only [Zq_apply, if_true, mul_assoc, ← Finset.mul_sum]

theorem col_norm_c' (U : UG d) (i : Fin d) :
    ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * (U : Matrix (Fin d) (Fin d) ℂ) b i = 1 := by
  rw [← col_norm_c U i]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem pj_affF_Zq (i : Fin d) (T : Finset (Fin d)) (cn : ℂ)
    (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) :
    pj U i (affF i (Zq T cn Z) U) = affF i (Zq T cn Z) U := by
  ext ⟨c, m⟩
  rw [pj_apply, affF_Zq_apply]
  congr 1
  simp_rw [affF_Zq_apply, ← mul_assoc, ← Finset.sum_mul, col_norm_c' U i, one_mul]

theorem pj_sub (U : UG d) (i : Fin d) (v w : Vis d M) : pj U i (v - w) = pj U i v - pj U i w := by
  ext ⟨c, m⟩
  simp only [PiLp.sub_apply, pj_apply, mul_sub, Finset.sum_sub_distrib]

theorem fiber_inner (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T)
    (Z₁ Z₂ : Fin d → Fin d → UG d → Vis d M)
    (hZ₁d : ∀ a b, DependsOn T (Z₁ a b)) (hZ₂d : ∀ a b, DependsOn T (Z₂ a b))
    (U : UG d) (W : Matrix.unitaryGroup {l // l ∉ T} ℂ) :
    inner ℂ (affF i (Zq T (cnT T) Z₁) (U * embU T W))
      (pj (U * embU T W) i (affF i Z₂ (U * embU T W)) -
        affF i (Zq T (cnT T) Z₂) (U * embU T W)) =
    ∑ m, star (L1 (fun z => cnT T * trv (ycoef T Z₁ U m) z) (colW ⟨i, hi⟩ W)) *
      (Q3 (ycoef T Z₂ U m) (colW ⟨i, hi⟩ W) -
        L1 (fun z => cnT T * trv (ycoef T Z₂ U m) z) (colW ⟨i, hi⟩ W)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [PiLp.sub_apply, RCLike.inner_apply', fiber_pj T i hi Z₂ hZ₂d U W,
    fiber_q T i hi (cnT T) Z₁ hZ₁d U W, fiber_q T i hi (cnT T) Z₂ hZ₂d U W]
  calc ∑ c, ∑ m, (starRingEnd ℂ) (((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i *
          L1 (fun z => cnT T * trv (ycoef T Z₁ U m) z) (colW ⟨i, hi⟩ W)) *
        (((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i *
            Q3 (ycoef T Z₂ U m) (colW ⟨i, hi⟩ W) -
          ((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i *
            L1 (fun z => cnT T * trv (ycoef T Z₂ U m) z) (colW ⟨i, hi⟩ W))
      = ∑ c, (star (((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i) *
          ((U * embU T W : UG d) : Matrix (Fin d) (Fin d) ℂ) c i) *
          ∑ m, star (L1 (fun z => cnT T * trv (ycoef T Z₁ U m) z) (colW ⟨i, hi⟩ W)) *
            (Q3 (ycoef T Z₂ U m) (colW ⟨i, hi⟩ W) -
              L1 (fun z => cnT T * trv (ycoef T Z₂ U m) z) (colW ⟨i, hi⟩ W)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Complex.star_def, map_mul]
        ring
    _ = _ := by rw [← Finset.sum_mul, col_norm_c' (U * embU T W) i, one_mul]

theorem orth_qD (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T) [Nonempty {l // l ∉ T}]
    (hn : 36 ≤ Fintype.card {l // l ∉ T}) (Z₁ Z₂ : Fin d → Fin d → UG d → Vis d M)
    (hZ₁c : ∀ a b, Continuous (Z₁ a b)) (hZ₁d : ∀ a b, DependsOn T (Z₁ a b))
    (hZ₂c : ∀ a b, Continuous (Z₂ a b)) (hZ₂d : ∀ a b, DependsOn T (Z₂ a b)) :
    ∫ U, inner ℂ (affF i (Zq T (cnT T) Z₁) U)
      (pj U i (affF i Z₂ U) - affF i (Zq T (cnT T) Z₂) U) ∂haar d = 0 := by
  have hcont : Continuous (fun U => inner ℂ (affF i (Zq T (cnT T) Z₁) U)
      (pj U i (affF i Z₂ U) - affF i (Zq T (cnT T) Z₂) U)) :=
    (cont_affF i _ (Zq_cont T _ Z₁ hZ₁c)).inner
      ((cont_pj i (cont_affF i Z₂ hZ₂c)).sub (cont_affF i _ (Zq_cont T _ Z₂ hZ₂c)))
  rw [integral_resample_aux T _ hcont]
  have h0 : ∀ U : UG d, ∫ W, inner ℂ (affF i (Zq T (cnT T) Z₁) (U * embU T W))
      (pj (U * embU T W) i (affF i Z₂ (U * embU T W)) -
        affF i (Zq T (cnT T) Z₂) (U * embU T W)) ∂unitaryHaarMeasure (a := {l // l ∉ T}) = 0 := by
    intro U
    simp_rw [fiber_inner T i hi Z₁ Z₂ hZ₁d hZ₂d U]
    rw [integral_finset_sum]
    · exact Finset.sum_eq_zero fun m _ => fib_orth hn ⟨i, hi⟩ _ _
    · intro m _
      exact integrable_of_cont ((cont_L1 _ _).star.mul ((cont_Q3 _ _).sub (cont_L1 _ _)))
  simp_rw [h0]
  simp

/-! ### The bound on `L D` -/

theorem amgm_le (c x y : ℝ) (hc : 0 < c) : x * y ≤ (c * x ^ 2 + y ^ 2 / c) / 2 := by
  have h1 : (c * x ^ 2 + y ^ 2 / c) / 2 - x * y = (c * x - y) ^ 2 / (2 * c) := by
    field_simp
    ring
  have h2 : 0 ≤ (c * x - y) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem l2sq_eq_re (F : UG d → Vis d M) : ((l2sq F : ℝ) : ℂ) = l2inner F F := by
  simp only [l2sq, l2inner]
  rw [← integral_complex_ofReal]
  congr 1
  funext U
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem l2sq_LD_le (S : Finset (Fin d)) (i : Fin d) [Nonempty {l // l ∉ S.erase i}]
    (hn : 36 ≤ Fintype.card {l // l ∉ S.erase i}) (Z : Fin d → Fin d → UG d → Vis d M)
    (hZc : ∀ a b, Continuous (Z a b)) (hZd : ∀ a b, DependsOn (S.erase i) (Z a b)) :
    l2sq (linProj S i (fun U => pj U i (affF i Z U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) Z) U)) ≤
      (2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2)) ^ 2 * l2sq (affF i Z) := by
  have hiT : i ∉ S.erase i := Finset.notMem_erase i S
  have hc0 : (0 : ℝ) < 2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2) := by positivity
  have hφc : Continuous (affF i Z) := cont_affF i Z hZc
  have hqc : Continuous (affF i (Zq (S.erase i) (cnT (S.erase i)) Z)) :=
    cont_affF i _ (Zq_cont _ _ _ hZc)
  have hDc : Continuous (fun U => pj U i (affF i Z U) -
      affF i (Zq (S.erase i) (cnT (S.erase i)) Z) U) := (cont_pj i hφc).sub hqc
  have hD := l2sq_D_le (S.erase i) i hiT hn Z hZc hZd
  have horth0 := fun (H : Fin d → Fin d → UG d → Vis d M)
    (hHc : ∀ a b, Continuous (H a b)) (hHd : ∀ a b, DependsOn (S.erase i) (H a b)) =>
    orth_qD (S.erase i) i hiT hn H Z hHc hHd hZc hZd
  have hpD0 : ∀ U, pj U i (pj U i (affF i Z U) - affF i (Zq (S.erase i) (cnT (S.erase i)) Z) U) =
      pj U i (affF i Z U) - affF i (Zq (S.erase i) (cnT (S.erase i)) Z) U := by
    intro U
    rw [pj_sub, pj_pj, if_pos rfl, pj_affF_Zq]
  generalize hDdef : (fun U => pj U i (affF i Z U) -
      affF i (Zq (S.erase i) (cnT (S.erase i)) Z) U) = D at hDc hD
  have hpD : ∀ U, pj U i (D U) = D U := by
    intro U; rw [← hDdef]; exact hpD0 U
  have hhc : Continuous (linProj S i D) := linProj_continuous S i D hDc
  obtain ⟨z', Z', hz', hZ', hzd', hZd', hR'⟩ := linProj_range S i D hDc
  have hH : linProj S i D = affF i (hatZ z' Z') := by
    rw [hR']; funext U; exact affF_hatZ i z' Z' U
  have hHc : ∀ a b, Continuous (hatZ z' Z' a b) := hatZ_cont hz' hZ'
  have hHd : ∀ a b, DependsOn (S.erase i) (hatZ z' Z' a b) := hatZ_dep hzd' hZd'
  have hDH0 := l2sq_D_le (S.erase i) i hiT hn (hatZ z' Z') hHc hHd
  have hDH : l2sq (fun U => pj U i (affF i (hatZ z' Z') U) -
      affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) ≤
      2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2) * l2sq (linProj S i D) := by
    rw [hH]; exact hDH0
  have hqHc : Continuous (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z'))) :=
    cont_affF i _ (Zq_cont _ _ _ hHc)
  have hDHc : Continuous (fun U => pj U i (affF i (hatZ z' Z') U) -
      affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) :=
    (cont_pj i (cont_affF i _ hHc)).sub hqHc
  -- `⟨h, h⟩ = ⟨D, h⟩`
  have hidem := (linProj_idem_pythag S i D hDc).1
  have hself : l2inner (linProj S i D) (linProj S i D) = l2inner D (linProj S i D) := by
    rw [linProj_selfAdjoint S i D (linProj S i D) hDc hhc, hidem]
  have hpt : ∀ U, inner ℂ (D U) (linProj S i D U) =
      inner ℂ (D U) (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) +
      inner ℂ (D U) (pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) := by
    intro U
    rw [← inner_add_right]
    have e : affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U +
        (pj U i (affF i (hatZ z' Z') U) -
          affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) =
        pj U i (affF i (hatZ z' Z') U) := by abel
    rw [e, ← hpD U, inner_pj_left, hpD U, hH]
  have hzero : ∫ U, inner ℂ (D U) (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U)
      ∂haar d = 0 := by
    have h0 : ∫ U, inner ℂ (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) (D U)
        ∂haar d = 0 := by
      rw [← hDdef]
      exact horth0 (hatZ z' Z') hHc hHd
    calc ∫ U, inner ℂ (D U) (affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) ∂haar d
        = ∫ U, (starRingEnd ℂ) (inner ℂ (affF i (Zq (S.erase i) (cnT (S.erase i))
            (hatZ z' Z')) U) (D U)) ∂haar d := by
          congr 1; funext U; rw [inner_conj_symm]
      _ = (starRingEnd ℂ) (∫ U, inner ℂ (affF i (Zq (S.erase i) (cnT (S.erase i))
            (hatZ z' Z')) U) (D U) ∂haar d) := integral_conj
      _ = 0 := by rw [h0, map_zero]
  have hkey : ((l2sq (linProj S i D) : ℝ) : ℂ) = ∫ U, inner ℂ (D U)
      (pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) ∂haar d := by
    rw [l2sq_eq_re, hself]
    simp only [l2inner]
    simp_rw [hpt]
    rw [integral_add (integrable_of_cont (hDc.inner hqHc)) (integrable_of_cont (hDc.inner hDHc)),
      hzero, zero_add]
  have hre : l2sq (linProj S i D) = ∫ U, RCLike.re (inner ℂ (D U)
      (pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U)) ∂haar d := by
    rw [integral_re (integrable_of_cont (hDc.inner hDHc)), ← hkey]
    simp
  set cc : ℝ := 2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2) with hcc
  have hle : l2sq (linProj S i D) ≤ (cc * l2sq D + l2sq (fun U => pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) / cc) / 2 := by
    rw [hre]
    have i1 : Integrable (fun U => ‖D U‖ ^ 2) (haar d) := integrable_of_cont (hDc.norm.pow 2)
    have i2 : Integrable (fun U => ‖pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U‖ ^ 2) (haar d) :=
      integrable_of_cont (hDHc.norm.pow 2)
    have hsplit : (cc * l2sq D + l2sq (fun U => pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) / cc) / 2 =
        ∫ U, (cc * ‖D U‖ ^ 2 + ‖pj U i (affF i (hatZ z' Z') U) -
          affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U‖ ^ 2 / cc) / 2 ∂haar d := by
      simp only [l2sq]
      rw [integral_div, integral_add (i1.const_mul cc) (i2.div_const cc), integral_const_mul,
        integral_div]
    rw [hsplit]
    refine integral_mono (integrable_of_cont
      (RCLike.continuous_re.comp (hDc.inner hDHc))) ((i1.const_mul cc).add (i2.div_const cc)
        |>.div_const 2) fun U => ?_
    exact (re_inner_le_norm _ _).trans (amgm_le cc _ _ hc0)
  have hcc2 : cc * (cc * l2sq (affF i Z)) + cc * l2sq (linProj S i D) / cc =
      cc ^ 2 * l2sq (affF i Z) + l2sq (linProj S i D) := by
    field_simp
  have h3 : cc * l2sq D + l2sq (fun U => pj U i (affF i (hatZ z' Z') U) -
        affF i (Zq (S.erase i) (cnT (S.erase i)) (hatZ z' Z')) U) / cc ≤
      cc * (cc * l2sq (affF i Z)) + cc * l2sq (linProj S i D) / cc := by
    gcongr
  nlinarith

/-! ### The coefficients of `Γ_S` -/

/-- The product over the labels other than `i`. -/
def prT (S : Finset (Fin d)) (i : Fin d) (U : UG d) (z : Hid d) : ℂ :=
  ∏ l ∈ S.erase i, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
    star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l))

def Gm (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) (U : UG d) : Vis d M :=
  WithLp.toLp 2 (fun c => (d : ℂ) ^ S.card * ∑ z : Hid d,
    (if z.1 i = a ∧ z.2 i = b then w (z, c) * prT S i U z else 0))

theorem Gm_apply (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) (U : UG d)
    (c : Fin d × M) :
    Gm S i w a b U c = (d : ℂ) ^ S.card * ∑ z : Hid d,
      (if z.1 i = a ∧ z.2 i = b then w (z, c) * prT S i U z else 0) := rfl

theorem prT_update1 (S : Finset (Fin d)) (i : Fin d) (U : UG d) (x y : Fin d → Fin d)
    (a : Fin d) : prT S i U (Function.update x i a, y) = prT S i U (x, y) := by
  refine Finset.prod_congr rfl fun l hl => ?_
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem prT_update2 (S : Finset (Fin d)) (i : Fin d) (U : UG d) (x y : Fin d → Fin d)
    (a : Fin d) : prT S i U (x, Function.update y i a) = prT S i U (x, y) := by
  refine Finset.prod_congr rfl fun l hl => ?_
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- Collapsing the sums over the `i`-th labels. -/
theorem sum_Gm (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (F : Fin d → Fin d → ℂ)
    (U : UG d) (c : Fin d × M) :
    ∑ a, ∑ b, F a b * Gm S i w a b U c =
      (d : ℂ) ^ S.card * ∑ z : Hid d, F (z.1 i) (z.2 i) * (w (z, c) * prT S i U z) := by
  simp only [Gm_apply, Finset.mul_sum]
  rw [← sum_rot3]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (z.1 i)]
  · rw [Finset.sum_eq_single (z.2 i)]
    · rw [if_pos ⟨rfl, rfl⟩]; ring
    · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by rw [if_neg (fun h => ha h.1.symm)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gam_eq_affF (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (hi : i ∈ S) :
    gam S w = affF i (Gm S i w) := by
  funext U
  ext c
  rw [affF_apply, sum_Gm]
  simp only [gam, PiLp.toLp_apply]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_prod_erase S _ hi]
  simp only [prT]
  ring

theorem Gm_cont (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) :
    Continuous (Gm S i w a b) := by
  refine cont_of_coord fun c => ?_
  simp only [Gm_apply, prT]
  exact continuous_const.mul (continuous_finset_sum _ fun z _ => continuous_if_const _
    (fun _ => continuous_const.mul (continuous_finset_prod _ fun l _ =>
      (cont_entry _ _).mul (cont_entry _ _).star)) (fun _ => continuous_const))

theorem Gm_dep (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (a b : Fin d) :
    DependsOn (S.erase i) (Gm S i w a b) := by
  intro U V h
  refine PiLp.ext fun c => ?_
  rw [Gm_apply, Gm_apply]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [h l hl (z.1 l), h l hl (z.2 l)]
  · rfl

/-! ### Trace vanishing -/

def updEquiv (i : Fin d) : (Fin d → Fin d) × Fin d ≃ (Fin d → Fin d) × Fin d where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem sum_update_count {R : Type} [AddCommMonoid R] (i : Fin d)
    (H : (Fin d → Fin d) → R) :
    ∑ x : Fin d → Fin d, ∑ a : Fin d, H (Function.update x i a) = d • ∑ x, H x := by
  calc ∑ x : Fin d → Fin d, ∑ a : Fin d, H (Function.update x i a)
      = ∑ p : (Fin d → Fin d) × Fin d, H (updEquiv i p).1 :=
        (Fintype.sum_prod_type (fun p => H (updEquiv i p).1)).symm
    _ = ∑ p : (Fin d → Fin d) × Fin d, H p.1 := Equiv.sum_comp (updEquiv i) (fun q => H q.1)
    _ = d • ∑ x, H x := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.smul_sum]

theorem contrQF_apply' (i : Fin d) (x y : Fin d → Fin d) (c : Fin d) (m : M) (w : Ten d M) :
    contrQF i ((x, y), (c, m)) w = ∑ a : Fin d, w ((Function.update x i a, y), (a, m)) := by
  simp [contrQF]

theorem contrF_apply' (i j : Fin d) (x y : Fin d → Fin d) (c : Fin d × M) (w : Ten d M) :
    contrF i j ((x, y), c) w =
      ∑ a : Fin d, w ((Function.update x i a, Function.update y j a), c) := by
  simp [contrF]

theorem isTL_contrF {S : Finset (Fin d)} {w : Ten d M} (hw : IsTL S w) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∈ S) (z : Idx d M) : contrF i j z w = 0 := by
  have h := (Submodule.mem_inf.mp hw).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h
  exact h i hi j hj z

theorem Gm_qtrace (S : Finset (Fin d)) (i : Fin d) (w : Ten d M)
    (hw : ∀ z : Idx d M, contrQF i z w = 0) (b : Fin d) (U : UG d) (m : M) :
    ∑ a, Gm S i w a b U (a, m) = 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h1 : ∑ a, Gm S i w a b U (a, m) = (d : ℂ) ^ S.card * ∑ y : Fin d → Fin d,
      ∑ x : Fin d → Fin d, (if y i = b then w ((x, y), (x i, m)) * prT S i U (x, y) else 0) := by
    simp only [Gm_apply, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (x i)]
    · by_cases hyb : y i = b
      · rw [if_pos ⟨rfl, hyb⟩, if_pos hyb]
      · rw [if_neg (fun h => hyb h.2), if_neg hyb]
    · intro a _ ha; rw [if_neg]; exact fun h => ha h.1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hy : ∀ y : Fin d → Fin d, ∑ x : Fin d → Fin d,
      (if y i = b then w ((x, y), (x i, m)) * prT S i U (x, y) else 0) = 0 := by
    intro y
    have h2 := sum_update_count i
      (fun x => if y i = b then w ((x, y), (x i, m)) * prT S i U (x, y) else 0)
    have h3 : ∀ x : Fin d → Fin d, ∑ a : Fin d,
        (if y i = b then w ((Function.update x i a, y), ((Function.update x i a) i, m)) *
          prT S i U (Function.update x i a, y) else 0) = 0 := by
      intro x
      simp only [Function.update_self, prT_update1]
      by_cases hyb : y i = b
      · simp only [if_pos hyb]
        rw [← Finset.sum_mul]
        have := hw ((x, y), (0, m))
        rw [contrQF_apply'] at this
        rw [this, zero_mul]
      · simp only [if_neg hyb, Finset.sum_const_zero]
    simp only [h3, Finset.sum_const_zero] at h2
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hd
  simp only [hy, Finset.sum_const_zero, mul_zero]

theorem Gm_trace (S : Finset (Fin d)) (i : Fin d) (w : Ten d M)
    (hw : ∀ z : Idx d M, contrF i i z w = 0) (c : Fin d × M) (U : UG d) :
    ∑ a, Gm S i w a a U c = 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h1 : ∑ a, Gm S i w a a U c = (d : ℂ) ^ S.card * ∑ x : Fin d → Fin d,
      ∑ y : Fin d → Fin d, (if y i = x i then w ((x, y), c) * prT S i U (x, y) else 0) := by
    simp only [Gm_apply, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (x i)]
    · by_cases h : y i = x i
      · rw [if_pos ⟨rfl, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    · intro a _ ha; rw [if_neg]; exact fun h => ha h.1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : ∀ x : Fin d → Fin d, (d : ℂ) * ∑ y : Fin d → Fin d,
      (if y i = x i then w ((x, y), c) * prT S i U (x, y) else 0) =
      ∑ y : Fin d → Fin d, w ((x, Function.update y i (x i)), c) * prT S i U (x, y) := by
    intro x
    rw [← nsmul_eq_mul, ← sum_update_count i]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Function.update_self, prT_update2]
    rw [Finset.sum_eq_single (x i)]
    · rw [if_pos rfl]
    · intro a _ ha; rw [if_neg ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ : (d : ℂ) * ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      w ((x, Function.update y i (x i)), c) * prT S i U (x, y) = 0 := by
    rw [← nsmul_eq_mul, ← sum_update_count i]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [Function.update_self, prT_update1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Finset.sum_mul]
    have := hw ((x, y), c)
    rw [contrF_apply'] at this
    rw [this, zero_mul]
  have h4 : (d : ℂ) * ((d : ℂ) * ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      (if y i = x i then w ((x, y), c) * prT S i U (x, y) else 0)) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hK]
    exact hZ
  have h0 : ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      (if y i = x i then w ((x, y), c) * prT S i U (x, y) else 0) = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h hd
    · exact (mul_eq_zero.mp h).resolve_left hd
  rw [h1, h0, mul_zero]


/-! ### The `q`-part of `Γ_S` -/

theorem sum_Jm (T : Finset (Fin d)) (U : UG d) (X : Fin d → Fin d → ℂ) :
    ∑ e, ∑ a, Jm T U a e * X a e = ∑ a, X a a - ∑ j ∈ T, ∑ e, ∑ a,
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) e j)) *
        X a e := by
  have h1 : ∀ e a, Jm T U a e * X a e = (if a = e then X a e else 0) - ∑ j ∈ T,
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) e j)) *
        X a e := by
    intro e a
    rw [Jm, sub_mul, Finset.sum_mul]
    congr 1
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  · exact (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans Finset.sum_comm

theorem sum_Jm' (T : Finset (Fin d)) (U : UG d) (Y : Fin d → Fin d → ℂ) :
    ∑ a, ∑ a', Jm T U a a' * Y a a' = ∑ a, Y a a - ∑ j ∈ T, ∑ a, ∑ a',
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) a' j)) *
        Y a a' := by
  have h1 : ∀ a a', Jm T U a a' * Y a a' = (if a = a' then Y a a' else 0) - ∑ j ∈ T,
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) a' j)) *
        Y a a' := by
    intro a a'
    rw [Jm, sub_mul, Finset.sum_mul]
    congr 1
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  · exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

theorem betaF_Gm (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (w : Ten d M) (hw : IsQTL S w)
    (cn : ℂ) (U : UG d) (b : Fin d) (m : M) :
    betaF (S.erase i) cn (Gm S i w) U b m = -cn * ∑ j ∈ S.erase i,
      (∑ e, ∑ a, ((U : Matrix (Fin d) (Fin d) ℂ) a j *
          star ((U : Matrix (Fin d) (Fin d) ℂ) e j)) * Gm S i w a b U (e, m) +
        ∑ a, ∑ a', ((U : Matrix (Fin d) (Fin d) ℂ) a j *
          star ((U : Matrix (Fin d) (Fin d) ℂ) a' j)) * Gm S i w a a' U (b, m)) := by
  have hq : ∀ z, contrQF i z w = 0 := fun z => hw.2 i hi z
  have ht : ∀ z, contrF i i z w = 0 := fun z => isTL_contrF hw.1 hi hi z
  rw [betaF, sum_Jm (S.erase i) U (fun a e => Gm S i w a b U (e, m)),
    sum_Jm' (S.erase i) U (fun a a' => Gm S i w a a' U (b, m)),
    Gm_qtrace S i w hq b U m, Gm_trace S i w ht (b, m) U, Finset.sum_add_distrib]
  ring

theorem prod_upd (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (U : UG d)
    (κ2 : Fin d → Fin d) (hκ2 : ∀ l ∈ S.erase i, κ2 l = l) (z : Hid d) :
    ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) (Function.update id i j l) *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) (κ2 l))) =
      ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 i) j *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 i) (κ2 i))) * prT S i U z := by
  rw [← Finset.mul_prod_erase S _ hi, Function.update_self, prT]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), id_eq, hκ2 l hl]

/-- The two evaluations appearing in the `q`-part. -/
def pA (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (j : Fin d) (U : UG d) :
    EuclideanSpace ℂ M :=
  pevQ S (Function.update id i j) id j w U

def pB (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) (j : Fin d) (U : UG d) :
    EuclideanSpace ℂ M :=
  pevQ S (Function.update id i j) (Function.update id i j) i w U

theorem pevA_eq (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (w : Ten d M) (U : UG d) (m : M)
    (j : Fin d) :
    ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * ∑ e, ∑ a,
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) e j)) *
        Gm S i w a b U (e, m) = (d : ℂ) ^ S.card * pA S i w j U m := by
  have h1 : ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * ∑ e, ∑ a,
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) e j)) *
        Gm S i w a b U (e, m) =
      ∑ e, star ((U : Matrix (Fin d) (Fin d) ℂ) e j) * ∑ a, ∑ b,
        ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) *
          Gm S i w a b U (e, m) := by
    simp only [Finset.mul_sum]
    rw [sum_rot3]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1]
  simp_rw [sum_Gm S i w (fun a b => (U : Matrix (Fin d) (Fin d) ℂ) a j *
    star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) U]
  simp only [pA, pevQ, PiLp.toLp_apply]
  simp_rw [prod_upd S i j hi U id (fun l _ => rfl)]
  simp only [Finset.mul_sum, id_eq]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem pevB_eq (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (w : Ten d M) (U : UG d) (m : M)
    (j : Fin d) :
    ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * ∑ a, ∑ a',
      ((U : Matrix (Fin d) (Fin d) ℂ) a j * star ((U : Matrix (Fin d) (Fin d) ℂ) a' j)) *
        Gm S i w a a' U (b, m) = (d : ℂ) ^ S.card * pB S i w j U m := by
  simp_rw [sum_Gm S i w (fun a a' => (U : Matrix (Fin d) (Fin d) ℂ) a j *
    star ((U : Matrix (Fin d) (Fin d) ℂ) a' j)) U]
  simp only [pB, pevQ, PiLp.toLp_apply]
  simp_rw [prod_upd S i j hi U (Function.update id i j)
    (fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), id_eq])]
  simp only [Finset.mul_sum, Function.update_self]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem sum_star_neg (U : UG d) (i : Fin d) (cn : ℂ) (T : Finset (Fin d))
    (A B : Fin d → Fin d → ℂ) :
    ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * (-cn * ∑ j ∈ T, (A j b + B j b)) =
      -cn * ∑ j ∈ T, (∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * A j b +
        ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * B j b) := by
  have hL : ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * (-cn * ∑ j ∈ T, (A j b + B j b)) =
      ∑ b, ∑ j ∈ T, -cn * (star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * A j b +
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * B j b) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hR : -cn * ∑ j ∈ T, (∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * A j b +
        ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * B j b) =
      ∑ j ∈ T, ∑ b, -cn * (star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * A j b +
        star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * B j b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]

theorem contrQ_affF_Zq (i : Fin d) (T : Finset (Fin d)) (cn : ℂ)
    (Z : Fin d → Fin d → UG d → Vis d M) (U : UG d) :
    contrQ U i (affF i (Zq T cn Z) U) = WithLp.toLp 2 (fun m =>
      ∑ b, star ((U : Matrix (Fin d) (Fin d) ℂ) b i) * betaF T cn Z U b m) := by
  ext m
  simp only [contrQ, PiLp.toLp_apply, affF_Zq_apply]
  simp_rw [← mul_assoc, ← Finset.sum_mul, col_norm_c' U i, one_mul]

theorem rho_Gm (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (w : Ten d M) (hw : IsQTL S w)
    (cn : ℂ) (U : UG d) :
    contrQ U i (affF i (Zq (S.erase i) cn (Gm S i w)) U) =
      (-(cn * (d : ℂ) ^ S.card)) • ∑ j ∈ S.erase i, (pA S i w j U + pB S i w j U) := by
  rw [contrQ_affF_Zq]
  ext m
  simp only [PiLp.toLp_apply, betaF_Gm S i hi w hw cn U]
  rw [sum_star_neg U i cn (S.erase i) (fun j b => ∑ e, ∑ a, ((U : Matrix (Fin d) (Fin d) ℂ) a j *
      star ((U : Matrix (Fin d) (Fin d) ℂ) e j)) * Gm S i w a b U (e, m))
    (fun j b => ∑ a, ∑ a', ((U : Matrix (Fin d) (Fin d) ℂ) a j *
      star ((U : Matrix (Fin d) (Fin d) ℂ) a' j)) * Gm S i w a a' U (b, m))]
  simp only [pevA_eq S i hi w U m, pevB_eq S i hi w U m]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Stabilizers of the modified column lists -/

theorem stabCard_upd_le (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) : stabCard ((Function.update id i j) ∘ enumS S) ≤ 2 := by
  obtain ⟨p, hp⟩ : ∃ p, enumS S p = i := ⟨_, enumS_iso_symm S i hi⟩
  obtain ⟨q, hq⟩ : ∃ q, enumS S q = j := ⟨_, enumS_iso_symm S j hj⟩
  apply stabCard_le_two _ p q
  intro x y hxy hc
  simp only [Function.comp_apply] at hc
  by_cases hx : enumS S x = i <;> by_cases hy : enumS S y = i
  · exact absurd (enumS_injective S (hx.trans hy.symm)) hxy
  · rw [hx, Function.update_self, Function.update_of_ne hy, id_eq] at hc
    left
    exact ⟨enumS_injective S (hx.trans hp.symm), enumS_injective S (hc.symm.trans hq.symm)⟩
  · rw [hy, Function.update_self, Function.update_of_ne hx, id_eq] at hc
    right
    exact ⟨enumS_injective S (hc.trans hq.symm), enumS_injective S (hy.trans hp.symm)⟩
  · rw [Function.update_of_ne hx, Function.update_of_ne hy, id_eq, id_eq] at hc
    exact absurd (enumS_injective S hc) hxy

theorem stabCard_snoc_upd_le (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    stabCard (Fin.snoc ((Function.update id i j) ∘ enumS S) i : Fin (S.card + 1) → Fin d) ≤ 2 := by
  obtain ⟨p, hp⟩ : ∃ p, enumS S p = i := ⟨_, enumS_iso_symm S i hi⟩
  obtain ⟨q, hq⟩ : ∃ q, enumS S q = j := ⟨_, enumS_iso_symm S j hj⟩
  have hne : ∀ s, (Function.update id i j) (enumS S s) ≠ i := by
    intro s h
    by_cases hs : enumS S s = i
    · rw [hs, Function.update_self] at h; exact hij h.symm
    · rw [Function.update_of_ne hs, id_eq] at h; exact hs h
  apply stabCard_le_two _ (Fin.castSucc p) (Fin.castSucc q)
  intro x y hxy hc
  rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last y with ⟨y', rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc, Function.comp_apply] at hc
    have hxy' : x' ≠ y' := fun h => hxy (h ▸ rfl)
    by_cases hx : enumS S x' = i <;> by_cases hy : enumS S y' = i
    · exact absurd (enumS_injective S (hx.trans hy.symm)) hxy'
    · rw [hx, Function.update_self, Function.update_of_ne hy, id_eq] at hc
      left
      exact ⟨congrArg Fin.castSucc (enumS_injective S (hx.trans hp.symm)),
        congrArg Fin.castSucc (enumS_injective S (hc.symm.trans hq.symm))⟩
    · rw [hy, Function.update_self, Function.update_of_ne hx, id_eq] at hc
      right
      exact ⟨congrArg Fin.castSucc (enumS_injective S (hc.trans hq.symm)),
        congrArg Fin.castSucc (enumS_injective S (hy.trans hp.symm))⟩
    · rw [Function.update_of_ne hx, Function.update_of_ne hy, id_eq, id_eq] at hc
      exact absurd (enumS_injective S hc) hxy'
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at hc
    exact absurd hc (hne x')
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at hc
    exact absurd hc.symm (hne y')
  · exact absurd rfl hxy

/-! ### `L²` bounds -/

theorem cont_pevQ (S : Finset (Fin d)) (κ1 κ2 : Fin d → Fin d) (κQ : Fin d) (w : Ten d M) :
    Continuous (fun U => pevQ S κ1 κ2 κQ w U) := by
  refine cont_of_coord fun m => ?_
  simp only [pevQ, PiLp.toLp_apply]
  exact continuous_finset_sum _ fun c _ => (cont_entry c κQ).star.mul
    (continuous_finset_sum _ fun z _ => continuous_const.mul
      (continuous_finset_prod _ fun l _ => (cont_entry _ _).mul (cont_entry _ _).star))

theorem l2sq_pevQ_le (S : Finset (Fin d)) (hN : 4 * (S.card + (S.card + 1)) ^ 2 ≤ d)
    (κ1 κ2 : Fin d → Fin d) (κQ : Fin d) (w : Ten d M) (hw : IsQTL S w)
    (h1 : stabCard (κ1 ∘ enumS S) ≤ 2)
    (h2 : stabCard (Fin.snoc (κ2 ∘ enumS S) κQ : Fin (S.card + 1) → Fin d) ≤ 2) :
    (d : ℝ) ^ (S.card + (S.card + 1)) * l2sq (fun U => pevQ S κ1 κ2 κQ w U) ≤ 8 * ‖w‖ ^ 2 := by
  have hsupp := isTL_suppSub hw.1
  have heq : (fun U => pevQ S κ1 κ2 κQ w U) =
      slotEv (κ1 ∘ enumS S) (Fin.snoc (κ2 ∘ enumS S) κQ) (wQ S w) :=
    funext (pevQ_eq_slotEv S κ1 κ2 κQ w hsupp)
  rw [heq]
  have hslot := slot_norm_le (κ1 ∘ enumS S) (Fin.snoc (κ2 ∘ enumS S) κQ) hN (wQ S w)
    (wQ_slotTL S w hw)
  rw [norm_wQ, (toSlot_props S w hw.1).1] at hslot
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hfac : (1 + 4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2 / d) ≤ 2 := by
    have h4 : (4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2) ≤ d := by exact_mod_cast hN
    have : 4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2 / d ≤ 1 := by
      rw [div_le_one hd]; exact h4
    linarith
  have hs1 : (stabCard (κ1 ∘ enumS S) : ℝ) ≤ 2 := by exact_mod_cast h1
  have hs2 : (stabCard (Fin.snoc (κ2 ∘ enumS S) κQ : Fin (S.card + 1) → Fin d) : ℝ) ≤ 2 := by
    exact_mod_cast h2
  calc (d : ℝ) ^ (S.card + (S.card + 1)) *
        l2sq (slotEv (κ1 ∘ enumS S) (Fin.snoc (κ2 ∘ enumS S) κQ) (wQ S w))
      ≤ (stabCard (κ1 ∘ enumS S) : ℝ) *
          stabCard (Fin.snoc (κ2 ∘ enumS S) κQ : Fin (S.card + 1) → Fin d) *
          (1 + 4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2 / d) * ‖w‖ ^ 2 := hslot
    _ ≤ 2 * 2 * 2 * ‖w‖ ^ 2 := by gcongr
    _ = 8 * ‖w‖ ^ 2 := by ring

theorem l2sq_add_le2 (F G : UG d → Vis d M) (hF : Continuous F) (hG : Continuous G) :
    l2sq (fun U => F U + G U) ≤ 2 * l2sq F + 2 * l2sq G := by
  have i1 : Integrable (fun U => ‖F U‖ ^ 2) (haar d) := integrable_of_cont (hF.norm.pow 2)
  have i2 : Integrable (fun U => ‖G U‖ ^ 2) (haar d) := integrable_of_cont (hG.norm.pow 2)
  simp only [l2sq]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono (integrable_of_cont ((hF.add hG).norm.pow 2))
    ((i1.const_mul 2).add (i2.const_mul 2)) fun U => ?_
  show ‖F U + G U‖ ^ 2 ≤ 2 * ‖F U‖ ^ 2 + 2 * ‖G U‖ ^ 2
  have h1 : ‖F U + G U‖ ^ 2 ≤ (‖F U‖ + ‖G U‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖F U‖ - ‖G U‖)]

theorem sq_sum_le_card' (s : Finset (Fin d)) (f : Fin d → ℝ) :
    (∑ j ∈ s, f j) ^ 2 ≤ s.card * ∑ j ∈ s, f j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem l2sq_le_of_pt {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']
    (F : UG d → E) (hF : Continuous F) (C : ℝ) (T : Finset (Fin d))
    (A B : Fin d → UG d → E') (hA : ∀ j, Continuous (A j)) (hB : ∀ j, Continuous (B j))
    (hpt : ∀ U, ‖F U‖ ^ 2 ≤ C * ∑ j ∈ T, (‖A j U‖ ^ 2 + ‖B j U‖ ^ 2)) :
    l2sq F ≤ C * ∑ j ∈ T, (l2sq (A j) + l2sq (B j)) := by
  have hiA : ∀ j, Integrable (fun U => ‖A j U‖ ^ 2) (haar d) :=
    fun j => integrable_of_cont ((hA j).norm.pow 2)
  have hiB : ∀ j, Integrable (fun U => ‖B j U‖ ^ 2) (haar d) :=
    fun j => integrable_of_cont ((hB j).norm.pow 2)
  have hiAB : ∀ j, Integrable (fun U => ‖A j U‖ ^ 2 + ‖B j U‖ ^ 2) (haar d) :=
    fun j => (hiA j).add (hiB j)
  have hiS : Integrable (fun U => ∑ j ∈ T, (‖A j U‖ ^ 2 + ‖B j U‖ ^ 2)) (haar d) :=
    integrable_finset_sum _ fun j _ => hiAB j
  have hiR : Integrable (fun U => C * ∑ j ∈ T, (‖A j U‖ ^ 2 + ‖B j U‖ ^ 2)) (haar d) :=
    hiS.const_mul C
  have hm := integral_mono (integrable_of_cont (hF.norm.pow 2)) hiR hpt
  simp only [l2sq]
  refine hm.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finset_sum _ fun j _ => hiAB j]
  congr 1
  exact Finset.sum_congr rfl fun j _ => integral_add (hiA j) (hiB j)

set_option maxHeartbeats 1000000 in
theorem l2sq_qG_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (w : Ten d M) (hw : IsQTL S w) :
    l2sq (affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w))) ≤
      32 * (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹) ^ 2 *
        ((S.erase i).card : ℝ) ^ 2 / d * ‖w‖ ^ 2 := by
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hN : 4 * (S.card + (S.card + 1)) ^ 2 ≤ d := by nlinarith
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hcR0 : (0 : ℝ) ≤ ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ := by positivity
  have hB : ∀ j ∈ S.erase i, l2sq (pA S i w j) + l2sq (pB S i w j) ≤
      16 * ‖w‖ ^ 2 / (d : ℝ) ^ (S.card + (S.card + 1)) := by
    intro j hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hA := l2sq_pevQ_le S hN (Function.update id i j) id j w hw
      (stabCard_upd_le S i j hi hjS hij)
      (stabCard_snoc_le S.card _ (by simpa using enumS_injective S) j)
    have hB := l2sq_pevQ_le S hN (Function.update id i j) (Function.update id i j) i w hw
      (stabCard_upd_le S i j hi hjS hij) (stabCard_snoc_upd_le S i j hi hjS hij)
    have hpos : (0 : ℝ) < (d : ℝ) ^ (S.card + (S.card + 1)) := by positivity
    rw [le_div_iff₀ hpos]
    have eA : l2sq (pA S i w j) = l2sq (fun U => pevQ S (Function.update id i j) id j w U) := rfl
    have eB : l2sq (pB S i w j) =
        l2sq (fun U => pevQ S (Function.update id i j) (Function.update id i j) i w U) := rfl
    rw [eA, eB]
    nlinarith
  have hcA : ∀ j, Continuous (pA S i w j) := fun j => cont_pevQ S _ _ _ w
  have hcB : ∀ j, Continuous (pB S i w j) := fun j => cont_pevQ S _ _ _ w
  have hpt : ∀ U, ‖affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w)) U‖ ^ 2 ≤
      (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
        (2 * (S.erase i).card) * ∑ j ∈ S.erase i, (‖pA S i w j U‖ ^ 2 + ‖pB S i w j U‖ ^ 2) := by
    intro U
    have e1 : ‖affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w)) U‖ =
        ‖contrQ U i (affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w)) U)‖ := by
      rw [← norm_pj_eq, pj_affF_Zq]
    have hcn : ‖-(cnT (S.erase i) * (d : ℂ) ^ S.card)‖ =
        ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card := by
      rw [norm_neg, norm_mul, cnT, Complex.norm_real, norm_pow, Complex.norm_natCast,
        Real.norm_eq_abs, abs_of_nonneg hcR0]
    rw [e1, rho_Gm S i hi w hw (cnT (S.erase i)) U, norm_smul, hcn, mul_pow]
    have hsum : ‖∑ j ∈ S.erase i, (pA S i w j U + pB S i w j U)‖ ^ 2 ≤
        (2 * (S.erase i).card) * ∑ j ∈ S.erase i, (‖pA S i w j U‖ ^ 2 + ‖pB S i w j U‖ ^ 2) := by
      calc ‖∑ j ∈ S.erase i, (pA S i w j U + pB S i w j U)‖ ^ 2
          ≤ (∑ j ∈ S.erase i, (‖pA S i w j U‖ + ‖pB S i w j U‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ => norm_add_le _ _)) 2
        _ ≤ (S.erase i).card * ∑ j ∈ S.erase i, (‖pA S i w j U‖ + ‖pB S i w j U‖) ^ 2 :=
            sq_sum_le_card' _ _
        _ ≤ (S.erase i).card * ∑ j ∈ S.erase i,
              2 * (‖pA S i w j U‖ ^ 2 + ‖pB S i w j U‖ ^ 2) := by
            gcongr with j hj
            nlinarith [sq_nonneg (‖pA S i w j U‖ - ‖pB S i w j U‖)]
        _ = (2 * (S.erase i).card) * ∑ j ∈ S.erase i,
              (‖pA S i w j U‖ ^ 2 + ‖pB S i w j U‖ ^ 2) := by
            rw [← Finset.mul_sum]; ring
    calc (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
          ‖∑ j ∈ S.erase i, (pA S i w j U + pB S i w j U)‖ ^ 2
        ≤ (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
          ((2 * (S.erase i).card) * ∑ j ∈ S.erase i,
            (‖pA S i w j U‖ ^ 2 + ‖pB S i w j U‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = _ := by ring
  have hqc : Continuous (affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w))) :=
    cont_affF i _ (Zq_cont _ _ _ (Gm_cont S i w))
  have hint : l2sq (affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w))) ≤
      (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
        (2 * (S.erase i).card) * ∑ j ∈ S.erase i, (l2sq (pA S i w j) + l2sq (pB S i w j)) :=
    l2sq_le_of_pt _ hqc _ (S.erase i) (pA S i w) (pB S i w) hcA hcB hpt
  have hsumB : ∑ j ∈ S.erase i, (l2sq (pA S i w j) + l2sq (pB S i w j)) ≤
      (S.erase i).card * (16 * ‖w‖ ^ 2 / (d : ℝ) ^ (S.card + (S.card + 1))) := by
    calc ∑ j ∈ S.erase i, (l2sq (pA S i w j) + l2sq (pB S i w j))
        ≤ ∑ j ∈ S.erase i, 16 * ‖w‖ ^ 2 / (d : ℝ) ^ (S.card + (S.card + 1)) :=
          Finset.sum_le_sum hB
      _ = (S.erase i).card * (16 * ‖w‖ ^ 2 / (d : ℝ) ^ (S.card + (S.card + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc2 : 0 ≤ (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
      (2 * (S.erase i).card) := by positivity
  calc l2sq (affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w)))
      ≤ (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
        (2 * (S.erase i).card) * ∑ j ∈ S.erase i, (l2sq (pA S i w j) + l2sq (pB S i w j)) := hint
    _ ≤ (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹ * (d : ℝ) ^ S.card) ^ 2 *
        (2 * (S.erase i).card) *
          ((S.erase i).card * (16 * ‖w‖ ^ 2 / (d : ℝ) ^ (S.card + (S.card + 1)))) :=
        mul_le_mul_of_nonneg_left hsumB hc2
    _ = 32 * (((Fintype.card {l // l ∉ S.erase i} : ℝ) + 1)⁻¹) ^ 2 *
        ((S.erase i).card : ℝ) ^ 2 / d * ‖w‖ ^ 2 := by
        have hdk : (d : ℝ) ^ (S.card + (S.card + 1)) = (d : ℝ) ^ S.card * (d : ℝ) ^ S.card * d := by
          ring
        rw [hdk]
        field_simp
        ring

/-! ### Assembly of `err_lin_le` -/

theorem linProj_affF_Zq (S : Finset (Fin d)) (i : Fin d) (cn : ℂ)
    (Z : Fin d → Fin d → UG d → Vis d M)
    (hZc : ∀ a b, Continuous (Z a b)) (hZd : ∀ a b, DependsOn (S.erase i) (Z a b)) :
    linProj S i (affF i (Zq (S.erase i) cn Z)) = affF i (Zq (S.erase i) cn Z) := by
  have h := linProj_fix_affine S i (fun _ => 0) (Zq (S.erase i) cn Z) continuous_const
    (Zq_cont _ _ _ hZc) (fun _ _ _ => rfl) (Zq_dep _ _ _ hZd)
  have he : (fun U : UG d => (fun _ => (0 : Vis d M)) U + ∑ a, ∑ b,
      ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) b i)) •
        Zq (S.erase i) cn Z a b U) = affF i (Zq (S.erase i) cn Z) := by
    funext U
    rw [zero_add]
    rfl
  rw [he] at h
  exact h

theorem final_numeric (D n N P Q H W : ℝ) (hD : 0 < D) (hn : 0 ≤ n) (hW : 0 ≤ W)
    (hnD : 3 * D ≤ 4 * (n + 1)) (hND : 400 * N ^ 2 ≤ D)
    (hP : P ≤ 2 * Q + 2 * H)
    (hQ : Q ≤ 32 * ((n + 1)⁻¹) ^ 2 * N ^ 2 / D * W)
    (hH : H ≤ (2 / (n + 2)) ^ 2 * (2 * W)) :
    P ≤ (8 / D) ^ 2 * W := by
  have hn1 : 0 < n + 1 := by linarith
  have hx : (n + 1)⁻¹ ≤ 4 / (3 * D) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hn1 (by positivity)]
    linarith
  have hx0 : 0 ≤ (n + 1)⁻¹ := by positivity
  have hc : 2 / (n + 2) ≤ 2 * (n + 1)⁻¹ := by
    rw [div_le_iff₀ (by linarith)]
    have : (n + 1)⁻¹ * (n + 1) = 1 := inv_mul_cancel₀ hn1.ne'
    nlinarith
  have hc0 : 0 ≤ 2 / (n + 2) := by positivity
  have hN : N ^ 2 / D ≤ 1 / 400 := by
    rw [div_le_div_iff₀ hD (by norm_num)]
    linarith
  have hQ' : Q ≤ 32 * (4 / (3 * D)) ^ 2 * (1 / 400) * W := by
    calc Q ≤ 32 * ((n + 1)⁻¹) ^ 2 * N ^ 2 / D * W := hQ
      _ = 32 * ((n + 1)⁻¹) ^ 2 * (N ^ 2 / D) * W := by ring
      _ ≤ 32 * (4 / (3 * D)) ^ 2 * (1 / 400) * W := by gcongr
  have hH' : H ≤ (2 * (4 / (3 * D))) ^ 2 * (2 * W) := by
    calc H ≤ (2 / (n + 2)) ^ 2 * (2 * W) := hH
      _ ≤ (2 * (n + 1)⁻¹) ^ 2 * (2 * W) := by gcongr
      _ ≤ (2 * (4 / (3 * D))) ^ 2 * (2 * W) := by gcongr
  have hsum : 2 * (32 * (4 / (3 * D)) ^ 2 * (1 / 400) * W) +
      2 * ((2 * (4 / (3 * D))) ^ 2 * (2 * W)) ≤ (8 / D) ^ 2 * W := by
    have e : 2 * (32 * (4 / (3 * D)) ^ 2 * (1 / 400) * W) +
        2 * ((2 * (4 / (3 * D))) ^ 2 * (2 * W)) = (1024 / 3600 + 256 / 9) / D ^ 2 * W := by
      field_simp
      ring
    rw [e, div_pow]
    gcongr
    norm_num
  linarith

theorem err_lin_main (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (w₀ : Ten d M) (hw₀ : IsQTL S w₀) :
    l2 (linProj S i (fun U => pj U i (gam S w₀ U))) ≤ 8 / d * ‖w₀‖ := by
  have hiT : i ∉ S.erase i := Finset.notMem_erase i S
  haveI : Nonempty {l // l ∉ S.erase i} := ⟨⟨i, hiT⟩⟩
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hkd : 400 * S.card ≤ d := by nlinarith
  have hTc : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
  have hnc : Fintype.card {l // l ∉ S.erase i} = d - (S.erase i).card := card_compl_eq _
  have hn36 : 36 ≤ Fintype.card {l // l ∉ S.erase i} := by rw [hnc, hTc]; omega
  have hnd : 3 * d ≤ 4 * (Fintype.card {l // l ∉ S.erase i} + 1) := by rw [hnc, hTc]; omega
  have hTk : 400 * (S.erase i).card ^ 2 ≤ d := by
    have : (S.erase i).card ≤ S.card := Finset.card_erase_le
    have : (S.erase i).card ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hGc := Gm_cont S i w₀
  have hGd := Gm_dep S i w₀
  have hg0 : l2sq (affF i (Gm S i w₀)) ≤ 2 * ‖w₀‖ ^ 2 := by
    rw [← gam_eq_affF S i w₀ hi]
    exact l2sq_gam_le S (by nlinarith) w₀ hw₀.1
  rw [gam_eq_affF S i w₀ hi]
  have hgc : Continuous (fun U => pj U i (affF i (Gm S i w₀) U)) := cont_pj i (cont_affF i _ hGc)
  have hqc : Continuous (affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀))) :=
    cont_affF i _ (Zq_cont _ _ _ hGc)
  have hqfix := linProj_affF_Zq S i (cnT (S.erase i)) (Gm S i w₀) hGc hGd
  have hψ : linProj S i (fun U => pj U i (affF i (Gm S i w₀) U)) = fun U =>
      affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀)) U +
        linProj S i (fun U => pj U i (affF i (Gm S i w₀) U) -
          affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀)) U) U := by
    funext U
    rw [linProj_sub S i _ _ hgc hqc U, hqfix]
    abel
  rw [hψ]
  have hDc : Continuous (fun U => pj U i (affF i (Gm S i w₀) U) -
      affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀)) U) := hgc.sub hqc
  have hhc := linProj_continuous S i _ hDc
  have hsum := l2sq_add_le2 _ _ hqc hhc
  have hh := l2sq_LD_le S i hn36 (Gm S i w₀) hGc hGd
  have hq := l2sq_qG_le S hS i hi w₀ hw₀
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hH : l2sq (linProj S i (fun U => pj U i (affF i (Gm S i w₀) U) -
      affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀)) U)) ≤
      (2 / ((Fintype.card {l // l ∉ S.erase i} : ℝ) + 2)) ^ 2 * (2 * ‖w₀‖ ^ 2) :=
    hh.trans (mul_le_mul_of_nonneg_left hg0 (sq_nonneg _))
  have hfin := final_numeric (d : ℝ) (Fintype.card {l // l ∉ S.erase i} : ℝ)
    ((S.erase i).card : ℝ) _ _ _ (‖w₀‖ ^ 2) hd (by positivity) (by positivity)
    (by exact_mod_cast hnd) (by exact_mod_cast hTk) hsum hq hH
  unfold l2
  calc Real.sqrt (l2sq (fun U => affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀)) U +
        linProj S i (fun U => pj U i (affF i (Gm S i w₀) U) -
          affF i (Zq (S.erase i) (cnT (S.erase i)) (Gm S i w₀)) U) U))
      ≤ Real.sqrt ((8 / (d : ℝ)) ^ 2 * ‖w₀‖ ^ 2) := Real.sqrt_le_sqrt hfin
    _ = 8 / d * ‖w₀‖ := by
        rw [← mul_pow, Real.sqrt_sq (by positivity)]

end

end Indefinite.HMChanceAux

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

open Indefinite.HMChanceAux ComplexConjugate

/-- Resampling the columns outside `T` does not change Haar integrals. -/
theorem integral_resample (T : Finset (Fin d)) [Nonempty {l // l ∉ T}] (F : UG d → ℝ)
    (hF : Continuous F) :
    ∫ U, F U ∂haar d = ∫ U, (∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
      extU F ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ))
        ∂unitaryHaarMeasure (a := {l // l ∉ T})) ∂haar d := by
  simp_rw [extU_mul_embC]
  exact integral_resample_aux T F hF

/-- Moments of a uniform unit vector of the complement. -/
theorem sphere_moments (T : Finset (Fin d)) (i : Fin d) (hi : i ∉ T) (U : UG d) :
    haveI : Nonempty {l // l ∉ T} := ⟨⟨i, hi⟩⟩
    (∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
        ‖∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a i) *
          ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i‖ ^ 2
        ∂unitaryHaarMeasure (a := {l // l ∉ T})) = 1 / ((d - T.card : ℕ) : ℝ) ∧
    (∫ W : Matrix.unitaryGroup {l // l ∉ T} ℂ,
        ‖∑ a, star ((U : Matrix (Fin d) (Fin d) ℂ) a i) *
          ((U : Matrix (Fin d) (Fin d) ℂ) * embC T (W : Matrix {l // l ∉ T} {l // l ∉ T} ℂ)) a i‖ ^ 4
        ∂unitaryHaarMeasure (a := {l // l ∉ T})) =
      2 / (((d - T.card : ℕ) : ℝ) * ((d - T.card : ℕ) + 1)) := by
  haveI : Nonempty {l // l ∉ T} := ⟨⟨i, hi⟩⟩
  simp_rw [inner_col_embC T i hi U]
  rw [moment_two, moment_four, card_compl_eq]
  exact ⟨rfl, rfl⟩

/-- `‖(I - L_i) P_i L_i‖ ≤ 2/√d`. -/
theorem l6_bound (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (f : UG d → Vis d M) (hf : Continuous f) :
    l2 (fun U => pj U i (linProj S i f U) -
        linProj S i (fun U => pj U i (linProj S i f U)) U) ≤ 2 / Real.sqrt d * l2 f :=
  l6_main S hS i hi f hf

/-- A chance repeat of an old label on a `Q`-traceless tensor has norm `O(δ)`. -/
theorem err_l2_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (w₀ : Ten d M) (hw₀ : IsQTL S w₀) :
    l2 (fun U => pj U i (gam S w₀ U)) ≤ 4 / Real.sqrt d * ‖w₀‖ := by
  have hsupp := isTL_suppSub hw₀.1
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hN : 4 * (S.card + (S.card + 1)) ^ 2 ≤ d := by nlinarith
  have hN7 : 4 * (S.card + (S.card + 1)) ^ 2 ≤ 7 * d := by nlinarith
  set s := slotEv (id ∘ enumS S) (Fin.snoc (id ∘ enumS S) i) (wQ S w₀) with hs
  have hpt : ∀ U, ‖pj U i (gam S w₀ U)‖ ^ 2 = ((d : ℝ) ^ S.card) ^ 2 * ‖s U‖ ^ 2 := by
    intro U
    rw [norm_pj_eq, contrQ_gam, pevQ_eq_slotEv S id id i w₀ hsupp U, norm_smul, mul_pow,
      norm_pow, Complex.norm_natCast]
  have hl2 : l2sq (fun U => pj U i (gam S w₀ U)) = ((d : ℝ) ^ S.card) ^ 2 * l2sq s := by
    unfold l2sq
    simp_rw [hpt]
    exact integral_const_mul _ _
  have hslot := slot_norm_le (id ∘ enumS S) (Fin.snoc (id ∘ enumS S) i) hN (wQ S w₀)
    (wQ_slotTL S w₀ hw₀)
  have hst1 : (stabCard (id ∘ enumS S) : ℝ) ≤ 1 := by
    exact_mod_cast stabCard_le_one _ (by simpa using enumS_injective S)
  have hst2 : (stabCard (Fin.snoc (id ∘ enumS S) i : Fin (S.card + 1) → Fin d) : ℝ) ≤ 2 := by
    exact_mod_cast stabCard_snoc_le S.card _ (by simpa using enumS_injective S) i
  rw [norm_wQ, (toSlot_props S w₀ hw₀.1).1] at hslot
  have hfac : (1 + 4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2 / d) ≤ 8 := by
    have h7 : (4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2) ≤ 7 * d := by exact_mod_cast hN7
    have : 4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2 / d ≤ 7 := by
      rw [div_le_iff₀ hdpos]; linarith
    linarith
  have hbound : ((d : ℝ) ^ S.card) ^ 2 * l2sq s ≤ 16 / d * ‖w₀‖ ^ 2 := by
    have h1 : (d : ℝ) ^ (S.card + (S.card + 1)) * l2sq s ≤ 16 * ‖w₀‖ ^ 2 := by
      calc (d : ℝ) ^ (S.card + (S.card + 1)) * l2sq s
          ≤ (stabCard (id ∘ enumS S) : ℝ) * stabCard (Fin.snoc (id ∘ enumS S) i) *
              (1 + 4 * ((S.card + (S.card + 1) : ℕ) : ℝ) ^ 2 / d) * ‖w₀‖ ^ 2 := hslot
        _ ≤ 1 * 2 * 8 * ‖w₀‖ ^ 2 := by gcongr
        _ = 16 * ‖w₀‖ ^ 2 := by ring
    have h2 : (d : ℝ) ^ (S.card + (S.card + 1)) = ((d : ℝ) ^ S.card) ^ 2 * d := by ring
    rw [h2] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]
    linarith
  unfold l2
  rw [hl2]
  have h16 : 16 / (d : ℝ) * ‖w₀‖ ^ 2 = (4 / Real.sqrt d * ‖w₀‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hdpos.le]; norm_num
  rw [h16] at hbound
  calc Real.sqrt (((d : ℝ) ^ S.card) ^ 2 * l2sq s) ≤ Real.sqrt ((4 / Real.sqrt d * ‖w₀‖) ^ 2) :=
        Real.sqrt_le_sqrt hbound
    _ = 4 / Real.sqrt d * ‖w₀‖ := Real.sqrt_sq (by positivity)

/-- Its part linear in `P_i` has norm `O(δ²)`. -/
theorem err_lin_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (w₀ : Ten d M) (hw₀ : IsQTL S w₀) :
    l2 (linProj S i (fun U => pj U i (gam S w₀ U))) ≤ 8 / d * ‖w₀‖ := by
  exact err_lin_main S hS i hi w₀ hw₀

end

end Indefinite.HM
