import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Complex.BigOperators

/-!
# Complex Gaussian moments (sub-project X6)

Tier C module `LAppComplexGauss`.  Plans: Tier C outline Part 5.6 (row
`LAppComplexGauss`) and Part 6 (row X6); spec lower-bound appendix outline §5.1 (`LAppComplexGauss`),
external result E3 of Part 3, and step (1) of `[L16]` in Part 2.B.

Paper: Appendix D (`weights.tex`), subsection "Replacing earlier inputs by a classical parameter"
(`app:gaussian-moments`, table `eq:moments`), reused in Appendix E (`sampling.tex`, `eq:deriv`,
`eq:gen`).  There the earlier inputs are represented through the Gaussian resolution of the
symmetric subspace, `Π_sym = ∫ g^{⊗k} (g^{⊗k})† / k! dμ(g)`, where `μ` is the law of a standard
complex Gaussian vector (`E |g_x|² = 1`).  This module supplies the scalar facts behind it; the
consumer is `LAppGaussRes` (the compression `𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ`), and through it
`LAppGaussMoments` and `LAppGaussMGF`.

* `cgauss` : the standard complex Gaussian on `ℂ`, density `π⁻¹ e^{-|z|²}` with respect to
  Lebesgue measure; `cgaussPi ι` : the i.i.d. product on `ι → ℂ`.  Both are probability measures.
* One-dimensional moments `E z^a z̄^b = δ_{ab} a!` (`cgauss_moment`) and their exponentially
  weighted versions `E e^{s|z|²} z^a z̄^b = δ_{ab} a! (1-s)^{-(a+1)}` for `s < 1`
  (`cgauss_weighted_moment`, `cgauss_weighted_mgf`).
* Products over independent coordinates (`cgaussPi_weighted_monomial`, `cgaussPi_monomial`), also
  in the forms `cgaussPi_monomial'` and `cgaussPi_exp_sum_monomial`, which match the entries
  `f(g) ⟨n|q(g)⟩⟨q(g)|m⟩` of `𝒯` (with `⟨n|q(g)⟩ = ∏ₓ g_x^{n_x} / √(n_x!)`).
* Integrability of every function bounded by `C e^{s‖g‖²} (1 + ‖g‖²)^m` with `s < 1`
  (`integrable_cgaussPi_of_norm_le`, and `integrable_cgaussPi_of_norm_le_poly` for `s = 0`), with
  the monomial bound `cgauss_norm_monomial_le`; the integrands above are integrable
  (`integrable_cgaussPi_weighted_monomial`, `integrable_cgaussPi_monomial'`,
  `integrable_cgaussPi_exp_sum_monomial`).
* Unitary invariance `(cgaussPi ι).map (W *ᵥ ·) = cgaussPi ι` (`cgaussPi_map_unitary`), its
  measure-preserving and integral forms (`measurePreserving_cgaussPi_mulVec`,
  `integral_cgaussPi_comp_mulVec`), used for the equivariance of `𝒯`.

Conventions.  `ι → ℂ` carries the sup norm, so the Euclidean squared norm is always written
`∑ x, ‖g x‖ ^ 2`.  Moments are complex-valued Bochner integrals; `conj` is `starRingEnd ℂ`.

Suggested routes for the proofs.  Mass one and the radial integrals:
`Complex.integral_rpow_mul_exp_neg_mul_rpow` (with `p = 2`) and `Real.Gamma_nat_eq_factorial`;
the angular integral of `e^{i(a-b)θ}` through `Complex.integral_comp_polarCoord_symm`.  Products:
`MeasureTheory.integral_fintype_prod_eq_prod` and `MeasureTheory.Integrable.fintype_prod`.
Integrability: `(1 + t)^m e^{st} ≤ C' e^{s't}` with `s' = (1 + s)/2 < 1`, and
`e^{s' ∑ₓ |g_x|²} = ∏ₓ e^{s'|g_x|²}`.  Unitary invariance: `cgaussPi_eq_withDensity`, invariance of
`∑ₓ ‖g x‖²` under `W`, and `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` with
`LinearMap.det_restrictScalars` (`|det_ℝ W| = |det W|² = 1`).
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate
open scoped Nat Matrix

noncomputable section

/-! ### The measures -/

/-- The standard complex Gaussian measure on `ℂ`: density `π⁻¹ e^{-|z|²}` with respect to
Lebesgue measure, so that `E |z|² = 1`. -/
def cgauss : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))

/-- The law of a standard complex Gaussian vector with independent coordinates indexed by `ι`
(the paper's `μ`; for an `h × h` matrix `g` take `ι = Fin h × Fin h`, or `Fin (h * h)`). -/
def cgaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ => cgauss

theorem cgaussPi_eq (ι : Type*) [Fintype ι] :
    cgaussPi ι = Measure.pi fun _ : ι => cgauss := rfl

namespace LAppComplexGaussAux

/-- The radial integral `∫ |z|^n e^{-c|z|²} dz = π c^{-(n+2)/2} Γ((n+2)/2)` (Lebesgue measure). -/
theorem integral_norm_pow_mul_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂ, ‖z‖ ^ n * Real.exp (-c * ‖z‖ ^ 2) =
      Real.pi * c ^ (-((n : ℝ) + 2) / 2) * Real.Gamma (((n : ℝ) + 2) / 2) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) (b := c)
    (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hc
  have e : ∀ z : ℂ, ‖z‖ ^ (n : ℝ) * Real.exp (-c * ‖z‖ ^ (2 : ℝ)) =
      ‖z‖ ^ n * Real.exp (-c * ‖z‖ ^ 2) := fun z => by
    rw [Real.rpow_natCast, Real.rpow_two]
  simp_rw [e] at h
  rw [h]
  ring

/-- The radial integrands `|z|^n e^{-c|z|²}` are Lebesgue integrable (their integral is
positive). -/
theorem integrable_norm_pow_mul_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ => ‖z‖ ^ n * Real.exp (-c * ‖z‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_norm_pow_mul_exp_neg n hc]
  have h1 : 0 < Real.Gamma (((n : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  exact (mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hc _)) h1).ne'

/-- Even radial moments: `∫ |z|^{2k} e^{-c|z|²} dz = π c^{-(k+1)} k!`. -/
theorem integral_norm_pow_two_mul_exp_neg (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-c * ‖z‖ ^ 2) =
      Real.pi * c ^ (-((k : ℤ) + 1)) * (k ! : ℝ) := by
  rw [integral_norm_pow_mul_exp_neg (2 * k) hc]
  have e1 : (((2 * k : ℕ) : ℝ) + 2) / 2 = (k : ℝ) + 1 := by push_cast; ring
  have e2 : -(((2 * k : ℕ) : ℝ) + 2) / 2 = ((-((k : ℤ) + 1) : ℤ) : ℝ) := by push_cast; ring
  rw [e1, e2, Real.rpow_intCast, Real.Gamma_nat_eq_factorial]

/-- The Gaussian integral over `ℂ`: `∫ e^{-|z|²} dz = π`. -/
theorem integral_exp_neg_norm_sq : ∫ z : ℂ, Real.exp (-‖z‖ ^ 2) = Real.pi := by
  have h := integral_norm_pow_two_mul_exp_neg 0 one_pos
  simp only [mul_zero, pow_zero, one_mul, neg_mul, one_zpow, Nat.factorial_zero, Nat.cast_one,
    mul_one] at h
  exact h

theorem integrable_exp_neg_norm_sq : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
  have h := integrable_norm_pow_mul_exp_neg 0 one_pos
  simp only [pow_zero, one_mul, neg_mul] at h
  exact h

end LAppComplexGaussAux

/-- `cgauss` has total mass one: `∫ π⁻¹ e^{-|z|²} dz = 1`. -/
theorem isProbabilityMeasure_cgauss : IsProbabilityMeasure cgauss := by
  constructor
  have hint : Integrable (fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) :=
    LAppComplexGaussAux.integrable_exp_neg_norm_sq.const_mul _
  rw [cgauss, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z => (by positivity : (0 : ℝ) ≤ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))),
    integral_const_mul, LAppComplexGaussAux.integral_exp_neg_norm_sq,
    inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

instance instIsProbabilityMeasureCgauss : IsProbabilityMeasure cgauss :=
  isProbabilityMeasure_cgauss

instance instIsProbabilityMeasureCgaussPi {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (cgaussPi ι) := by
  rw [cgaussPi_eq]
  infer_instance

/-- Integrals against `cgauss` are Lebesgue integrals against the density `π⁻¹ e^{-|z|²}`
(for every `f`, integrable or not). -/
theorem integral_cgauss_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂cgauss = ∫ z, (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) • f z := by
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
    fun_prop
  rw [cgauss, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal
    (show (0 : ℝ) ≤ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) by positivity)]

/-! ### One complex coordinate -/

namespace LAppComplexGaussAux

/-- Real weighted radial functions `e^{s|z|²} |z|^n` are `cgauss`-integrable for `s < 1`. -/
theorem integrable_cgauss_exp_mul_norm_pow {s : ℝ} (hs : s < 1) (n : ℕ) :
    Integrable (fun z : ℂ => Real.exp (s * ‖z‖ ^ 2) * ‖z‖ ^ n) cgauss := by
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
    fun_prop
  rw [cgauss, integrable_withDensity_iff_integrable_smul' hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrable_norm_pow_mul_exp_neg n (sub_pos.2 hs)).const_mul Real.pi⁻¹).congr
    (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)),
    show -(1 - s) * ‖z‖ ^ 2 = -‖z‖ ^ 2 + s * ‖z‖ ^ 2 by ring, Real.exp_add]
  ring

/-- `E e^{s|z|²} |z|^{2k} = k! (1 - s)^{-(k+1)}` for `s < 1`. -/
theorem integral_cgauss_exp_mul_norm_pow_two {s : ℝ} (hs : s < 1) (k : ℕ) :
    ∫ z, Real.exp (s * ‖z‖ ^ 2) * ‖z‖ ^ (2 * k) ∂cgauss =
      (k ! : ℝ) * (1 - s) ^ (-((k : ℤ) + 1)) := by
  rw [integral_cgauss_eq]
  have e : ∀ z : ℂ, (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) •
      (Real.exp (s * ‖z‖ ^ 2) * ‖z‖ ^ (2 * k)) =
      Real.pi⁻¹ * (‖z‖ ^ (2 * k) * Real.exp (-(1 - s) * ‖z‖ ^ 2)) := by
    intro z
    rw [smul_eq_mul, show -(1 - s) * ‖z‖ ^ 2 = -‖z‖ ^ 2 + s * ‖z‖ ^ 2 by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_norm_pow_two_mul_exp_neg k (sub_pos.2 hs), ← mul_assoc,
    ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul, mul_comm]

/-- The angular integral `∫_{-π}^{π} e^{ikθ} dθ = 0` for `k ≠ 0`. -/
theorem integral_exp_int_mul_I_Ioo {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * θ) = 0 := by
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
    integral_exp_mul_complex hc]
  have h1 : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
      Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
    rw [show (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, sub_self, zero_div]

/-- The off-diagonal weighted moments vanish: in polar coordinates the integrand factors as a
radial function times `e^{i(a-b)θ}`, whose angular integral is zero. -/
theorem integral_cgauss_angular {s : ℝ} {a b : ℕ} (hab : a ≠ b) :
    ∫ z, (Real.exp (s * ‖z‖ ^ 2) : ℂ) * z ^ a * conj z ^ b ∂cgauss = 0 := by
  have hexp : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ^ a * Complex.exp (-(θ * Complex.I)) ^ b =
      Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
    intro θ
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : ∀ p : ℝ × ℝ, p.1 • ((Real.pi⁻¹ * Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2)) •
      ((Real.exp (s * ‖Complex.polarCoord.symm p‖ ^ 2) : ℂ) * Complex.polarCoord.symm p ^ a *
        conj (Complex.polarCoord.symm p) ^ b)) =
      (((p.1 * (Real.pi⁻¹ * Real.exp (-p.1 ^ 2)) * Real.exp (s * p.1 ^ 2) : ℝ) : ℂ) *
        (p.1 : ℂ) ^ (a + b)) * Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * p.2) := by
    intro p
    have hn : ‖Complex.polarCoord.symm p‖ ^ 2 = p.1 ^ 2 := by
      rw [Complex.norm_polarCoord_symm, sq_abs]
    have hP : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hPc : conj (Complex.polarCoord.symm p) =
        (p.1 : ℂ) * Complex.exp (-(p.2 * Complex.I)) := by
      rw [hP, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    rw [hPc, hn, hP, ← hexp p.2, Complex.real_smul, Complex.real_smul, mul_pow, mul_pow, pow_add]
    simp only [Complex.ofReal_mul]
    ring
  rw [integral_cgauss_eq, ← Complex.integral_comp_polarCoord_symm,
    integral_congr_ae (ae_of_all _ key), polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul
      (fun r : ℝ => ((r * (Real.pi⁻¹ * Real.exp (-r ^ 2)) * Real.exp (s * r ^ 2) : ℝ) : ℂ) *
        (r : ℂ) ^ (a + b))
      (fun θ : ℝ => Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * θ)),
    integral_exp_int_mul_I_Ioo (k := (a : ℤ) - (b : ℤ)) (by omega), mul_zero]

end LAppComplexGaussAux

/-- Weighted monomials `e^{s|z|²} z^a z̄^b` are integrable for `s < 1`. -/
theorem integrable_cgauss_weighted_monomial {s : ℝ} (hs : s < 1) (a b : ℕ) :
    Integrable (fun z : ℂ => (Real.exp (s * ‖z‖ ^ 2) : ℂ) * z ^ a * conj z ^ b) cgauss := by
  refine (LAppComplexGaussAux.integrable_cgauss_exp_mul_norm_pow hs (a + b)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, pow_add, mul_assoc]

/-- **Weighted moments** of the standard complex Gaussian: for `s < 1`,
`E e^{s|z|²} z^a z̄^b = δ_{ab} a! (1 - s)^{-(a+1)}`. -/
theorem cgauss_weighted_moment {s : ℝ} (hs : s < 1) (a b : ℕ) :
    ∫ z, (Real.exp (s * ‖z‖ ^ 2) : ℂ) * z ^ a * conj z ^ b ∂cgauss =
      if a = b then (a ! : ℂ) * (((1 - s) ^ (-((a : ℤ) + 1)) : ℝ) : ℂ) else 0 := by
  split_ifs with hab
  · subst hab
    have e : ∀ z : ℂ, (Real.exp (s * ‖z‖ ^ 2) : ℂ) * z ^ a * conj z ^ a =
        ((Real.exp (s * ‖z‖ ^ 2) * ‖z‖ ^ (2 * a) : ℝ) : ℂ) := by
      intro z
      rw [mul_assoc, ← mul_pow, Complex.mul_conj', ← pow_mul, Complex.ofReal_mul,
        Complex.ofReal_pow]
    simp_rw [e]
    rw [integral_complex_ofReal, LAppComplexGaussAux.integral_cgauss_exp_mul_norm_pow_two hs a,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  · exact LAppComplexGaussAux.integral_cgauss_angular hab

/-- **Moments** of the standard complex Gaussian (`eq:moments`, [L16](1)):
`E z^a z̄^b = δ_{ab} a!`. -/
theorem cgauss_moment (a b : ℕ) :
    ∫ z, z ^ a * conj z ^ b ∂cgauss = if a = b then (a ! : ℂ) else 0 := by
  simpa using cgauss_weighted_moment (s := 0) zero_lt_one a b

/-- **Gamma MGF** (`[H12]`): `E e^{s|z|²} |z|^{2k} / k! = (1 - s)^{-(k+1)}` for `s < 1`. -/
theorem cgauss_weighted_mgf {s : ℝ} (hs : s < 1) (k : ℕ) :
    ∫ z, Real.exp (s * ‖z‖ ^ 2) * ‖z‖ ^ (2 * k) / (k ! : ℝ) ∂cgauss =
      (1 - s) ^ (-((k : ℤ) + 1)) := by
  rw [integral_div, LAppComplexGaussAux.integral_cgauss_exp_mul_norm_pow_two hs k,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]

/-! ### Independent coordinates -/

/-- A crude polynomial bound for monomials, convenient for integrability:
`|∏ₓ g_x^{a_x}| ≤ (1 + ∑ₓ |g_x|²)^{∑ₓ a_x}`. -/
theorem cgauss_norm_monomial_le {ι : Type*} [Fintype ι] (a : ι → ℕ) (g : ι → ℂ) :
    ‖∏ x, g x ^ a x‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ (∑ x, a x) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun x _ => norm_nonneg _) fun x _ => ?_
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have h1 : ‖g x‖ ^ 2 ≤ ∑ y, ‖g y‖ ^ 2 :=
    Finset.single_le_sum (f := fun y => ‖g y‖ ^ 2) (fun y _ => sq_nonneg ‖g y‖)
      (Finset.mem_univ x)
  nlinarith [sq_nonneg (‖g x‖ - 1), sq_nonneg ‖g x‖, norm_nonneg (g x)]

namespace LAppComplexGaussAux

/-- `(1 + T)^m ≤ m! δ^{-m} e^{δ} e^{δT}` for `δ > 0`, `T ≥ 0` (from `x^m / m! ≤ e^x`). -/
theorem one_add_pow_le_mul_exp {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (1 + T) ^ m ≤ (m ! : ℝ) / δ ^ m * Real.exp δ * Real.exp (δ * T) := by
  have h := Real.pow_div_factorial_le_exp (δ * (1 + T)) (by positivity) m
  have hfac : (0 : ℝ) < m ! := by positivity
  have hδm : 0 < δ ^ m := by positivity
  rw [div_le_iff₀ hfac, mul_pow, show δ * (1 + T) = δ + δ * T by ring, Real.exp_add] at h
  calc (1 + T) ^ m = (δ ^ m * (1 + T) ^ m) / δ ^ m := (mul_div_cancel_left₀ _ hδm.ne').symm
    _ ≤ (Real.exp δ * Real.exp (δ * T) * m !) / δ ^ m := by gcongr
    _ = (m ! : ℝ) / δ ^ m * Real.exp δ * Real.exp (δ * T) := by ring

end LAppComplexGaussAux

/-- **Integrability**: every a.e.-strongly measurable function bounded by
`C e^{s‖g‖²} (1 + ‖g‖²)^m` with `s < 1` (`‖g‖² = ∑ x, ‖g x‖ ^ 2`) is integrable against
`cgaussPi ι`. -/
theorem integrable_cgaussPi_of_norm_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {f : (ι → ℂ) → E} (hf : AEStronglyMeasurable f (cgaussPi ι)) {s C : ℝ} (hs : s < 1)
    {m : ℕ} (hb : ∀ g, ‖f g‖ ≤ C * Real.exp (s * ∑ x, ‖g x‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ m) :
    Integrable f (cgaussPi ι) := by
  -- dominate by `|C| K e^{s'‖g‖²} = |C| K ∏ₓ e^{s'|g_x|²}` with `s' = (1 + s)/2 < 1`
  have hδ : 0 < (1 - s) / 2 := by linarith
  have hs' : s + (1 - s) / 2 < 1 := by linarith
  have hbound : ∀ g : ι → ℂ, ‖f g‖ ≤ |C| * ((m ! : ℝ) / ((1 - s) / 2) ^ m *
      Real.exp ((1 - s) / 2)) * ∏ x, Real.exp ((s + (1 - s) / 2) * ‖g x‖ ^ 2) := by
    intro g
    have hT : 0 ≤ ∑ x, ‖g x‖ ^ 2 := by positivity
    have hprod : ∏ x, Real.exp ((s + (1 - s) / 2) * ‖g x‖ ^ 2) =
        Real.exp ((s + (1 - s) / 2) * ∑ x, ‖g x‖ ^ 2) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [hprod]
    calc ‖f g‖ ≤ C * Real.exp (s * ∑ x, ‖g x‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ m := hb g
      _ ≤ |C| * Real.exp (s * ∑ x, ‖g x‖ ^ 2) *
          ((m ! : ℝ) / ((1 - s) / 2) ^ m * Real.exp ((1 - s) / 2) *
            Real.exp ((1 - s) / 2 * ∑ x, ‖g x‖ ^ 2)) := by
          gcongr
          · exact le_abs_self C
          · exact LAppComplexGaussAux.one_add_pow_le_mul_exp hδ m hT
      _ = |C| * ((m ! : ℝ) / ((1 - s) / 2) ^ m * Real.exp ((1 - s) / 2)) *
          Real.exp ((s + (1 - s) / 2) * ∑ x, ‖g x‖ ^ 2) := by
          rw [add_mul, Real.exp_add]; ring
  have hint1 : Integrable (fun z : ℂ => Real.exp ((s + (1 - s) / 2) * ‖z‖ ^ 2)) cgauss := by
    simpa using LAppComplexGaussAux.integrable_cgauss_exp_mul_norm_pow hs' 0
  have hintP : Integrable (fun g : ι → ℂ => ∏ x, Real.exp ((s + (1 - s) / 2) * ‖g x‖ ^ 2))
      (cgaussPi ι) :=
    Integrable.fintype_prod (f := fun _ (z : ℂ) => Real.exp ((s + (1 - s) / 2) * ‖z‖ ^ 2))
      fun _ => hint1
  exact (hintP.const_mul _).mono' hf (ae_of_all _ hbound)

/-- Polynomially bounded functions are integrable against `cgaussPi ι`. -/
theorem integrable_cgaussPi_of_norm_le_poly {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {f : (ι → ℂ) → E} (hf : AEStronglyMeasurable f (cgaussPi ι)) {C : ℝ} {m : ℕ}
    (hb : ∀ g, ‖f g‖ ≤ C * (1 + ∑ x, ‖g x‖ ^ 2) ^ m) :
    Integrable f (cgaussPi ι) :=
  integrable_cgaussPi_of_norm_le (C := C) (m := m) hf (s := 0) zero_lt_one
    fun g => by simpa using hb g

/-- Products of weighted monomials are integrable against `cgaussPi ι`. -/
theorem integrable_cgaussPi_weighted_monomial {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hs : ∀ x, s x < 1) (a b : ι → ℕ) :
    Integrable (fun g : ι → ℂ =>
      ∏ x, (Real.exp (s x * ‖g x‖ ^ 2) : ℂ) * g x ^ a x * conj (g x) ^ b x) (cgaussPi ι) :=
  Integrable.fintype_prod
    (f := fun x (z : ℂ) => (Real.exp (s x * ‖z‖ ^ 2) : ℂ) * z ^ a x * conj z ^ b x)
    fun x => integrable_cgauss_weighted_monomial (hs x) (a x) (b x)

/-- Integrability of the entries `(∏ₓ g_x^{a_x}) conj (∏ₓ g_x^{b_x})` of `|q(g)⟩⟨q(g)|`
(up to constants). -/
theorem integrable_cgaussPi_monomial' {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    Integrable (fun g : ι → ℂ => (∏ x, g x ^ a x) * conj (∏ x, g x ^ b x)) (cgaussPi ι) := by
  refine (integrable_cgaussPi_weighted_monomial (fun _ => 0) (fun _ => zero_lt_one) a b).congr
    (ae_of_all _ fun g => ?_)
  simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, map_prod, map_pow,
    ← Finset.prod_mul_distrib]

/-- Integrability of the entries of `e^{∑ₓ s_x |g_x|²} |q(g)⟩⟨q(g)|` (up to constants), for
`s x < 1`. -/
theorem integrable_cgaussPi_exp_sum_monomial {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hs : ∀ x, s x < 1) (a b : ι → ℕ) :
    Integrable (fun g : ι → ℂ => (Real.exp (∑ x, s x * ‖g x‖ ^ 2) : ℂ) *
      ((∏ x, g x ^ a x) * conj (∏ x, g x ^ b x))) (cgaussPi ι) := by
  refine (integrable_cgaussPi_weighted_monomial s hs a b).congr (ae_of_all _ fun g => ?_)
  simp only [Real.exp_sum, Complex.ofReal_prod, map_prod, map_pow, ← Finset.prod_mul_distrib,
    mul_assoc]

/-- **Weighted monomials in independent coordinates**: for `s x < 1`,
`E ∏ₓ e^{s_x|g_x|²} g_x^{a_x} ḡ_x^{b_x} = δ_{ab} ∏ₓ a_x! (1 - s_x)^{-(a_x+1)}`. -/
theorem cgaussPi_weighted_monomial {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ x, s x < 1)
    (a b : ι → ℕ) :
    ∫ g, ∏ x, (Real.exp (s x * ‖g x‖ ^ 2) : ℂ) * g x ^ a x * conj (g x) ^ b x ∂cgaussPi ι =
      if a = b then ∏ x, ((a x)! : ℂ) * (((1 - s x) ^ (-((a x : ℤ) + 1)) : ℝ) : ℂ)
      else 0 := by
  rw [cgaussPi_eq, integral_fintype_prod_eq_prod
    (fun x (z : ℂ) => (Real.exp (s x * ‖z‖ ^ 2) : ℂ) * z ^ a x * conj z ^ b x),
    Finset.prod_congr rfl fun x _ => cgauss_weighted_moment (hs x) (a x) (b x)]
  by_cases h : a = b
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

/-- **Monomials in independent coordinates** (`[L16](2)`):
`E ∏ₓ g_x^{a_x} ḡ_x^{b_x} = δ_{ab} ∏ₓ a_x!`. -/
theorem cgaussPi_monomial {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    ∫ g, ∏ x, g x ^ a x * conj (g x) ^ b x ∂cgaussPi ι =
      if a = b then ∏ x, ((a x)! : ℂ) else 0 := by
  simpa using cgaussPi_weighted_monomial (fun _ => 0) (fun _ => zero_lt_one) a b

/-- `cgaussPi_monomial` in the form `E (∏ₓ g_x^{a_x}) conj (∏ₓ g_x^{b_x})` of the entries of
`∫ |q(g)⟩⟨q(g)| dμ` (orthogonality of the occupation-basis coordinates). -/
theorem cgaussPi_monomial' {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    ∫ g, (∏ x, g x ^ a x) * conj (∏ x, g x ^ b x) ∂cgaussPi ι =
      if a = b then ∏ x, ((a x)! : ℂ) else 0 := by
  refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans (cgaussPi_monomial a b)
  simp only [map_prod, map_pow, ← Finset.prod_mul_distrib]

/-- `cgaussPi_weighted_monomial` in the form of the entries of `𝒯(e^{∑ₓ s_x |g_x|²})`
(`T_exp_trace`, `T_exp_joint` of `LAppGaussMGF`). -/
theorem cgaussPi_exp_sum_monomial {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ x, s x < 1)
    (a b : ι → ℕ) :
    ∫ g, (Real.exp (∑ x, s x * ‖g x‖ ^ 2) : ℂ) * ((∏ x, g x ^ a x) * conj (∏ x, g x ^ b x))
        ∂cgaussPi ι =
      if a = b then ∏ x, ((a x)! : ℂ) * (((1 - s x) ^ (-((a x : ℤ) + 1)) : ℝ) : ℂ)
      else 0 := by
  refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans
    (cgaussPi_weighted_monomial s hs a b)
  simp only [Real.exp_sum, Complex.ofReal_prod, map_prod, map_pow, ← Finset.prod_mul_distrib,
    mul_assoc]

/-! ### Unitary invariance -/

namespace LAppComplexGaussAux

/-- Unitaries preserve the Euclidean squared norm `∑ₓ |g_x|²`. -/
theorem sum_norm_sq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) (g : ι → ℂ) :
    ∑ x, ‖((W : Matrix ι ι ℂ) *ᵥ g) x‖ ^ 2 = ∑ x, ‖g x‖ ^ 2 := by
  have h2 : ∀ v : ι → ℂ, star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' (v x)
  have key : star ((W : Matrix ι ι ℂ) *ᵥ g) ⬝ᵥ ((W : Matrix ι ι ℂ) *ᵥ g) = star g ⬝ᵥ g := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self, Matrix.vecMul_one]
  rw [h2, h2] at key
  exact_mod_cast key

/-- Lebesgue measure on `ι → ℂ` is invariant under unitaries.  The map rescales it by
`|det_ℝ|⁻¹` (`map_linearMap_addHaar_eq_smul_addHaar`); the factor is `1` because the
Euclidean unit ball (open, bounded, nonempty) is invariant. -/
theorem volume_map_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) :
    (volume : Measure (ι → ℂ)).map (fun g => (W : Matrix ι ι ℂ) *ᵥ g) = volume := by
  let f : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := (Matrix.mulVecLin (W : Matrix ι ι ℂ)).restrictScalars ℝ
  let g : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) :=
    (Matrix.mulVecLin (star (W : Matrix ι ι ℂ))).restrictScalars ℝ
  have hf : ∀ v, f v = (W : Matrix ι ι ℂ) *ᵥ v := fun v => rfl
  have hgf : g.comp f = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    show star (W : Matrix ι ι ℂ) *ᵥ ((W : Matrix ι ι ℂ) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem W.2, Matrix.one_mulVec]
  have hdet0 : LinearMap.det f ≠ 0 := by
    have h1 : LinearMap.det g * LinearMap.det f = 1 := by
      rw [← LinearMap.det_comp, hgf, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one h1
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → ℂ)) hdet0
  -- the scaling factor is `1`: test on the Euclidean unit ball, which `W` preserves
  let B : Set (ι → ℂ) := {v | ∑ x, ‖v x‖ ^ 2 < 1}
  have hBo : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  have hpre : f ⁻¹' B = B := by
    ext v
    show ∑ x, ‖(f v) x‖ ^ 2 < 1 ↔ ∑ x, ‖v x‖ ^ 2 < 1
    rw [hf, sum_norm_sq_mulVec W v]
  have hB0 : volume B ≠ 0 := hBo.measure_ne_zero volume ⟨0, by simp [B]⟩
  have hBbdd : Bornology.IsBounded B := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := 1)).subset fun v hv => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    have h1 : ‖v x‖ ^ 2 ≤ ∑ y, ‖v y‖ ^ 2 :=
      Finset.single_le_sum (f := fun y => ‖v y‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    have h2 : ‖v x‖ ^ 2 < 1 := h1.trans_lt hv
    nlinarith [norm_nonneg (v x)]
  have hBfin : volume B ≠ ⊤ := hBbdd.measure_lt_top.ne
  have hc : ENNReal.ofReal |(LinearMap.det f)⁻¹| = 1 := by
    have h2 := congrArg (fun μ : Measure (ι → ℂ) => μ B) h
    simp only [Measure.smul_apply, smul_eq_mul] at h2
    rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional f).measurable
      hBo.measurableSet, hpre] at h2
    exact (ENNReal.mul_eq_right hB0 hBfin).1 h2.symm
  rw [hc, one_smul] at h
  exact h

/-- `g ↦ W g` is a measurable embedding (a measurable equivalence with inverse `g ↦ W† g`). -/
theorem measurableEmbedding_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) :
    MeasurableEmbedding (fun g : ι → ℂ => (W : Matrix ι ι ℂ) *ᵥ g) := by
  let e : (ι → ℂ) ≃ᵐ (ι → ℂ) :=
    { toFun := fun g => (W : Matrix ι ι ℂ) *ᵥ g
      invFun := fun g => star (W : Matrix ι ι ℂ) *ᵥ g
      left_inv := fun g => by
        show star (W : Matrix ι ι ℂ) *ᵥ ((W : Matrix ι ι ℂ) *ᵥ g) = g
        rw [Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem W.2, Matrix.one_mulVec]
      right_inv := fun g => by
        show (W : Matrix ι ι ℂ) *ᵥ (star (W : Matrix ι ι ℂ) *ᵥ g) = g
        rw [Matrix.mulVec_mulVec, Unitary.mul_star_self_of_mem W.2, Matrix.one_mulVec]
      measurable_toFun :=
        Continuous.measurable (show Continuous fun g : ι → ℂ => (W : Matrix ι ι ℂ) *ᵥ g by
          fun_prop)
      measurable_invFun :=
        Continuous.measurable (show Continuous fun g : ι → ℂ => star (W : Matrix ι ι ℂ) *ᵥ g by
          fun_prop) }
  exact e.measurableEmbedding

end LAppComplexGaussAux

/-- The density of `cgaussPi ι` with respect to Lebesgue measure on `ι → ℂ`:
`π^{-|ι|} e^{-∑ₓ |g_x|²}`. -/
theorem cgaussPi_eq_withDensity (ι : Type*) [Fintype ι] :
    cgaussPi ι = volume.withDensity fun g : ι → ℂ =>
      ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι * Real.exp (-∑ x, ‖g x‖ ^ 2)) := by
  classical
  rw [cgaussPi_eq]
  -- compare both measures on boxes `∏ᵢ Sᵢ`, through real integrals of indicator products
  refine Measure.pi_eq fun S hS => ?_
  have hρint : Integrable (fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) :=
    LAppComplexGaussAux.integrable_exp_neg_norm_sq.const_mul _
  have hρnn : ∀ z : ℂ, 0 ≤ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) := fun z => by positivity
  have hind : ∀ i, Integrable ((S i).indicator fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) :=
    fun i => hρint.indicator (hS i)
  have hindnn : ∀ i z, 0 ≤ (S i).indicator (fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) z :=
    fun i z => Set.indicator_nonneg (fun z _ => hρnn z) z
  have h1 : ∀ i, cgauss (S i) = ENNReal.ofReal
      (∫ z, (S i).indicator (fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) z) := by
    intro i
    rw [ofReal_integral_eq_lintegral_ofReal (hind i) (ae_of_all _ (hindnn i)), cgauss,
      withDensity_apply _ (hS i), ← lintegral_indicator (hS i)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S i
    · simp [hz]
    · simp [hz]
  have hbox : ∀ g : ι → ℂ, (Set.univ.pi S).indicator (fun g : ι → ℂ =>
      ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι * Real.exp (-∑ x, ‖g x‖ ^ 2))) g =
      ENNReal.ofReal (∏ i, (S i).indicator
        (fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) (g i)) := by
    intro g
    by_cases hg : g ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hg, Finset.prod_congr rfl fun i _ =>
        Set.indicator_of_mem (hg i (Set.mem_univ i)) _]
      congr 1
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← Finset.sum_neg_distrib, Real.exp_sum]
    · rw [Set.indicator_of_notMem hg]
      obtain ⟨i, hi⟩ : ∃ i, g i ∉ S i := by
        simpa [Set.mem_univ_pi] using hg
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hprodint : Integrable (fun g : ι → ℂ => ∏ i, (S i).indicator
      (fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) (g i)) :=
    Integrable.fintype_prod
      (f := fun i => (S i).indicator fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) hind
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),
    ← lintegral_indicator (MeasurableSet.univ_pi hS), lintegral_congr hbox,
    ← ofReal_integral_eq_lintegral_ofReal hprodint
      (ae_of_all _ fun g => Finset.prod_nonneg fun i _ => hindnn i (g i)),
    integral_fintype_prod_volume_eq_prod
      (fun i => (S i).indicator fun z : ℂ => Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hindnn i)]
  exact Finset.prod_congr rfl fun i _ => (h1 i).symm

/-- **Unitary invariance** of the standard complex Gaussian vector:
`(cgaussPi ι).map (W *ᵥ ·) = cgaussPi ι` for every unitary `W`. -/
theorem cgaussPi_map_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) :
    (cgaussPi ι).map (fun g => (W : Matrix ι ι ℂ) *ᵥ g) = cgaussPi ι := by
  have hT : Measurable (fun g : ι → ℂ => (W : Matrix ι ι ℂ) *ᵥ g) :=
    Continuous.measurable (by fun_prop)
  have hρ : Measurable fun g : ι → ℂ =>
      ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι * Real.exp (-∑ x, ‖g x‖ ^ 2)) := by
    fun_prop
  rw [cgaussPi_eq_withDensity]
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS]
  conv_rhs => rw [← LAppComplexGaussAux.volume_map_mulVec W]
  rw [setLIntegral_map hS hρ hT]
  simp_rw [LAppComplexGaussAux.sum_norm_sq_mulVec W]

/-- Unitary invariance as a measure-preserving map. -/
theorem measurePreserving_cgaussPi_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) :
    MeasurePreserving (fun g => (W : Matrix ι ι ℂ) *ᵥ g) (cgaussPi ι) (cgaussPi ι) :=
  ⟨Continuous.measurable (by fun_prop), cgaussPi_map_unitary W⟩

/-- Unitary invariance in integral form, for every function `f` (integrable or not). -/
theorem integral_cgaussPi_comp_mulVec {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Matrix.unitaryGroup ι ℂ)
    (f : (ι → ℂ) → E) :
    ∫ g, f ((W : Matrix ι ι ℂ) *ᵥ g) ∂cgaussPi ι = ∫ g, f g ∂cgaussPi ι :=
  (measurePreserving_cgaussPi_mulVec W).integral_comp
    (LAppComplexGaussAux.measurableEmbedding_mulVec W) f

end

end Indefinite.LApp
