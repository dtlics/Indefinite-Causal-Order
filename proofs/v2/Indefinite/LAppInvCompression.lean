import Indefinite.LAppInvCompressionA

/-!
# The inverse under the Gaussian compression (`eq:invcompression`, [L17])

Tier C module `LAppInvCompression`, namespace `Indefinite.LApp`. Its first part
`LAppInvCompressionA` (integrability, affine integrands, scalar bounds, the scalar inequality of
`app:lost`) is imported and re-exported; consumers import only this file. The two files import
the Tier C modules `LAppGaussRes` (the compression `gaussT`, its integrability class, the
pointwise analysis maps `gaussBra`) and `LAppLoewner` (Loewner-order tools, with `LCResolvent`,
`TCFunCalc`, `TCOpNorm` behind it), and no other Tier C module.

**Paper.** Appendix D (`weights.tex`), end of subsection `app:gaussian-moments`. For the unital
positive compression `𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ(g)`: if `H(g) ⪰ I/2` pointwise and
`A = 𝒯(H)`, then (`eq:invcompression`)

  `0 ⪯ 𝒯(H⁻¹) − A⁻¹ ⪯ 2 A⁻¹ (𝒯(H²) − A²) A⁻¹`,

because the difference on the left is the squared modulus of `H^{-1/2}(HW − WA)A⁻¹`, `W` being
the analysis isometry with `𝒯(f) = W† f W`. Two uses, both in subsection `app:lost`:
* the first term of `eq:splitweights`: `H = I + λY`; the correction is `O(λ)` because
  `2λ²x/(1 + λx)² ≤ λ/2` for `x ≥ 0` (here `x = 𝒯(Y)`, which commutes with `𝒯(H)`);
* the long intervals of `eq:dyadic`: `H_i = I + θ ∑_{j ≤ i} (Y_jᵀ − I) ⪰ I/2`, and each
  compressed inverse differs from the desired inverse by `O(θ²(1 + b))` (second row of
  `eq:moments`: the variance is a scalar).

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppInvCompression` (`T_inv_sub_inv`);
* claim `[L17]` (Part 1.B) and its proof, steps (1)–(3) (Part 2.B); the uses `[L18]` (3) and
  `[L19]` (4); flag FL10 (pointwise integrals instead of the `L²` isometry `W`).
Tier C outline: Part 5.6 (row `LAppInvCompression`: imports `LAppGaussRes`,
`LAppLoewner`; claim [L17]), Part 7 item P27, Part 9 item 4 (entrywise integrals).

## Names (plan → Lean)

| plan | here |
|---|---|
| `T_inv_sub_inv` (constant `1/2`) | `gaussT_inv_sub_inv` |
| the same for `c · 1 ⪯ H` | `inv_gaussT_le_gaussT_inv` (lower), `gaussT_inv_sub_inv_le` (upper, factor `c⁻¹`) |
| `𝒴(g) = (H ⊗ ⟨q|) − (1 ⊗ ⟨q|)A` (`[L17]` (3)) | `gaussDefect k H g` |
| `Z(g) = H^{-1/2} 𝒴(g) A⁻¹`, `∫ Z†Z = 𝒯(H⁻¹) − A⁻¹` (`[L17]` (1)–(2)) | `inner_gaussT_inv_sub_inv` |
| `∫ 𝒴†𝒴 = 𝒯(H²) − A²` (`[L17]` (3)) | `re_inner_gaussT_sq_sub_sq` |
| `hint : polynomially bounded` | `GaussTIntegrable` hypotheses for `H`, `H⁻¹`, `H²` |

## Conventions

* As in `LAppGaussRes`: `g : ι → ℂ` has law `cgaussPi ι`; the center is a finite type `Z`;
  `𝒯(f) = gaussT k f` acts on `ℂ^Z ⊗ Sym^k(ℂ^ι)`, indexed by `Z × TensorPowerProfile ι k`;
  `gaussBra k g` is the pointwise analysis map `1 ⊗ ⟨q(g)|` (the paper's `W` at `g`), and
  `gaussT_inner` is `⟪ξ, 𝒯(f) η⟫ = ∫ ⟪W_g ξ, f(g) W_g η⟫ dμ(g)` (FL10).
* Loewner order `open scoped MatrixOrder`; real scalars act as `((c : ℝ) : ℂ) • _`; `‖·‖` on
  matrices is the L2 operator norm.
* Integrability: every statement that integrates `H`, `H⁻¹` or `H²` assumes the corresponding
  `GaussTIntegrable` hypothesis. For `H⁻¹` it follows from measurability and the pointwise lower
  bound (`gaussTIntegrable_inv`); polynomially bounded `H`, `H²` qualify by
  `gaussTIntegrable_of_norm_le_poly` (`LAppGaussRes`); affine `H = M + bY` by
  `gaussTIntegrable_const_add_smul(_sq)`.
* The pointwise lower bound `c · 1 ⪯ H(g)`, `c > 0`, is assumed for every `g`; it makes `H(g)` and
  `𝒯(H)` positive definite (`gaussT_posDef_of_scalar_le`), so all inverses are genuine.
* For an empty center or `Sym^k(ℂ^ι) = 0` (`ι` empty, `k ≥ 1`) all matrices are empty and the
  statements are trivial.

## Main statements

Part A (`LAppInvCompressionA`): `integrable_gaussT_inner`, `gaussTIntegrable_inv`,
`gaussTIntegrable_const_add_smul(_sq)`, `gaussT_const_add_smul`, `gaussT_one_add_smul`,
`gaussT_sq_sub_sq_const_add_smul`, `scalar_le_gaussT`, `gaussT_le_scalar`,
`gaussT_posDef_of_scalar_le`, `inv_gaussT_le_of_scalar_le`, `two_mul_sq_smul_inv_conj_le`.

Here:
* the pointwise identities (FL10): `inner_gaussT_inv_sub_inv`, `re_inner_gaussT_sq_sub_sq`;
* **[L17]**: `inv_gaussT_le_gaussT_inv` (`𝒯(H)⁻¹ ⪯ 𝒯(H⁻¹)`, Choi's inequality),
  `gaussT_inv_sub_inv_le` (upper bound), `gaussT_inv_sub_inv` (the plan's form);
* scalar variance (`[L19]` (4)): `gaussT_inv_sub_inv_le_of_var_le`, `norm_gaussT_inv_sub_inv_le`
  (`𝒯(H²) − 𝒯(H)² ⪯ v` gives `0 ⪯ 𝒯(H⁻¹) − 𝒯(H)⁻¹ ⪯ v/c³`);
* the first term (`[L18]` (3)): `gaussT_inv_sub_inv_one_add_smul`
  (`0 ⪯ 𝒯((1 + λY)⁻¹) − (1 + λ𝒯(Y))⁻¹ ⪯ λ/2` when `𝒯(Y²) − 𝒯(Y)² ⪯ 𝒯(Y)`).

## Consumers

* `LAppFirstTerm` (`[L18]` (2)–(4)): `gaussT_inv_sub_inv_one_add_smul` with `Y = gaussY`
  (`gaussY_posSemidef`, `gaussTIntegrable_gaussY`, `gaussTIntegrable_gaussY_sq`, and `hvar` from
  `(gaussT_Y_sq k).le`, all in `LAppGaussMoments`); `gaussT_one_add_smul` with `gaussT_Y` for
  `𝒯(1 + λY) = 1 + λ(1 + S^{T_center})`; `scalar_le_gaussT`, `gaussT_le_scalar` for
  `0 ⪯ 𝒯(1 − H⁻¹) ⪯ 1`; the norm form follows by `TC.norm_le_of_le_le`.
* `LAppDyadic` (`[L19]` (4)): `gaussT_inv_sub_inv_le_of_var_le` and `norm_gaussT_inv_sub_inv_le`
  with `c = 1/2`, `H = (1 − θ) • 1 + θ • Yᵀ` (`gaussT_const_add_smul`; the variance
  `θ² (1 + k/h²)` from `gaussT_sq_sub_sq_const_add_smul` and `gaussT_Yt_sq`), and
  `gaussTIntegrable_inv` for `H⁻¹`. Independent representations of two lists are handled layer by
  layer: the inner compression gives the bound pointwise in the outer variable, the outer one is
  monotone and unital (`scalar_le_gaussT`, `gaussT_le_scalar`), and its own `[L17]` error adds.

## Route

Write `A = 𝒯(H)`, `V = gaussBra k g`, `⟪x, y⟫ = star x ⬝ᵥ y`. Integrals split termwise with
`integrable_gaussT_inner` (for `H`, `H⁻¹`, `H²` and the constant `1`), `integral_add`,
`integral_sub`.
1. `inner_gaussT_inv_sub_inv`: `A ≻ 0` (`gaussT_posDef_of_scalar_le`), so `A A⁻¹ = 1` and `A⁻¹`
   is Hermitian; `H(g) ≻ 0` (`posDef_of_scalar_le`), so `H H⁻¹ = 1`, both Hermitian. With
   `η = A⁻¹ ξ`: `𝒴(g) η = H V η − V ξ` (`Matrix.sub_mulVec`, `Matrix.mulVec_mulVec`), and the
   integrand is `⟪Vη, H Vη⟫ − ⟪Vη, Vξ⟫ − ⟪Vξ, Vη⟫ + ⟪Vξ, H⁻¹ Vξ⟫` (`Matrix.dotProduct_mulVec`,
   `Matrix.star_mulVec`, Hermitian factors). Integrate: `gaussT_inner hint`,
   `integral_gaussBra_inner` (twice), `gaussT_inner hinv`, giving
   `⟪η, Aη⟫ − ⟪η, ξ⟫ − ⟪ξ, η⟫ + ⟪ξ, 𝒯(H⁻¹) ξ⟫ = ⟪ξ, (𝒯(H⁻¹) − A⁻¹) ξ⟫`.
2. `re_inner_gaussT_sq_sub_sq`: `a = H V η`, `b = V (A η)`, `𝒴 η = a − b`;
   `∑ z ‖(a − b) z‖² = Re (⟪a, a⟫ − ⟪a, b⟫ − ⟪b, a⟫ + ⟪b, b⟫)` with `⟪a, a⟫ = ⟪Vη, H² Vη⟫`
   (`H` Hermitian), `⟪a, b⟫ = ⟪Vη, H V(Aη)⟫`, `⟪b, a⟫ = conj ⟪a, b⟫`; integrate
   (`gaussT_inner hsq`, `gaussT_inner hint`, `integral_gaussBra_inner`, `integral_re`,
   `integral_conj`): `⟪η, 𝒯(H²)η⟫ − ⟪η, A²η⟫ − conj ⟪η, A²η⟫ + ⟪Aη, Aη⟫`, and `A` is Hermitian
   (`gaussT_isHermitian`).
3. `inv_gaussT_le_gaussT_inv`: the difference is Hermitian (`gaussT_isHermitian`,
   `Matrix.IsHermitian.inv`), and by step 1 its form is the integral of `⟪w, H⁻¹ w⟫ ≥ 0`
   (`Matrix.PosDef.inv`); real part by `integral_re` and `integral_nonneg`, imaginary part `0`;
   conclude with the quadratic-form criterion for `Matrix.PosSemidef`.
4. `gaussT_inv_sub_inv_le`: by step 1 and pointwise `Re ⟪w, H⁻¹ w⟫ ≤ c⁻¹ ∑ ‖w z‖²`
   (`LC.inv_le_of_scalar_le`, `TC.re_dotProduct_mulVec_le_of_le`), `integral_mono`, step 2 with
   `η = A⁻¹ ξ` and `⟪ξ, A⁻¹ X A⁻¹ ξ⟫ = ⟪η, X η⟫`; both sides are Hermitian.
5. `gaussT_inv_sub_inv_le_of_var_le`: step 4; `TC.conjTranspose_mul_mul_le hvar A⁻¹` (with
   `A⁻¹ᴴ = A⁻¹`); `A⁻¹ A⁻¹ ⪯ c⁻²` by `mul_le_smul_one_of_commute` (`inv_gaussT_le_of_scalar_le`,
   `A⁻¹ ⪰ 0`); `c⁻¹ · v · c⁻² = v/c³`.
6. `gaussT_inv_sub_inv_one_add_smul`: `H = 1 + λY ⪰ 1 ⪰ 1/2`; integrability from
   `gaussTIntegrable_const_add_smul(_sq)` and `gaussTIntegrable_inv` (entries of `1 + λY` are
   measurable); `𝒯(H) = 1 + λX` with `X = 𝒯(Y) ⪰ 0` (`gaussT_one_add_smul`,
   `gaussT_posSemidef`); `𝒯(H²) − 𝒯(H)² = λ² (𝒯(Y²) − 𝒯(Y)²) ⪯ λ² X`
   (`gaussT_sq_sub_sq_const_add_smul`, `hvar`); `gaussT_inv_sub_inv`, the congruence by `𝒯(H)⁻¹`
   (`TC.conjTranspose_mul_mul_le`) and `two_mul_sq_smul_inv_conj_le`.

## Deviations from the plan's pseudocode

* `hint : polynomially bounded` is replaced by the three hypotheses `GaussTIntegrable k H`,
  `GaussTIntegrable k (H⁻¹)` and `GaussTIntegrable k (H²)` (master plan Part 9, item 4); the one
  for `H⁻¹` follows from measurability (`gaussTIntegrable_inv`). Without them the entrywise
  integrals could be `0` and the statement false.
* The constant `1/2` is generalised to any `c > 0` (factor `c⁻¹`); the plan's form is kept as
  `gaussT_inv_sub_inv`, with `2 •` written `(2 : ℂ) •` and `(1/2 : ℝ) • 1` written
  `((1 / 2 : ℝ) : ℂ) • 1`.
* The paper's `L²` isometry `W` and the square roots `H^{±1/2}` of `[L17]` (1) are replaced by
  pointwise vector identities (FL10): `‖H^{-1/2} w‖² = ⟪w, H⁻¹ w⟫`.
* New names (not in the plan's list): everything except `gaussT_inv_sub_inv`.
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### The pointwise identities (`[L17]` (1)–(3), FL10) -/

/-- **The intertwining defect** at the point `g` (`[L17]` (3): `𝒴(g) = (H ⊗ ⟨q|) − (1 ⊗ ⟨q|)A`; the
paper's `HW − WA` evaluated at `g`): `𝒴(g) = H(g) W_g − W_g 𝒯(H)` with `W_g = gaussBra k g`. -/
def gaussDefect (k : ℕ) (H : (ι → ℂ) → Matrix Z Z ℂ) (g : ι → ℂ) :
    Matrix Z (Z × TensorPowerProfile ι k) ℂ :=
  H g * gaussBra k g - gaussBra k g * gaussT k H

private theorem re_star_dotProduct_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem integral_nonneg_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℂ} (hh : ∀ x, 0 ≤ h x) : 0 ≤ ∫ x, h x ∂μ := by
  have hre : ∀ x, h x = ((h x).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp (hh x)).2.symm])
  rw [integral_congr_ae (ae_of_all _ hre), integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.nonneg_iff.mp (hh x)).1)

private theorem integral_sub_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℂ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x - f₂ x - f₃ x + f₄ x) ∂μ =
      ∫ x, f₁ x ∂μ - ∫ x, f₂ x ∂μ - ∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ := by
  have h₁₂ : Integrable (fun x => f₁ x - f₂ x) μ := h₁.sub h₂
  have h₁₂₃ : Integrable (fun x => f₁ x - f₂ x - f₃ x) μ := h₁₂.sub h₃
  rw [integral_add h₁₂₃ h₄, integral_sub h₁₂ h₃, integral_sub h₁ h₂]

private theorem defect_inv_expand {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ} {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g)
    {ξ η : Z × TensorPowerProfile ι k → ℂ} (hAη : gaussT k H *ᵥ η = ξ) (g : ι → ℂ) :
    star (gaussDefect k H g *ᵥ η) ⬝ᵥ ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η)) =
      (star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) -
          star (gaussBra k g *ᵥ η) ⬝ᵥ (gaussBra k g *ᵥ ξ)) -
        star (gaussBra k g *ᵥ ξ) ⬝ᵥ (gaussBra k g *ᵥ η) +
      star (gaussBra k g *ᵥ ξ) ⬝ᵥ ((H g)⁻¹ *ᵥ (gaussBra k g *ᵥ ξ)) := by
  have hpd := posDef_of_scalar_le hc (hH g)
  have hHh : (H g)ᴴ = H g := hpd.isHermitian.eq
  have hdet : IsUnit (H g).det := (Matrix.isUnit_iff_isUnit_det (H g)).1 hpd.isUnit
  have hmul1 : H g * (H g)⁻¹ = 1 := Matrix.mul_nonsing_inv (H g) hdet
  have hmul2 : (H g)⁻¹ * H g = 1 := Matrix.nonsing_inv_mul (H g) hdet
  set u : Z → ℂ := gaussBra k g *ᵥ η
  set v : Z → ℂ := gaussBra k g *ᵥ ξ
  have hdef : gaussDefect k H g *ᵥ η = H g *ᵥ u - v := by
    rw [gaussDefect, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAη]
  rw [hdef, Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have h1 : star (H g *ᵥ u) ⬝ᵥ ((H g)⁻¹ *ᵥ (H g *ᵥ u)) = star u ⬝ᵥ (H g *ᵥ u) := by
    rw [Matrix.star_mulVec, hHh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hmul1,
      Matrix.one_mulVec]
  have h2 : star (H g *ᵥ u) ⬝ᵥ ((H g)⁻¹ *ᵥ v) = star u ⬝ᵥ v := by
    rw [Matrix.star_mulVec, hHh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hmul1,
      Matrix.one_mulVec]
  have h3 : star v ⬝ᵥ ((H g)⁻¹ *ᵥ (H g *ᵥ u)) = star v ⬝ᵥ u := by
    rw [Matrix.mulVec_mulVec, hmul2, Matrix.one_mulVec]
  rw [h1, h2, h3]
  ring

private theorem integrable_defect_inv {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hinv : GaussTIntegrable k fun g => (H g)⁻¹) {c : ℝ}
    (hc : 0 < c) (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g)
    {ξ η : Z × TensorPowerProfile ι k → ℂ} (hAη : gaussT k H *ᵥ η = ξ) :
    Integrable (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ
        ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η))) (cgaussPi ι) := by
  have heq : (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ
        ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η))) =
      fun g =>
        (star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) -
            star (gaussBra k g *ᵥ η) ⬝ᵥ ((1 : Matrix Z Z ℂ) *ᵥ (gaussBra k g *ᵥ ξ))) -
          star (gaussBra k g *ᵥ ξ) ⬝ᵥ ((1 : Matrix Z Z ℂ) *ᵥ (gaussBra k g *ᵥ η)) +
        star (gaussBra k g *ᵥ ξ) ⬝ᵥ ((H g)⁻¹ *ᵥ (gaussBra k g *ᵥ ξ)) := by
    funext g
    simp only [Matrix.one_mulVec]
    exact defect_inv_expand hc hH hAη g
  rw [heq]
  have h1 := integrable_gaussT_inner hint η η
  have h2 := integrable_gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ)) η ξ
  have h3 := integrable_gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ)) ξ η
  have h4 := integrable_gaussT_inner hinv ξ ξ
  exact ((h1.sub h2).sub h3).add h4

private theorem defect_sq_expand {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hherm : ∀ g, (H g).IsHermitian) (η : Z × TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η) =
      (star (gaussBra k g *ᵥ η) ⬝ᵥ ((H g ^ 2) *ᵥ (gaussBra k g *ᵥ η)) -
          star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ (gaussT k H *ᵥ η)))) -
        star (gaussBra k g *ᵥ (gaussT k H *ᵥ η)) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) +
      star (gaussBra k g *ᵥ (gaussT k H *ᵥ η)) ⬝ᵥ (gaussBra k g *ᵥ (gaussT k H *ᵥ η)) := by
  have hHh : (H g)ᴴ = H g := (hherm g).eq
  set u : Z → ℂ := gaussBra k g *ᵥ η
  set v : Z → ℂ := gaussBra k g *ᵥ (gaussT k H *ᵥ η)
  have hdef : gaussDefect k H g *ᵥ η = H g *ᵥ u - v := by
    rw [gaussDefect, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hdef, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have h1 : star (H g *ᵥ u) ⬝ᵥ (H g *ᵥ u) = star u ⬝ᵥ ((H g ^ 2) *ᵥ u) := by
    rw [Matrix.star_mulVec, hHh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, sq]
  have h2 : star (H g *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (H g *ᵥ v) := by
    rw [Matrix.star_mulVec, hHh, ← Matrix.dotProduct_mulVec]
  rw [h1, h2]
  ring

private theorem integrable_defect_normSq {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hsq : GaussTIntegrable k fun g => H g ^ 2)
    (hherm : ∀ g, (H g).IsHermitian) (η : Z × TensorPowerProfile ι k → ℂ) :
    Integrable (fun g => ∑ z, ‖(gaussDefect k H g *ᵥ η) z‖ ^ 2) (cgaussPi ι) := by
  have hC : Integrable (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η))
      (cgaussPi ι) := by
    have heq : (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η)) =
        fun g =>
          (star (gaussBra k g *ᵥ η) ⬝ᵥ ((H g ^ 2) *ᵥ (gaussBra k g *ᵥ η)) -
              star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ (gaussT k H *ᵥ η)))) -
            star (gaussBra k g *ᵥ (gaussT k H *ᵥ η)) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) +
          star (gaussBra k g *ᵥ (gaussT k H *ᵥ η)) ⬝ᵥ
            ((1 : Matrix Z Z ℂ) *ᵥ (gaussBra k g *ᵥ (gaussT k H *ᵥ η))) := by
      funext g
      simp only [Matrix.one_mulVec]
      exact defect_sq_expand hherm η g
    rw [heq]
    have h1 := integrable_gaussT_inner hsq η η
    have h2 := integrable_gaussT_inner hint η (gaussT k H *ᵥ η)
    have h3 := integrable_gaussT_inner hint (gaussT k H *ᵥ η) η
    have h4 := integrable_gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ))
      (gaussT k H *ᵥ η) (gaussT k H *ᵥ η)
    exact ((h1.sub h2).sub h3).add h4
  have hre : Integrable (fun g => (star (gaussDefect k H g *ᵥ η) ⬝ᵥ
      (gaussDefect k H g *ᵥ η)).re) (cgaussPi ι) := by
    simpa only [RCLike.re_to_complex] using hC.re
  exact hre.congr (ae_of_all _ fun g => re_star_dotProduct_self _)

/-- **The lower difference as a squared modulus** (`[L17]` (1)–(2), FL10): with `A = 𝒯(H)`,
`⟪ξ, (𝒯(H⁻¹) − A⁻¹) ξ⟫ = ∫ ⟪w_g, H(g)⁻¹ w_g⟫ dμ(g)`, `w_g = 𝒴(g) A⁻¹ ξ`; that is,
`𝒯(H⁻¹) − A⁻¹ = ∫ Z(g)† Z(g) dμ` for `Z(g) = H(g)^{-1/2} 𝒴(g) A⁻¹`. -/
theorem inner_gaussT_inv_sub_inv {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hinv : GaussTIntegrable k fun g => (H g)⁻¹) {c : ℝ}
    (hc : 0 < c) (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g)
    (ξ : Z × TensorPowerProfile ι k → ℂ) :
    star ξ ⬝ᵥ ((gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹) *ᵥ ξ) =
      ∫ g, star (gaussDefect k H g *ᵥ ((gaussT k H)⁻¹ *ᵥ ξ)) ⬝ᵥ
          ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ ((gaussT k H)⁻¹ *ᵥ ξ))) ∂cgaussPi ι := by
  set A := gaussT k H
  have hApd : A.PosDef := gaussT_posDef_of_scalar_le hint hc hH
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hApd.isUnit
  set η : Z × TensorPowerProfile ι k → ℂ := A⁻¹ *ᵥ ξ
  have hAη : A *ᵥ η = ξ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
  have h1 := integrable_gaussT_inner hint η η
  have h2 := integrable_gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ)) η ξ
  have h3 := integrable_gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ)) ξ η
  have h4 := integrable_gaussT_inner hinv ξ ξ
  simp only [Matrix.one_mulVec] at h2 h3
  have heq : (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ
        ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η))) =
      fun g =>
        (star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) -
            star (gaussBra k g *ᵥ η) ⬝ᵥ (gaussBra k g *ᵥ ξ)) -
          star (gaussBra k g *ᵥ ξ) ⬝ᵥ (gaussBra k g *ᵥ η) +
        star (gaussBra k g *ᵥ ξ) ⬝ᵥ ((H g)⁻¹ *ᵥ (gaussBra k g *ᵥ ξ)) :=
    funext (defect_inv_expand hc hH hAη)
  rw [heq, integral_sub_sub_add h1 h2 h3 h4, ← gaussT_inner hint η η,
    integral_gaussBra_inner k η ξ, integral_gaussBra_inner k ξ η, ← gaussT_inner hinv ξ ξ]
  rw [show gaussT k H *ᵥ η = ξ from hAη, Matrix.sub_mulVec, dotProduct_sub]
  change star ξ ⬝ᵥ (gaussT k (fun g => (H g)⁻¹) *ᵥ ξ) - star ξ ⬝ᵥ η = _
  ring

/-- **The variance as a squared modulus** (`[L17]` (3): `∫ 𝒴†𝒴 = 𝒯(H²) − A²`; Kadison–Schwarz with
its defect): for Hermitian `H`, `Re ⟪η, (𝒯(H²) − 𝒯(H)²) η⟫ = ∫ ‖𝒴(g) η‖² dμ(g)`. -/
theorem re_inner_gaussT_sq_sub_sq {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hsq : GaussTIntegrable k fun g => H g ^ 2)
    (hherm : ∀ g, (H g).IsHermitian) (η : Z × TensorPowerProfile ι k → ℂ) :
    (star η ⬝ᵥ ((gaussT k (fun g => H g ^ 2) - gaussT k H ^ 2) *ᵥ η)).re =
      ∫ g, ∑ z, ‖(gaussDefect k H g *ᵥ η) z‖ ^ 2 ∂cgaussPi ι := by
  set A := gaussT k H
  have hAh : Aᴴ = A := (gaussT_isHermitian hherm).eq
  have h1 := integrable_gaussT_inner hsq η η
  have h2 := integrable_gaussT_inner hint η (A *ᵥ η)
  have h3 := integrable_gaussT_inner hint (A *ᵥ η) η
  have h4 := integrable_gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ))
    (A *ᵥ η) (A *ᵥ η)
  simp only [Matrix.one_mulVec] at h4
  have hC_int : Integrable (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ
      (gaussDefect k H g *ᵥ η)) (cgaussPi ι) := by
    have heq : (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η)) =
        fun g =>
          (star (gaussBra k g *ᵥ η) ⬝ᵥ ((H g ^ 2) *ᵥ (gaussBra k g *ᵥ η)) -
              star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ (A *ᵥ η)))) -
            star (gaussBra k g *ᵥ (A *ᵥ η)) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) +
          star (gaussBra k g *ᵥ (A *ᵥ η)) ⬝ᵥ (gaussBra k g *ᵥ (A *ᵥ η)) :=
      funext (defect_sq_expand hherm η)
    rw [heq]
    exact ((h1.sub h2).sub h3).add h4
  have hC_eq : star η ⬝ᵥ ((gaussT k (fun g => H g ^ 2) - A ^ 2) *ᵥ η) =
      ∫ g, star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η) ∂cgaussPi ι := by
    have heq : (fun g => star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η)) =
        fun g =>
          (star (gaussBra k g *ᵥ η) ⬝ᵥ ((H g ^ 2) *ᵥ (gaussBra k g *ᵥ η)) -
              star (gaussBra k g *ᵥ η) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ (A *ᵥ η)))) -
            star (gaussBra k g *ᵥ (A *ᵥ η)) ⬝ᵥ (H g *ᵥ (gaussBra k g *ᵥ η)) +
          star (gaussBra k g *ᵥ (A *ᵥ η)) ⬝ᵥ (gaussBra k g *ᵥ (A *ᵥ η)) :=
      funext (defect_sq_expand hherm η)
    rw [heq, integral_sub_sub_add h1 h2 h3 h4, ← gaussT_inner hsq η η,
      ← gaussT_inner hint η (A *ᵥ η), ← gaussT_inner hint (A *ᵥ η) η,
      integral_gaussBra_inner k (A *ᵥ η) (A *ᵥ η)]
    have hA2 : star η ⬝ᵥ (A *ᵥ (A *ᵥ η)) = star η ⬝ᵥ (A ^ 2 *ᵥ η) := by
      rw [Matrix.mulVec_mulVec, sq]
    have hA3 : star (A *ᵥ η) ⬝ᵥ (A *ᵥ η) = star η ⬝ᵥ (A ^ 2 *ᵥ η) := by
      rw [Matrix.star_mulVec, hAh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, sq]
    rw [show gaussT k H = A from rfl, hA2, hA3, Matrix.sub_mulVec, dotProduct_sub]
    ring
  rw [hC_eq]
  have hre_int : (∫ g, star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η) ∂cgaussPi ι).re =
      ∫ g, (star (gaussDefect k H g *ᵥ η) ⬝ᵥ (gaussDefect k H g *ᵥ η)).re ∂cgaussPi ι := by
    simpa only [RCLike.re_to_complex] using (integral_re hC_int).symm
  rw [hre_int]
  congr 1
  funext g
  exact re_star_dotProduct_self _

/-! ### The inverse under compression (`eq:invcompression`, [L17]) -/

/-- **[L17], lower bound** (Choi's inequality for the unital positive map `𝒯`):
`𝒯(H)⁻¹ ⪯ 𝒯(H⁻¹)` when `c · 1 ⪯ H(g)` for all `g`, `c > 0`. -/
theorem inv_gaussT_le_gaussT_inv {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hinv : GaussTIntegrable k fun g => (H g)⁻¹) {c : ℝ}
    (hc : 0 < c) (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) :
    (gaussT k H)⁻¹ ≤ gaussT k fun g => (H g)⁻¹ := by
  have hherm : (gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹).IsHermitian :=
    (gaussT_isHermitian fun g => (posDef_of_scalar_le hc (hH g)).inv.isHermitian).sub
      (gaussT_posDef_of_scalar_le hint hc hH).inv.isHermitian
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun ξ => ?_
  rw [inner_gaussT_inv_sub_inv hint hinv hc hH ξ]
  exact integral_nonneg_complex fun g =>
    (posDef_of_scalar_le hc (hH g)).inv.posSemidef.dotProduct_mulVec_nonneg _

/-- **[L17], upper bound** (general constant): if `c · 1 ⪯ H(g)` for all `g` with `c > 0` and
`A = 𝒯(H)`, then `𝒯(H⁻¹) − A⁻¹ ⪯ c⁻¹ A⁻¹ (𝒯(H²) − A²) A⁻¹` (`H(g)⁻¹ ⪯ c⁻¹` inside the squared
modulus). -/
theorem gaussT_inv_sub_inv_le {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hinv : GaussTIntegrable k fun g => (H g)⁻¹)
    (hsq : GaussTIntegrable k fun g => H g ^ 2) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) :
    gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹ ≤
      ((c⁻¹ : ℝ) : ℂ) •
        ((gaussT k H)⁻¹ * (gaussT k (fun g => H g ^ 2) - gaussT k H ^ 2) * (gaussT k H)⁻¹) := by
  set A := gaussT k H
  have hHherm : ∀ g, (H g).IsHermitian := fun g => (posDef_of_scalar_le hc (hH g)).isHermitian
  have hApd : A.PosDef := gaussT_posDef_of_scalar_le hint hc hH
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hApd.isUnit
  have hAinvh : A⁻¹ᴴ = A⁻¹ := hApd.inv.isHermitian.eq
  have hvar_h : (gaussT k (fun g => H g ^ 2) - A ^ 2).IsHermitian := by
    have hsq_h : (gaussT k fun g => H g ^ 2).IsHermitian :=
      gaussT_isHermitian fun g => by
        change ((H g) ^ 2)ᴴ = (H g) ^ 2
        rw [sq, Matrix.conjTranspose_mul, (hHherm g).eq]
    have hA2_h : (A ^ 2).IsHermitian := by
      change (A ^ 2)ᴴ = A ^ 2
      rw [sq, Matrix.conjTranspose_mul, hApd.isHermitian.eq]
    exact hsq_h.sub hA2_h
  have hR_h : (((c⁻¹ : ℝ) : ℂ) •
      (A⁻¹ * (gaussT k (fun g => H g ^ 2) - A ^ 2) * A⁻¹)).IsHermitian := by
    change (((c⁻¹ : ℝ) : ℂ) • (A⁻¹ * (gaussT k (fun g => H g ^ 2) - A ^ 2) * A⁻¹))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAinvh, hvar_h.eq, Matrix.mul_assoc]
  have hL_h : (gaussT k (fun g => (H g)⁻¹) - A⁻¹).IsHermitian :=
    (gaussT_isHermitian fun g => (posDef_of_scalar_le hc (hH g)).inv.isHermitian).sub
      hApd.inv.isHermitian
  have hD_h := hR_h.sub hL_h
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_h fun ξ => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · set η : Z × TensorPowerProfile ι k → ℂ := A⁻¹ *ᵥ ξ
    have hAη : A *ᵥ η = ξ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
    have hC_int := integrable_defect_inv hint hinv hc hH hAη
    have hL_eq : (star ξ ⬝ᵥ ((gaussT k (fun g => (H g)⁻¹) - A⁻¹) *ᵥ ξ)).re =
        ∫ g, (star (gaussDefect k H g *ᵥ η) ⬝ᵥ
          ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η))).re ∂cgaussPi ι := by
      rw [inner_gaussT_inv_sub_inv hint hinv hc hH ξ]
      simpa only [RCLike.re_to_complex] using (integral_re hC_int).symm
    have hL_re_int : Integrable (fun g => (star (gaussDefect k H g *ᵥ η) ⬝ᵥ
        ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η))).re) (cgaussPi ι) := by
      simpa only [RCLike.re_to_complex] using hC_int.re
    have hN_int := integrable_defect_normSq hint hsq hHherm η
    have hmono : ∫ g, (star (gaussDefect k H g *ᵥ η) ⬝ᵥ
          ((H g)⁻¹ *ᵥ (gaussDefect k H g *ᵥ η))).re ∂cgaussPi ι ≤
        c⁻¹ * ∫ g, ∑ z, ‖(gaussDefect k H g *ᵥ η) z‖ ^ 2 ∂cgaussPi ι := by
      rw [← integral_const_mul]
      exact integral_mono hL_re_int (hN_int.const_mul c⁻¹) fun g =>
        TC.re_dotProduct_mulVec_le_of_le (LC.inv_le_of_scalar_le hc (hH g)) _
    have hR_eq : (star ξ ⬝ᵥ ((((c⁻¹ : ℝ) : ℂ) •
          (A⁻¹ * (gaussT k (fun g => H g ^ 2) - A ^ 2) * A⁻¹)) *ᵥ ξ)).re =
        c⁻¹ * ∫ g, ∑ z, ‖(gaussDefect k H g *ᵥ η) z‖ ^ 2 ∂cgaussPi ι := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
        ← re_inner_gaussT_sq_sub_sq hint hsq hHherm η]
      congr 2
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star ξ ᵥ* A⁻¹ = star (A⁻¹ *ᵥ ξ) by rw [Matrix.star_mulVec, hAinvh]]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, hL_eq, hR_eq]
    exact hmono
  · have h' := hD_h.im_star_dotProduct_mulVec_self ξ
    rw [RCLike.im_to_complex] at h'
    exact h'.symm

/-- **[L17]** (`eq:invcompression`; plan: `T_inv_sub_inv`): if `H(g) ⪰ I/2` for all `g` and
`A = 𝒯(H)`, then `0 ⪯ 𝒯(H⁻¹) − A⁻¹ ⪯ 2 A⁻¹ (𝒯(H²) − A²) A⁻¹`. -/
theorem gaussT_inv_sub_inv {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hH : ∀ g, ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) (hint : GaussTIntegrable k H)
    (hinv : GaussTIntegrable k fun g => (H g)⁻¹) (hsq : GaussTIntegrable k fun g => H g ^ 2) :
    0 ≤ gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹ ∧
      gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹ ≤
        (2 : ℂ) •
          ((gaussT k H)⁻¹ * (gaussT k (fun g => H g ^ 2) - gaussT k H ^ 2) * (gaussT k H)⁻¹) := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨sub_nonneg.2 (inv_gaussT_le_gaussT_inv hint hinv hc hH), ?_⟩
  have h := gaussT_inv_sub_inv_le hint hinv hsq hc hH
  have e : (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) = 2 := by norm_num
  rwa [e] at h

/-! ### Scalar variance (`[L19]` (4)) -/

/-- **[L17] with a scalar variance** (`[L19]` (4), second row of `eq:moments`): if `c · 1 ⪯ H(g)`
for all `g` (`c > 0`) and `𝒯(H²) − 𝒯(H)² ⪯ v · 1` (`v ≥ 0`), then
`𝒯(H⁻¹) − 𝒯(H)⁻¹ ⪯ (v / c³) · 1` (`‖𝒯(H)⁻¹‖ ≤ c⁻¹`). -/
theorem gaussT_inv_sub_inv_le_of_var_le {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hinv : GaussTIntegrable k fun g => (H g)⁻¹)
    (hsq : GaussTIntegrable k fun g => H g ^ 2) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) {v : ℝ} (hv : 0 ≤ v)
    (hvar : gaussT k (fun g => H g ^ 2) - gaussT k H ^ 2 ≤ (v : ℂ) • 1) :
    gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹ ≤ ((v / c ^ 3 : ℝ) : ℂ) • 1 := by
  set A := gaussT k H
  have hApd : A.PosDef := gaussT_posDef_of_scalar_le hint hc hH
  have hAinvh : A⁻¹ᴴ = A⁻¹ := hApd.inv.isHermitian.eq
  have hAinv_le : A⁻¹ ≤ ((c⁻¹ : ℝ) : ℂ) • 1 := inv_gaussT_le_of_scalar_le hint hc hH
  have hAinv_0 : 0 ≤ A⁻¹ := hApd.inv.posSemidef.nonneg
  have h1 : A⁻¹ * (gaussT k (fun g => H g ^ 2) - A ^ 2) * A⁻¹ ≤ (v : ℂ) • (A⁻¹ * A⁻¹) := by
    have h := TC.conjTranspose_mul_mul_le hvar A⁻¹
    rw [hAinvh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
    exact h
  have h2 : A⁻¹ * A⁻¹ ≤ ((c⁻¹ * c⁻¹ : ℝ) : ℂ) • 1 :=
    mul_le_smul_one_of_commute (inv_nonneg.2 hc.le) hAinv_le hAinv_0 hAinv_le (Commute.refl A⁻¹)
  have h3 : (v : ℂ) • (A⁻¹ * A⁻¹) ≤ (v : ℂ) • (((c⁻¹ * c⁻¹ : ℝ) : ℂ) • 1) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 h2).smul (Complex.zero_le_real.2 hv)
  have h4 : ((c⁻¹ : ℝ) : ℂ) • (A⁻¹ * (gaussT k (fun g => H g ^ 2) - A ^ 2) * A⁻¹) ≤
      ((c⁻¹ : ℝ) : ℂ) • ((v : ℂ) • (((c⁻¹ * c⁻¹ : ℝ) : ℂ) • 1)) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 (h1.trans h3)).smul (Complex.zero_le_real.2 (inv_nonneg.2 hc.le))
  refine (gaussT_inv_sub_inv_le hint hinv hsq hc hH).trans (h4.trans_eq ?_)
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  field_simp [hne]

/-- **Norm form** (`[L19]` (4): each compressed inverse differs from the desired inverse by
`O(θ²(1 + b))`): under the hypotheses of `gaussT_inv_sub_inv_le_of_var_le`,
`‖𝒯(H⁻¹) − 𝒯(H)⁻¹‖ ≤ v / c³`. -/
theorem norm_gaussT_inv_sub_inv_le {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) (hinv : GaussTIntegrable k fun g => (H g)⁻¹)
    (hsq : GaussTIntegrable k fun g => H g ^ 2) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) {v : ℝ} (hv : 0 ≤ v)
    (hvar : gaussT k (fun g => H g ^ 2) - gaussT k H ^ 2 ≤ (v : ℂ) • 1) :
    ‖gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹‖ ≤ v / c ^ 3 := by
  have h0 : 0 ≤ gaussT k (fun g => (H g)⁻¹) - (gaussT k H)⁻¹ :=
    sub_nonneg.2 (inv_gaussT_le_gaussT_inv hint hinv hc hH)
  have hvc : 0 ≤ v / c ^ 3 := div_nonneg hv (pow_nonneg hc.le 3)
  refine TC.norm_le_of_le_le (Matrix.nonneg_iff_posSemidef.1 h0).isHermitian hvc ?_
    (gaussT_inv_sub_inv_le_of_var_le hint hinv hsq hc hH hv hvar)
  refine le_trans ?_ h0
  rw [neg_nonpos]
  exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hvc)).nonneg

/-! ### The first term of `eq:splitweights` (`[L18]` (3)) -/

/-- **[L17] for `H = 1 + λY`** (`[L18]` (3)): if `Y(g) ⪰ 0` for all `g`, `λ ≥ 0` and the first row
of `eq:moments` holds in the form `𝒯(Y²) − 𝒯(Y)² ⪯ 𝒯(Y)`, then
`0 ⪯ 𝒯((1 + λY)⁻¹) − (1 + λ𝒯(Y))⁻¹ ⪯ (λ/2) · 1`
(the correction `2λ² x (1 + λx)⁻²` with `x = 𝒯(Y)`). -/
theorem gaussT_inv_sub_inv_one_add_smul {k : ℕ} {Y : (ι → ℂ) → Matrix Z Z ℂ}
    (hYm : ∀ z z', AEStronglyMeasurable (fun g => Y g z z') (cgaussPi ι))
    (hY : GaussTIntegrable k Y) (hY2 : GaussTIntegrable k fun g => Y g ^ 2)
    (hpos : ∀ g, (Y g).PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hvar : gaussT k (fun g => Y g ^ 2) - gaussT k Y ^ 2 ≤ gaussT k Y) :
    0 ≤ gaussT k (fun g => (1 + (lam : ℂ) • Y g)⁻¹) - (1 + (lam : ℂ) • gaussT k Y)⁻¹ ∧
      gaussT k (fun g => (1 + (lam : ℂ) • Y g)⁻¹) - (1 + (lam : ℂ) • gaussT k Y)⁻¹ ≤
        ((lam / 2 : ℝ) : ℂ) • 1 := by
  have hHhalf : ∀ g, ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) ≤ 1 + (lam : ℂ) • Y g := by
    intro g
    have h1 : ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) ≤ (1 : Matrix Z Z ℂ) := by
      rw [Matrix.le_iff]
      have e : (1 : Matrix Z Z ℂ) - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) := by
        calc (1 : Matrix Z Z ℂ) - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ)
            = (1 : ℂ) • (1 : Matrix Z Z ℂ) - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) := by
                rw [one_smul]
          _ = ((1 : ℂ) - ((1 / 2 : ℝ) : ℂ)) • (1 : Matrix Z Z ℂ) := (sub_smul _ _ _).symm
          _ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Z Z ℂ) := by congr 1; norm_num
      rw [e]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num))
    exact h1.trans (le_add_of_nonneg_right ((hpos g).smul (Complex.zero_le_real.2 hlam)).nonneg)
  have hHmeas : ∀ z z', AEStronglyMeasurable (fun g => (1 + (lam : ℂ) • Y g) z z') (cgaussPi ι) := by
    intro z z'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact aestronglyMeasurable_const.add ((hYm z z').const_mul (lam : ℂ))
  have hHint : GaussTIntegrable k fun g => 1 + (lam : ℂ) • Y g :=
    gaussTIntegrable_const_add_smul hY 1 (lam : ℂ)
  have hH2 : GaussTIntegrable k fun g => (1 + (lam : ℂ) • Y g) ^ 2 :=
    gaussTIntegrable_const_add_smul_sq hY hY2 1 (lam : ℂ)
  have hHinv : GaussTIntegrable k fun g => (1 + (lam : ℂ) • Y g)⁻¹ :=
    gaussTIntegrable_inv hHmeas (by norm_num : (0 : ℝ) < 1 / 2) hHhalf
  have hbase := gaussT_inv_sub_inv hHhalf hHint hHinv hH2
  have hT_eq : gaussT k (fun g => 1 + (lam : ℂ) • Y g) = 1 + (lam : ℂ) • gaussT k Y :=
    gaussT_one_add_smul hY (lam : ℂ)
  have hvar_eq : gaussT k (fun g => (1 + (lam : ℂ) • Y g) ^ 2) -
        (1 + (lam : ℂ) • gaussT k Y) ^ 2 =
      ((lam : ℂ) ^ 2) • (gaussT k (fun g => Y g ^ 2) - gaussT k Y ^ 2) := by
    simpa only [hT_eq] using gaussT_sq_sub_sq_const_add_smul hY hY2 1 (lam : ℂ)
  rw [hT_eq, hvar_eq] at hbase
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have hX_psd : (gaussT k Y).PosSemidef := gaussT_posSemidef hY hpos
  have hB_h : ((1 + (lam : ℂ) • gaussT k Y)⁻¹)ᴴ = (1 + (lam : ℂ) • gaussT k Y)⁻¹ :=
    (LC.posDef_one_add_smul hX_psd hlam).inv.isHermitian.eq
  have hstep1 := TC.conjTranspose_mul_mul_le hvar (1 + (lam : ℂ) • gaussT k Y)⁻¹
  rw [hB_h] at hstep1
  have hstep2 : (2 : ℂ) •
      ((1 + (lam : ℂ) • gaussT k Y)⁻¹ *
        ((lam : ℂ) ^ 2 • (gaussT k (fun g => Y g ^ 2) - gaussT k Y ^ 2)) *
        (1 + (lam : ℂ) • gaussT k Y)⁻¹) ≤
      ((2 * lam ^ 2 : ℝ) : ℂ) •
        ((1 + (lam : ℂ) • gaussT k Y)⁻¹ * gaussT k Y * (1 + (lam : ℂ) • gaussT k Y)⁻¹) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show (2 : ℂ) * (lam : ℂ) ^ 2 = ((2 * lam ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 hstep1).smul (Complex.zero_le_real.2 (by positivity))
  exact hstep2.trans (two_mul_sq_smul_inv_conj_le hX_psd hlam)

end

end Indefinite.LApp
