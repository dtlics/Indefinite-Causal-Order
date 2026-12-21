import Indefinite.LAppGaussMoments
import QIT.Symmetry.UnitaryTwirl
import QIT.Util.Matrix.PosSqrt
import ICO.MHHaarInverseTransport
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Bell-pair supply of `eq:deriv`, part A: pairs, the supply state, the Gaussian bound

Tier C module `LAppSupplyA`. It is the first half of `LAppSupply` (claim `[H24]`), split off for
size. `LAppSupply` imports and re-exports it, so consumers import only `LAppSupply`.

**Paper.** Appendix E (`sampling.tex`), subsection `app:supply` ("Averaging a derivative over Pauli
directions"): equation `eq:deriv` and the paragraphs before and after it.
* The pair: each use of `U` "creates the state `p(U)=(U⊗I)|Φ_n⟩`, with the second half in the
  environment".
* The supply state `ρ = E_U (|p(U)⟩⟨p(U)|)^{⊗2m}` and `Q_H = ∑_{i≤2m} H_iᵀ` on the second halves;
  "Right invariance gives `[ρ,Q_H]=0`". `D = gg†` is taken "with the retained legs first".
* The second inequality of `eq:deriv`: `Q_H = 𝒯(Tr(Hᵀ D))`, and the analysis map
  `ψ ↦ ⟨q(g)|ψ⟩` is isometric, so `‖ℬ𝒜‖_HS ≤ ‖ℬ‖_HS`.
* The supply measure: `g` is drawn with density `‖ρ^{1/2} q(g)‖²`, and "the resulting supply states
  average to `ρ`". After Pauli completeness the integrand involves `M(g) = (D - av(D) I)/n`.
* For `eq:gen`: directional forms have gamma shape `n + Bin(l, 1/n)` because the retained halves
  average to the maximally mixed state.

**Plan.**
* lower-bound appendix outline:
  * claim `[H24]` (Part 1.D) and its proof steps (3)–(5) (Part 2), for `[ρ, Q_H] = 0` and the
    second inequality;
  * `[H25]` step (1) (the retained halves are maximally mixed);
  * module `LAppSupply` in §5.4;
  * flag FL10 (pointwise integrals instead of the `L²` isometry `W`; here
    `norm_integral_tensor_conj_le` of `LAppGaussRes`).
* Tier C outline: Part 5.8 (row `LAppSupply`), Part 6 rows X7 (Gaussian resolution) and
  X12 (Haar calculus).

## Names (plan or paper → Lean)

| plan or paper | here |
|---|---|
| `p(U) = (U ⊗ I)\|Φ_n⟩` | `supplyPair U` (retained leg first) |
| `v^{⊗k}`, `p(U)^{⊗k}` | `tpVec v k`, `tpVec (supplyPair U) k` (tensor coordinates) |
| `p(U)^{⊗k}` in `Sym^k` | `supplyVec k U` (occupation basis) |
| `ρ` | `supplyState (2 * m)` (occupation basis), `supplyState k` for `k` pairs |
| `ρ^{1/2}` | `supplySqrt k` (QIT `psdSqrt`) |
| purification of `ρ` | `supplyPurif k` (center first, the input of `gaussBra` and `gaussNu`) |
| `Q_H = ∑ᵢ H_iᵀ` | `symOneBody k ((H)ᵀ ⊗ₖ 1)` (`LAppGaussMomentsA`) |
| `M(g) = (D - av(D) I)/n` | `supplyM g` |
| second inequality of `eq:deriv` | `hs_le_integral_gauss` |

## Conventions

* `c : Type` is the leg type and `n = Fintype.card c`. The Haar measure is QIT's
  `unitaryHaarMeasure (a := c)` on `Matrix.unitaryGroup c ℂ`. It is a left-invariant
  probability measure, needs `[Nonempty c]`, and is also right invariant (ICO
  `MHHaarInverseTransport`).
* **Retained leg first.** A pair is a vector of `ℂ^{c × c}`. Its first coordinate is the retained
  leg (the second half of `|Φ_n⟩`, which stays in the environment), and its second is the leg `U`
  acts on: `supplyPair U (j, i) = U i j / √n`. This is the convention of `eq:moments` in
  `LAppGaussMoments`, where the first coordinate of `g : c × c → ℂ` is the row of `gaussMat g` and
  the leg tested by `D = gg†`.
* The transpose trick reads `p(UV) = (Vᵀ ⊗ 1) p(U)` (`supplyPair_mul`). So the right derivative
  `U ↦ U e^{itH}` inserts `i Hᵀ` on the retained leg. On `k` pairs this gives
  `i ∑ₜ (Hᵀ ⊗ 1)ₜ = i Q_H`: `tpOneBody k (Hᵀ ⊗ₖ 1)` in tensor coordinates, and
  `symOneBody k (Hᵀ ⊗ₖ 1)` on `Sym^k`. For traceless `H` the latter is `gaussTs k (Tr(Hᵀ D))`
  (`gaussTs_trace_pauli`).
* Tensor coordinates are QIT's `TensorPower (c × c) k`. Occupation coordinates of `Sym^k` are
  `TensorPowerProfile (c × c) k`, with `E = ICO.MHSymmetric.occupationEmbedding k` and
  `E *ᵥ supplyVec k U = p(U)^{⊗k}`. The paper's `ρ` is `E ρ_k E†` with `ρ_k = supplyState k`.
* Haar integrals are entrywise integrals of complex functions; there are no matrix-valued Bochner
  integrals. Hilbert–Schmidt norms are double sums of squared entries, and Euclidean norms are sums
  of squares. (`Indefinite.hsNormSq` exists only for square matrices.)

## Consumers

* `LAppSupply`: everything below. `supplyState_commute` and `supplySqrt_commute` give
  `[ρ, Q_H] = 0`, and `hs_le_integral_gauss` is the second inequality of `eq_deriv`.
* `LAppGenerator` (`[H25]`):
  * `gaussNu k (supplyPurif k)` is the supply measure, by `sum_normSq_gaussBra_supplyPurif`
    (density `‖ρ^{1/2} q(g)‖²`) and `sum_normSq_supplyPurif` (mass one);
  * `inner_kronecker_supplyPurif` turns `countWeight_eq_inner` into `Tr(P_K ρ)`;
  * `supplyState_conj_retained` rotates a direction `z` to a basis vector (with `legUnitary`,
    `dirCount_eq_conj`), and `sum_retainedCount_supplyState` gives the binomial law
    `Bin(l, 1/n)` of the count (shape `n + Bin(l, 1/n)`, `[H25](1)`);
  * `supplyM` is `M(g)`.
* `LAppReserve`, `LAppDerivUV`: `integral_supplySqrt_gaussQ` ("the supply states average to
  `ρ`") and `trace_mul_supplyState`.

## Proof routes

* `supplyPair_mul`, `supplyPair_smul`, `tpVec_smul`: entrywise (`Matrix.mulVec`,
  `Matrix.kroneckerMap_apply`, `Matrix.one_apply`, `Fintype.sum_prod_type`;
  `Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_fin`).
* `sum_normSq_supplyPair`, `sum_supplyPair_mul_conj`, `star_supplyPair_kronecker_mulVec`: the
  columns of a unitary are orthonormal (`Matrix.mem_unitaryGroup_iff'`: `star U * U = 1`) and
  `‖(√n)⁻¹‖² = n⁻¹`.
* `occupationEmbedding_mulVec_supplyVec`: `Matrix.mulVec_smul`,
  `occupationEmbedding_mulVec_gaussQ`, `gaussQTensor`, and `√(k!) ≠ 0`.
* Integrability on the unitary group: the integrands are continuous (`continuous_supplyVec`,
  through `continuous_subtype_val`) on a compact space (QIT `unitaryGroupCompactSpace`), and the
  Haar measure is finite.
* `supplyState_posSemidef`, `trace_supplyState`, `trace_mul_supplyState`: exchange the finite
  sums with the integral (`integral_finset_sum`, `integral_mul_left`); `trace_supplyState` also
  uses `occupationEmbedding_gram`, `occupationEmbedding_mulVec_supplyVec` and
  `sum_normSq_supplyPair` (`∑_w ∏ₜ |p_{wₜ}|² = (∑ₓ |pₓ|²)^k`).
* `supplyState_conj_retained`: `(occupationRotation W k)ᴴ *ᵥ supplyVec k U = supplyVec k (U V̄)`,
  where `V̄ = V.map conj` is unitary (`gaussQ_mulVec_unitary` for `W⁻¹`, `supplyPair_mul`). Then
  use right invariance of the Haar measure (`MeasureTheory.Measure.IsMulRightInvariant`, ICO
  `MHHaarInverseTransport`; `integral_mul_right_eq_self`).
* `supplyState_commute`: the same right invariance with `V` and `ψ_{UV} = R_{Vᵀ ⊗ 1} ψ_U` gives
  `R ρ R† = ρ` for `R = occupationRotation (Vᵀ ⊗ 1) k`. Differentiate along
  `V = exp(itB)` with `B` Hermitian, `d/dt R = i symOneBody k (Bᵀ ⊗ 1)` at `0` (the one-body
  operator is the derivative of the tensor power), and extend to all `A = B₁ + i B₂` by
  linearity (`symOneBody_add`, `symOneBody_smul`). Alternative: both sides are entrywise
  polynomial identities in `U`.
* `supplySqrt_commute`: `CFC.sqrt` of a matrix commuting with `X` commutes with `X`
  (`Commute.cfc`-type lemmas, or `psdSqrt` is a polynomial in `ρ` by Lagrange interpolation on
  the spectrum).
* `inner_kronecker_supplyPurif`, `sum_normSq_supplyPurif`, `sum_normSq_gaussBra_supplyPurif`:
  `supplyPurif k (z, p) = S p z` with `S = supplySqrt k` Hermitian (`supplySqrt_isHermitian`,
  `supplySqrt_mul_self`), so `⟨ξ, (1 ⊗ X) ξ⟩ = Tr(S X S) = Tr(X ρ)` and
  `(gaussBra k g *ᵥ ξ) z = conj ((S *ᵥ q(g)) z)` (`gaussBra_mulVec_apply`, `gaussAmp`).
* `integral_supplySqrt_gaussQ`: expand `S *ᵥ q(g)`, integrate term by term with
  `integral_gaussQ_mul_conj` (`∫ q q† = 1`), then `S S† = S S = ρ`.
* `sum_retainedCount_supplyState`: for fixed unitary `U`, `|supplyVec k U p|²` is the multinomial
  law of the profile `p` for `k` draws from `x ↦ |p(U)_x|²`. Its retained marginal is uniform:
  `∑ᵢ |p(U)_{(j,i)}|² = 1/n` by `sum_supplyPair_mul_conj`. Pull the profile sum back to words
  (`occupationEmbedding_mulVec_supplyVec`, `occupationEmbedding_gram`: `∑_p |ψ_p|² f(p) =
  ∑_w |(Eψ)_w|² f(type w)` for type-class functions `f`), then sum out the `U` legs. The result is
  independent of `U`, so the Haar average is trivial.
* `hs_le_integral_gauss`: rewrite `symOneBody k ((H a)ᵀ ⊗ₖ 1) = gaussTs k (Tr(H aᵀ D))`
  (`gaussTs_trace_pauli`). The `(y, p)` entry of the sum is then
  `∫ (∑ₐ Tr(H aᵀ D(g)) (B a *ᵥ q(g)) y) conj (q(g) p) dμ` (linearity of the integral,
  integrability from `gaussTsIntegrable_gaussD_apply` / `gaussTsIntegrable_gaussQuad`).
  Conclude with `norm_integral_tensor_conj_le` (`V = Y`; measurability from continuity,
  integrability of `g ↦ ∑_y |a(g)_y|²` from the polynomial bound `norm_gaussQ_le` and
  `cgaussPi` moments).

Private helpers, if any, go in the namespace `Indefinite.LApp.LAppSupplyAux`.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {c : Type} [Fintype c] [DecidableEq c]

/-! ### One pair `p(U)` -/

/-- The pair `p(U) = (U ⊗ 1)|Φ_n⟩ ∈ ℂ^c ⊗ ℂ^c` with `n = card c`, written with the **retained
leg first**: `p(U)_{(j, i)} = U_{ij} / √n`. The retained leg is the second half of `|Φ_n⟩`, which
stays in the environment and is tested by `D` in `eq:moments`. The definition takes any matrix
`U`, because the curves of `hasDerivAt_supplyHist` (`LAppSupply`) leave the unitary group. -/
def supplyPair (U : Matrix c c ℂ) : c × c → ℂ :=
  fun x => (Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ * U x.2 x.1

omit [DecidableEq c] in
theorem supplyPair_apply (U : Matrix c c ℂ) (j i : c) :
    supplyPair U (j, i) = (Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ * U i j :=
  rfl

/-- Right multiplication acts on the retained leg: `p(U V) = (Vᵀ ⊗ 1) p(U)`. This is the
transpose trick `(V ⊗ 1)|Φ⟩ = (1 ⊗ Vᵀ)|Φ⟩`. Hence the right derivative along `U ↦ U e^{itH}`
inserts `i Hᵀ` on the retained leg. -/
theorem supplyPair_mul (U V : Matrix c c ℂ) :
    supplyPair (U * V) = (Vᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ supplyPair U := by
  funext ⟨j, i⟩
  simp only [supplyPair_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [if_true, mul_one]
    ring
  · intro i' _ hi'
    simp only [if_neg (Ne.symm hi'), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `p(ζ U) = ζ p(U)`: the pair is linear in `U` ("`U` only occurs in the forward direction"). -/
theorem supplyPair_smul (ζ : ℂ) (U : Matrix c c ℂ) : supplyPair (ζ • U) = ζ • supplyPair U := by
  funext ⟨j, i⟩
  simp only [supplyPair_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For unitary `U`, `p(U)` is a unit vector. -/
theorem sum_normSq_supplyPair [Nonempty c] {U : Matrix c c ℂ}
    (hU : U ∈ Matrix.unitaryGroup c ℂ) : ∑ x, ‖supplyPair U x‖ ^ 2 = 1 := by
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hcol : ∀ j : c, ∑ i, ‖U i j‖ ^ 2 = 1 := by
    intro j
    have h := congrArg Complex.re (congrFun (congrFun hUU j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    have hcm : star (U i j) * U i j = ((‖U i j‖ ^ 2 : ℝ) : ℂ) := by
      change conj (U i j) * U i j = ((‖U i j‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hcm, Complex.ofReal_re]
  have hsqrt : ‖(Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹‖ ^ 2 = (Fintype.card c : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hc : (Fintype.card c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [supplyPair_apply, norm_mul, mul_pow, hsqrt, ← Finset.mul_sum, hcol, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- For unitary `U`, the retained half of `p(U)` is maximally mixed:
`∑ᵢ p(U)_{(j,i)} conj p(U)_{(j',i)} = δ_{jj'}/n`. -/
theorem sum_supplyPair_mul_conj {U : Matrix c c ℂ} (hU : U ∈ Matrix.unitaryGroup c ℂ)
    (j j' : c) :
    ∑ i, supplyPair U (j, i) * conj (supplyPair U (j', i)) =
      if j = j' then (Fintype.card c : ℂ)⁻¹ else 0 := by
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hsqrt : (Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ * (Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ =
      (Fintype.card c : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have hsum : ∑ i, supplyPair U (j, i) * conj (supplyPair U (j', i)) =
      (Fintype.card c : ℂ)⁻¹ * (Uᴴ * U) j' j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [supplyPair_apply, map_mul, map_inv₀, Complex.conj_ofReal,
      Matrix.conjTranspose_apply]
    calc (Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ * U i j *
            ((Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ * conj (U i j'))
        = ((Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹ * (Real.sqrt (Fintype.card c : ℝ) : ℂ)⁻¹) *
            (star (U i j') * U i j) := by
          change _ = _ * (conj (U i j') * U i j)
          ring
      _ = (Fintype.card c : ℂ)⁻¹ * (star (U i j') * U i j) := by rw [hsqrt]
  rw [hsum, hUU, Matrix.one_apply]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Expectations of retained-leg operators: `⟨p(U), (A ⊗ 1) p(U)⟩ = Tr(A)/n` for unitary `U`. In
particular `⟨p(U), (Hᵀ ⊗ 1) p(U)⟩ = 0` for traceless `H`, which is the orthogonality behind the
first inequality of `eq:deriv` (`[H24](3)`). -/
theorem star_supplyPair_kronecker_mulVec {U : Matrix c c ℂ} (hU : U ∈ Matrix.unitaryGroup c ℂ)
    (A : Matrix c c ℂ) :
    star (supplyPair U) ⬝ᵥ ((A ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ supplyPair U) =
      (Fintype.card c : ℂ)⁻¹ * A.trace := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hinner : ∀ j i : c,
      ∑ j', ∑ i', A j j' * (if i = i' then (1 : ℂ) else 0) * supplyPair U (j', i') =
        ∑ j', A j j' * supplyPair U (j', i) := by
    intro j i
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [Ne.symm hi']
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp_rw [hinner, Finset.mul_sum]
  calc ∑ j, ∑ i, ∑ j', star (supplyPair U (j, i)) * (A j j' * supplyPair U (j', i))
      = ∑ j, ∑ j', A j j' * ∑ i, supplyPair U (j', i) * conj (supplyPair U (j, i)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change conj (supplyPair U (j, i)) * (A j j' * supplyPair U (j', i)) = _
        ring
    _ = ∑ j, ∑ j', A j j' * (if j' = j then (Fintype.card c : ℂ)⁻¹ else 0) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [sum_supplyPair_mul_conj hU j' j]
    _ = ∑ j, A j j * (Fintype.card c : ℂ)⁻¹ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj']
        · intro h
          exact absurd (Finset.mem_univ j) h
    _ = (Fintype.card c : ℂ)⁻¹ * A.trace := by
        rw [Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change A j j * _ = _ * A j j
        ring

/-! ### Tensor powers of a pair -/

/-- The tensor power `v^{⊗k}` in QIT's recursive coordinates. The word `w` has the coordinate
`∏ₜ v_{wₜ}`, read through `QIT.tensorPowerEquiv`. For `v = p(U)` this is the supply
`p(U)^{⊗k}`. -/
def tpVec {ι : Type*} [DecidableEq ι] (v : ι → ℂ) (k : ℕ) : QIT.TensorPower ι k → ℂ :=
  fun w => ∏ t, v (QIT.tensorPowerEquiv k w t)

theorem tpVec_apply {ι : Type*} [DecidableEq ι] (v : ι → ℂ) (k : ℕ) (w : QIT.TensorPower ι k) :
    tpVec v k w = ∏ t, v (QIT.tensorPowerEquiv k w t) :=
  rfl

/-- `(ζ v)^{⊗k} = ζ^k v^{⊗k}`. -/
theorem tpVec_smul {ι : Type*} [DecidableEq ι] (ζ : ℂ) (v : ι → ℂ) (k : ℕ) :
    tpVec (ζ • v) k = ζ ^ k • tpVec v k := by
  funext w
  simp only [tpVec_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin]

/-- The supply `p(U)^{⊗k}` in the occupation basis of `Sym^k(ℂ^c ⊗ ℂ^c)`, namely
`√(k!) q(p(U))` (`gaussQ`). Embedded in the tensor power it is `p(U)^{⊗k}`
(`occupationEmbedding_mulVec_supplyVec`). -/
def supplyVec (k : ℕ) (U : Matrix c c ℂ) : TensorPowerProfile (c × c) k → ℂ :=
  (Real.sqrt (k ! : ℝ) : ℂ) • gaussQ k (supplyPair U)

/-- `E ψ_U = p(U)^{⊗k}` with `E = ICO.MHSymmetric.occupationEmbedding k` and `ψ_U = supplyVec k U`
(from `occupationEmbedding_mulVec_gaussQ`). -/
theorem occupationEmbedding_mulVec_supplyVec (k : ℕ) (U : Matrix c c ℂ) :
    ICO.MHSymmetric.occupationEmbedding (a := c × c) k *ᵥ supplyVec k U =
      tpVec (supplyPair U) k := by
  rw [supplyVec, Matrix.mulVec_smul, occupationEmbedding_mulVec_gaussQ]
  funext w
  have hk : (Real.sqrt (k ! : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)).ne'
  simp only [Pi.smul_apply, smul_eq_mul, gaussQTensor, tpVec_apply]
  exact mul_div_cancel₀ _ hk

/-- The coordinates of `supplyVec k U` are polynomials in the entries of `U`. -/
theorem continuous_supplyVec (k : ℕ) (p : TensorPowerProfile (c × c) k) :
    Continuous fun U : Matrix c c ℂ => supplyVec k U p := by
  have hp : Continuous (supplyPair (c := c)) :=
    continuous_pi fun x => continuous_const.mul ((continuous_apply x.1).comp (continuous_apply x.2))
  exact continuous_const.mul ((continuous_gaussQ k p).comp hp)

/-- The retained-row occupation `j ↦ ∑_α n_{(j, α)}` of an occupation profile of
`Sym^k(ℂ^c ⊗ ℂ^c)`. It counts the pairs whose retained leg is in the basis state `j`; as a
function of `j` it is the vector of the `rowCount j` of `LAppGaussMGF`. -/
def retainedCount {k : ℕ} (p : TensorPowerProfile (c × c) k) (j : c) : ℕ :=
  ∑ α, p.1 (j, α)

/-! ### The supply state `ρ` -/

section State

variable [Nonempty c]

/-- The supply state `ρ_k = E_U (|p(U)⟩⟨p(U)|)^{⊗k}` in the occupation basis of
`Sym^k(ℂ^c ⊗ ℂ^c)`, as an entrywise Haar integral (paper: `ρ`, with `k = 2m`). The paper's operator
on `(ℂ^c ⊗ ℂ^c)^{⊗k}` is `E ρ_k E†` with `E = occupationEmbedding k`. -/
def supplyState (k : ℕ) :
    Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ :=
  Matrix.of fun p p' =>
    ∫ U, supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p')
      ∂QIT.unitaryHaarMeasure (a := c)

theorem supplyState_apply (k : ℕ) (p p' : TensorPowerProfile (c × c) k) :
    supplyState k p p' =
      ∫ U, supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p')
        ∂QIT.unitaryHaarMeasure (a := c) :=
  rfl

namespace LAppSupplyAux

private theorem integrable_on_unitary [Nonempty c] {f : Matrix.unitaryGroup c ℂ → ℂ}
    (hf : Continuous f) : Integrable f (QIT.unitaryHaarMeasure (a := c)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_supplyVec_entry (k : ℕ) (p : TensorPowerProfile (c × c) k) :
    Continuous fun U : Matrix.unitaryGroup c ℂ => supplyVec k (U : Matrix c c ℂ) p :=
  (continuous_supplyVec k p).comp continuous_subtype_val

private theorem integrable_supplyVec_mul_conj [Nonempty c] (k : ℕ)
    (p p' : TensorPowerProfile (c × c) k) :
    Integrable (fun U : Matrix.unitaryGroup c ℂ =>
      supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p'))
      (QIT.unitaryHaarMeasure (a := c)) :=
  integrable_on_unitary ((continuous_supplyVec_entry k p).mul
    (Complex.continuous_conj.comp (continuous_supplyVec_entry k p')))

private theorem occupationRotation_inv (W : Matrix.unitaryGroup (c × c) ℂ) (k : ℕ) :
    ICO.MHSymmetric.occupationRotation W⁻¹ k = (ICO.MHSymmetric.occupationRotation W k)ᴴ := by
  have hU : (unitaryTensorPowerMatrix W⁻¹ k :
        Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) =
      (unitaryTensorPowerMatrix W k :
        Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ)ᴴ := by
    rw [unitaryTensorPowerMatrix_conjTranspose]
  simp only [ICO.MHSymmetric.occupationRotation, hU, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private def conjMatrix (V : Matrix c c ℂ) : Matrix c c ℂ :=
  Matrix.of fun i j => conj (V i j)

private theorem conjMatrix_mem_unitaryGroup {V : Matrix c c ℂ}
    (hV : V ∈ Matrix.unitaryGroup c ℂ) : conjMatrix V ∈ Matrix.unitaryGroup c ℂ := by
  have h1 : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hV
  have h2 : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mem_unitaryGroup_iff]
  change conjMatrix V * (conjMatrix V)ᴴ = 1
  ext i j
  have hij := congrArg conj (congrFun (congrFun h2 i) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul,
    Matrix.one_apply] at hij
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, conjMatrix, Matrix.of_apply,
    Matrix.one_apply]
  calc ∑ l, conj (V i l) * star (conj (V j l))
      = ∑ l, conj (V i l) * conj (star (V j l)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        change conj (V i l) * conj (conj (V j l)) = conj (V i l) * conj (conj (V j l))
        rfl
    _ = if i = j then 1 else 0 := by
        simpa only [apply_ite conj, map_one, map_zero] using hij

private theorem conjMatrix_transpose (V : Matrix c c ℂ) : (conjMatrix V)ᵀ = Vᴴ := by
  ext i j
  rfl

private theorem sum_normSq_tpVec {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (k : ℕ) :
    ∑ w : QIT.TensorPower ι k, ‖tpVec v k w‖ ^ 2 = (∑ x, ‖v x‖ ^ 2) ^ k := by
  rw [← Equiv.sum_comp (tensorPowerEquiv (a := ι) k).symm]
  have h : ∀ f : Fin k → ι,
      ‖tpVec v k ((tensorPowerEquiv (a := ι) k).symm f)‖ ^ 2 = ∏ t, ‖v (f t)‖ ^ 2 := by
    intro f
    simp only [tpVec_apply, Equiv.apply_symm_apply, norm_prod, Finset.prod_pow]
  simp_rw [h]
  rw [← Fintype.prod_sum fun (_ : Fin k) x => ‖v x‖ ^ 2, Finset.prod_const, Finset.card_fin]

private theorem tpVec_mulVec_of_one {r : ℕ} (M : Matrix (c × c) (c × c) ℂ) (v : c × c → ℂ) :
    Matrix.of (fun w w' => ∏ t : Fin r, M (tensorPowerEquiv r w t) (tensorPowerEquiv r w' t)) *ᵥ
      tpVec v r = tpVec (M *ᵥ v) r := by
  funext w
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, tpVec_apply]
  rw [← Equiv.sum_comp (tensorPowerEquiv (a := c × c) r).symm]
  simp only [Equiv.apply_symm_apply]
  have h := Fintype.prod_sum fun (t : Fin r) (x : c × c) => M (tensorPowerEquiv r w t) x * v x
  rw [h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

private theorem unitaryTensorPowerMatrix_mulVec_tpVec (W : Matrix.unitaryGroup (c × c) ℂ) (k : ℕ)
    (v : c × c → ℂ) :
    (unitaryTensorPowerMatrix W k :
        Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) *ᵥ tpVec v k =
      tpVec ((W : Matrix (c × c) (c × c) ℂ) *ᵥ v) k := by
  have heq : (unitaryTensorPowerMatrix W k :
        Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) =
      Matrix.of fun w w' =>
        ∏ t : Fin k, (W : Matrix (c × c) (c × c) ℂ) (tensorPowerEquiv k w t)
          (tensorPowerEquiv k w' t) := by
    ext w w'
    exact unitaryTensorPowerMatrix_apply_eq_fin_prod W k w w'
  rw [heq]
  exact tpVec_mulVec_of_one _ _

private theorem occupationRotation_mul_eq_mul_of_conj {k : ℕ}
    {M : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ}
    {R : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ}
    (hR : Rᴴ * R = 1) (hconj : Rᴴ * M * R = M) : R * M = M * R := by
  have hRR : R * Rᴴ = 1 := mul_eq_one_comm.mp hR
  calc R * M = R * (Rᴴ * M * R) := by rw [hconj]
    _ = (R * Rᴴ) * M * R := by simp only [Matrix.mul_assoc]
    _ = M * R := by rw [hRR, Matrix.one_mul]

section MatrixExp
open scoped Matrix.Norms.Operator

private def expI (B : Matrix c c ℂ) (t : ℝ) : Matrix c c ℂ :=
  NormedSpace.exp (t • (Complex.I • B))

private theorem expI_zero (B : Matrix c c ℂ) : expI B 0 = 1 := by
  dsimp only [expI]
  rw [zero_smul, NormedSpace.exp_zero]

private theorem hasDerivAt_expI (B : Matrix c c ℂ) (i j : c) :
    HasDerivAt (fun t : ℝ => expI B t i j) ((Complex.I • B) i j) 0 := by
  let ev : Matrix c c ℂ →L[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (𝔸 := Matrix c c ℂ) (Complex.I • B) 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact ev.hasFDerivAt.comp_hasDerivAt 0 h

private theorem expI_mem_unitary {B : Matrix c c ℂ} (hB : B.IsHermitian) (t : ℝ) :
    expI B t ∈ Matrix.unitaryGroup c ℂ := by
  have hskew : (t • (Complex.I • B))ᴴ = -(t • (Complex.I • B)) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Complex.real_smul, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    have hBij : conj (B j i) = B i j := congrFun (congrFun hB.eq i) j
    rw [hBij]
    ring
  have hstar : (expI B t)ᴴ = NormedSpace.exp (-(t • (Complex.I • B))) := by
    dsimp only [expI]
    rw [← Matrix.exp_conjTranspose, hskew]
  have hc : Commute (t • (Complex.I • B)) (-(t • (Complex.I • B))) :=
    (Commute.refl _).neg_right
  rw [Matrix.mem_unitaryGroup_iff]
  change expI B t * (expI B t)ᴴ = 1
  rw [hstar, expI, ← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]

end MatrixExp

private theorem hasDerivAt_tp_entry (k : ℕ) (W : ℝ → Matrix (c × c) (c × c) ℂ)
    (X : Matrix (c × c) (c × c) ℂ) (hW0 : W 0 = 1)
    (hW : ∀ a b, HasDerivAt (fun t => W t a b) (X a b) 0)
    (w w' : QIT.TensorPower (c × c) k) :
    HasDerivAt (fun t => ∏ s : Fin k, W t (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s))
      (tpOneBody k X w w') 0 := by
  have h := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin k)))
    (f := fun s t => W t (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s))
    (f' := fun s => X (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s))
    (x := 0) fun s _ => hW _ _
  have h' : HasDerivAt
      (fun t => ∏ s : Fin k, W t (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s))
      (∑ s : Fin k, (∏ r ∈ Finset.univ.erase s,
        W 0 (tensorPowerEquiv k w r) (tensorPowerEquiv k w' r)) *
        X (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s)) 0 := by
    have hf : (∏ s : Fin k, fun t => W t (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s)) =
        fun t => ∏ s : Fin k, W t (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s) :=
      funext fun t => Finset.prod_apply t _ _
    rw [hf] at h
    simpa only [smul_eq_mul] using h
  refine h'.congr_deriv ?_
  rw [tpOneBody, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tpSite_apply, hW0]
  by_cases hagree : ∀ r, r ≠ s → tensorPowerEquiv k w r = tensorPowerEquiv k w' r
  · rw [if_pos hagree]
    have hprod : ∏ r ∈ Finset.univ.erase s,
        (1 : Matrix (c × c) (c × c) ℂ) (tensorPowerEquiv k w r) (tensorPowerEquiv k w' r) = 1 :=
      Finset.prod_eq_one fun r hr => by
        rw [hagree r (Finset.ne_of_mem_erase hr), Matrix.one_apply_eq]
    rw [hprod, one_mul]
  · rw [if_neg hagree]
    push Not at hagree
    obtain ⟨r, hrs, hrne⟩ := hagree
    have hprod : ∏ r' ∈ Finset.univ.erase s,
        (1 : Matrix (c × c) (c × c) ℂ) (tensorPowerEquiv k w r') (tensorPowerEquiv k w' r') = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩)
        (Matrix.one_apply_ne hrne)
    rw [hprod, zero_mul]

private theorem commute_symOneBody_of_commute_rotation {k : ℕ}
    {M : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ}
    (hcomm : ∀ (V : Matrix.unitaryGroup c ℂ) (W : Matrix.unitaryGroup (c × c) ℂ),
      (W : Matrix (c × c) (c × c) ℂ) = (V : Matrix c c ℂ) ⊗ₖ (1 : Matrix c c ℂ) →
      ICO.MHSymmetric.occupationRotation W k * M =
        M * ICO.MHSymmetric.occupationRotation W k)
    (A : Matrix c c ℂ) :
    Commute M (symOneBody k (A ⊗ₖ (1 : Matrix c c ℂ))) := by
  have hherm : ∀ B : Matrix c c ℂ, B.IsHermitian →
      Commute M (symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ))) := by
    intro B hB
    let Vfun : ℝ → Matrix.unitaryGroup c ℂ := fun t => ⟨expI B t, expI_mem_unitary hB t⟩
    let Wmat : ℝ → Matrix (c × c) (c × c) ℂ := fun t => expI B t ⊗ₖ (1 : Matrix c c ℂ)
    have hWmem : ∀ t, Wmat t ∈ Matrix.unitaryGroup (c × c) ℂ := fun t => by
      rw [Matrix.mem_unitaryGroup_iff]
      change (expI B t ⊗ₖ (1 : Matrix c c ℂ)) * (expI B t ⊗ₖ (1 : Matrix c c ℂ))ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one]
      have hVt : expI B t * (expI B t)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp (expI_mem_unitary hB t)
      rw [hVt, Matrix.one_kronecker_one]
    let Wfun : ℝ → Matrix.unitaryGroup (c × c) ℂ := fun t => ⟨Wmat t, hWmem t⟩
    let Rfun : ℝ → Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ :=
      fun t => ICO.MHSymmetric.occupationRotation (Wfun t) k
    have hW0 : Wmat 0 = 1 := by
      dsimp only [Wmat]
      rw [expI_zero, Matrix.one_kronecker_one]
    have hWderiv : ∀ x y : c × c,
        HasDerivAt (fun t => Wmat t x y) (((Complex.I • B) ⊗ₖ (1 : Matrix c c ℂ)) x y) 0 :=
      fun ⟨i1, i2⟩ ⟨j1, j2⟩ => (hasDerivAt_expI B i1 j1).mul_const ((1 : Matrix c c ℂ) i2 j2)
    have hTderiv : ∀ w w' : QIT.TensorPower (c × c) k,
        HasDerivAt (fun t =>
          (unitaryTensorPowerMatrix (Wfun t) k :
            Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) w w')
          (tpOneBody k ((Complex.I • B) ⊗ₖ (1 : Matrix c c ℂ)) w w') 0 := by
      intro w w'
      have heq : (fun t =>
          (unitaryTensorPowerMatrix (Wfun t) k :
            Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) w w') =
          fun t => ∏ s : Fin k, Wmat t (tensorPowerEquiv k w s) (tensorPowerEquiv k w' s) :=
        funext fun t => unitaryTensorPowerMatrix_apply_eq_fin_prod (Wfun t) k w w'
      rw [heq]
      exact hasDerivAt_tp_entry k Wmat _ hW0 hWderiv w w'
    have hRderiv : ∀ p q : TensorPowerProfile (c × c) k,
        HasDerivAt (fun t => Rfun t p q)
          ((Complex.I • symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ))) p q) 0 := by
      intro p q
      let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) k
      have heq : (fun t => Rfun t p q) = fun t =>
          ∑ w, ∑ w', Eᴴ p w * E w' q *
            (unitaryTensorPowerMatrix (Wfun t) k :
              Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) w w' := by
        funext t
        dsimp only [Rfun, ICO.MHSymmetric.occupationRotation]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        ring
      rw [heq]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun w _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun w' _ =>
          (hTderiv w w').const_mul (Eᴴ p w * E w' q)
      refine hd.congr_deriv ?_
      have hsym : symOneBody k ((Complex.I • B) ⊗ₖ (1 : Matrix c c ℂ)) =
          Complex.I • symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ)) := by
        rw [Matrix.smul_kronecker, symOneBody_smul]
      rw [← hsym, symOneBody]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      ring
    change M * symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ)) =
      symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ)) * M
    ext p q
    have hL : HasDerivAt (fun t => (Rfun t * M) p q)
        (((Complex.I • symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ))) * M) p q) 0 := by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (hRderiv p r).mul_const (M r q)
      exact hd
    have hR : HasDerivAt (fun t => (M * Rfun t) p q)
        ((M * (Complex.I • symOneBody k (B ⊗ₖ (1 : Matrix c c ℂ)))) p q) 0 := by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (hRderiv r q).const_mul (M p r)
      exact hd
    have hfun : (fun t => (Rfun t * M) p q) = fun t => (M * Rfun t) p q :=
      funext fun t => congrFun (congrFun (hcomm (Vfun t) (Wfun t) rfl) p) q
    rw [hfun] at hL
    have heq := hL.unique hR
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul] at heq
    exact (mul_left_cancel₀ Complex.I_ne_zero heq).symm
  let B₁ : Matrix c c ℂ := (2 : ℂ)⁻¹ • (A + Aᴴ)
  let B₂ : Matrix c c ℂ := (-(Complex.I / 2)) • (A - Aᴴ)
  have hB₁ : B₁.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [B₁]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  have hB₂ : B₂.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [B₂]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
      Complex.star_def, Complex.conj_I, map_ofNat]
    ring
  have hAeq : A = B₁ + Complex.I • B₂ := by
    dsimp only [B₁, B₂]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    calc A i j = (2 : ℂ)⁻¹ * (A i j + Aᴴ i j) +
            (-Complex.I ^ 2) * ((2 : ℂ)⁻¹ * (A i j - Aᴴ i j)) := by
          rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hsym_eq : symOneBody k (A ⊗ₖ (1 : Matrix c c ℂ)) =
      symOneBody k (B₁ ⊗ₖ (1 : Matrix c c ℂ)) +
        Complex.I • symOneBody k (B₂ ⊗ₖ (1 : Matrix c c ℂ)) := by
    conv_lhs => rw [hAeq]
    rw [Matrix.add_kronecker, symOneBody_add]
    congr 1
    rw [Matrix.smul_kronecker, symOneBody_smul]
  rw [hsym_eq]
  exact (hherm B₁ hB₁).add_right ((hherm B₂ hB₂).smul_right Complex.I)

private theorem retainedCount_eq_word_card {k : ℕ} (p : TensorPowerProfile (c × c) k)
    (w : QIT.TensorPower (c × c) k) (hw : w ∈ tensorPowerProfileClass p) :
    retainedCount p = fun j => (Finset.univ.filter fun t => (tensorPowerEquiv k w t).1 = j).card := by
  have hp : p.1 = tensorPowerTypeProfile k w := ((mem_tensorPowerProfileClass p w).mp hw).symm
  funext j
  rw [retainedCount, hp]
  have hcard : ∀ α : c, tensorPowerTypeProfile k w (j, α) =
      (Finset.univ.filter fun t => tensorPowerEquiv k w t = (j, α)).card := fun α => by
    rw [tensorPowerTypeProfile_apply, Fintype.card_subtype]
  simp_rw [hcard]
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ.filter fun t : Fin k => (tensorPowerEquiv k w t).1 = j)
    (t := (Finset.univ : Finset c))
    (g := fun t => (tensorPowerEquiv k w t).2)
  simp only [Finset.mem_univ, Finset.filter_true] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]

private theorem integral_nonneg_complex' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℂ} (hh : ∀ x, 0 ≤ h x) : 0 ≤ ∫ x, h x ∂μ := by
  have hre : ∀ x, h x = ((h x).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp (hh x)).2.symm])
  rw [integral_congr_ae (ae_of_all _ hre),
    show (∫ x, ((h x).re : ℂ) ∂μ) = ((∫ x, (h x).re ∂μ : ℝ) : ℂ) from integral_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.nonneg_iff.mp (hh x)).1)

omit [Nonempty c] in
private theorem gaussAmp_eq_sum' (k : ℕ) (ψ : TensorPowerProfile (c × c) k → ℂ)
    (g : c × c → ℂ) :
    gaussAmp k ψ g = ∑ p, conj (gaussQ k g p) * ψ p := rfl

omit [Nonempty c] in
private theorem integral_mulVec_gaussQ' {κ κ' : Type*} {k : ℕ} {F : (c × c → ℂ) → ℂ}
    (hF : GaussTsIntegrable k F) (A : Matrix κ (TensorPowerProfile (c × c) k) ℂ)
    (B : Matrix κ' (TensorPowerProfile (c × c) k) ℂ) (i : κ) (j : κ') :
    ∫ g, F g * ((A *ᵥ gaussQ k g) i * conj ((B *ᵥ gaussQ k g) j)) ∂cgaussPi (c × c) =
      (A * gaussTs k F * Bᴴ) i j := by
  have hpt : ∀ g, F g * ((A *ᵥ gaussQ k g) i * conj ((B *ᵥ gaussQ k g) j)) =
      ∑ p, ∑ p', A i p * conj (B j p') * (F g * (gaussQ k g p * conj (gaussQ k g p'))) := by
    intro g
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => by ring
  have hint : ∀ p p' : TensorPowerProfile (c × c) k, Integrable (fun g =>
      A i p * conj (B j p') * (F g * (gaussQ k g p * conj (gaussQ k g p'))))
      (cgaussPi (c × c)) :=
    fun p p' => (hF p p').const_mul (A i p * conj (B j p'))
  simp only [hpt]
  rw [integral_finsetSum Finset.univ fun p _ =>
    integrable_finsetSum Finset.univ fun p' _ => hint p p']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum Finset.univ fun p' _ => hint p p']
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [integral_const_mul, gaussTs_apply]
  change _ = A i p * (∫ g, F g * (gaussQ k g p * conj (gaussQ k g p')) ∂cgaussPi (c × c)) *
    conj (B j p')
  ring

end LAppSupplyAux

theorem supplyState_posSemidef (k : ℕ) : (supplyState (c := c) k).PosSemidef := by
  have hH : (supplyState (c := c) k).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p p'
    rw [Matrix.conjTranspose_apply, supplyState_apply, supplyState_apply]
    change conj (∫ U, supplyVec k (U : Matrix c c ℂ) p' * conj (supplyVec k (U : Matrix c c ℂ) p)
      ∂QIT.unitaryHaarMeasure (a := c)) = _
    rw [← integral_conj]
    congr 1
    funext U
    simp only [map_mul, Complex.conj_conj, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have hint := fun p p' => LAppSupplyAux.integrable_supplyVec_mul_conj (c := c) k p p'
  have hinner : star v ⬝ᵥ (supplyState k *ᵥ v) =
      ∫ U, ((‖∑ p, v p * conj (supplyVec k (U : Matrix c c ℂ) p)‖ ^ 2 : ℝ) : ℂ)
        ∂QIT.unitaryHaarMeasure (a := c) := by
    have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
        ((‖∑ p, v p * conj (supplyVec k (U : Matrix c c ℂ) p)‖ ^ 2 : ℝ) : ℂ) =
          ∑ p, ∑ p', conj (v p) * v p' *
            (supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p')) := by
      intro U
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      simp only [map_mul, Complex.conj_conj]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun p' _ => (hint p p').const_mul _]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun p' _ => (hint p p').const_mul _]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [integral_const_mul, supplyState_apply]
    change conj (v p) * (_ * v p') = _
    ring
  rw [hinner]
  exact LAppSupplyAux.integral_nonneg_complex' fun U =>
    Complex.zero_le_real.mpr (sq_nonneg _)

/-- `ρ` is a state: `Tr ρ = E_U ‖p(U)‖^{2k} = 1`. -/
theorem trace_supplyState (k : ℕ) : (supplyState (c := c) k).trace = 1 := by
  have hint := fun p => LAppSupplyAux.integrable_supplyVec_mul_conj (c := c) k p p
  rw [Matrix.trace]
  simp only [Matrix.diag, supplyState_apply]
  rw [← integral_finsetSum _ fun p _ => hint p]
  have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
      ∑ p, supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p) = 1 := by
    intro U
    let ψ := supplyVec k (U : Matrix c c ℂ)
    let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) k
    have h1 : ∑ p, ψ p * conj (ψ p) = star ψ ⬝ᵥ ψ := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = conj (ψ p) * ψ p
      ring
    have h2 : star ψ ⬝ᵥ ψ = star (E *ᵥ ψ) ⬝ᵥ (E *ᵥ ψ) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec]
    rw [h1, h2, occupationEmbedding_mulVec_supplyVec]
    have h3 : star (tpVec (supplyPair (U : Matrix c c ℂ)) k) ⬝ᵥ
          tpVec (supplyPair (U : Matrix c c ℂ)) k =
        ((∑ w, ‖tpVec (supplyPair (U : Matrix c c ℂ)) k w‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun w _ => ?_
      change conj _ * _ = _
      rw [Complex.conj_mul']
    rw [h3, LAppSupplyAux.sum_normSq_tpVec, sum_normSq_supplyPair U.2, one_pow, Complex.ofReal_one]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-- Expectations in the supply state: `Tr(X ρ) = E_U ⟨ψ_U, X ψ_U⟩` with `ψ_U = supplyVec k U`. -/
theorem trace_mul_supplyState (k : ℕ)
    (X : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ) :
    (X * supplyState k).trace =
      ∫ U, star (supplyVec k (U : Matrix c c ℂ)) ⬝ᵥ (X *ᵥ supplyVec k (U : Matrix c c ℂ))
        ∂QIT.unitaryHaarMeasure (a := c) := by
  have hint := fun p p' => LAppSupplyAux.integrable_supplyVec_mul_conj (c := c) k p' p
  have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
      star (supplyVec k (U : Matrix c c ℂ)) ⬝ᵥ (X *ᵥ supplyVec k (U : Matrix c c ℂ)) =
        ∑ p, ∑ p', X p p' *
          (supplyVec k (U : Matrix c c ℂ) p' * conj (supplyVec k (U : Matrix c c ℂ) p)) := by
    intro U
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    change conj _ * _ = _
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun p' _ => (hint p p').const_mul (X p p')]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, supplyState_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun p' _ => (hint p p').const_mul (X p p')]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [integral_const_mul]

/-- Rotations of the retained legs leave `ρ` invariant: for a unitary `V` on `ℂ^c` and
`W = V ⊗ 1` (for instance `W = legUnitary V` of `LAppGaussMGF`), `W_sym† ρ W_sym = ρ`, where
`W_sym = occupationRotation W k`. Proof idea: right invariance of the Haar measure. -/
theorem supplyState_conj_retained (k : ℕ) (V : Matrix.unitaryGroup c ℂ)
    (W : Matrix.unitaryGroup (c × c) ℂ)
    (hW : (W : Matrix (c × c) (c × c) ℂ) = (V : Matrix c c ℂ) ⊗ₖ (1 : Matrix c c ℂ)) :
    (ICO.MHSymmetric.occupationRotation W k)ᴴ * supplyState k *
        ICO.MHSymmetric.occupationRotation W k = supplyState k := by
  let Vbar : Matrix.unitaryGroup c ℂ :=
    ⟨LAppSupplyAux.conjMatrix (V : Matrix c c ℂ), LAppSupplyAux.conjMatrix_mem_unitaryGroup V.2⟩
  let R : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ :=
    ICO.MHSymmetric.occupationRotation W k
  have hmulVec : ∀ U : Matrix c c ℂ, Rᴴ *ᵥ supplyVec k U = supplyVec k (U * (Vbar : Matrix c c ℂ)) := by
    intro U
    have hWinv : ((W⁻¹ : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) =
        (Vbar : Matrix c c ℂ)ᵀ ⊗ₖ (1 : Matrix c c ℂ) := by
      have h1 : ((W⁻¹ : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) =
          (W : Matrix (c × c) (c × c) ℂ)ᴴ := rfl
      rw [h1, hW, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      change _ = (LAppSupplyAux.conjMatrix (V : Matrix c c ℂ))ᵀ ⊗ₖ (1 : Matrix c c ℂ)
      rw [LAppSupplyAux.conjMatrix_transpose]
    have hRinv : Rᴴ = ICO.MHSymmetric.occupationRotation W⁻¹ k :=
      (LAppSupplyAux.occupationRotation_inv W k).symm
    rw [hRinv, supplyVec, supplyVec, Matrix.mulVec_smul, ← gaussQ_mulVec_unitary, hWinv,
      ← supplyPair_mul]
  ext p p'
  have hint := fun q q' => LAppSupplyAux.integrable_supplyVec_mul_conj (c := c) k q q'
  have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
      (Rᴴ *ᵥ supplyVec k (U : Matrix c c ℂ)) p *
          conj ((Rᴴ *ᵥ supplyVec k (U : Matrix c c ℂ)) p') =
        ∑ q, ∑ q', Rᴴ p q * R q' p' *
          (supplyVec k (U : Matrix c c ℂ) q * conj (supplyVec k (U : Matrix c c ℂ) q')) := by
    intro U
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    have hconj : conj (Rᴴ p' q') = R q' p' := by
      rw [Matrix.conjTranspose_apply]
      change conj (conj (R q' p')) = R q' p'
      exact Complex.conj_conj _
    rw [hconj]
    ring
  calc (Rᴴ * supplyState (c := c) k * R) p p'
      = ∑ q, ∑ q', Rᴴ p q * R q' p' * supplyState (c := c) k q q' := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
        ring
    _ = ∫ U, ∑ q, ∑ q', Rᴴ p q * R q' p' *
          (supplyVec k (U : Matrix c c ℂ) q * conj (supplyVec k (U : Matrix c c ℂ) q'))
          ∂QIT.unitaryHaarMeasure (a := c) := by
        rw [integral_finsetSum _ fun q _ =>
          integrable_finsetSum _ fun q' _ => (hint q q').const_mul _]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_finsetSum _ fun q' _ => (hint q q').const_mul _]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [integral_const_mul, supplyState_apply]
    _ = ∫ U, (Rᴴ *ᵥ supplyVec k (U : Matrix c c ℂ)) p *
          conj ((Rᴴ *ᵥ supplyVec k (U : Matrix c c ℂ)) p')
          ∂QIT.unitaryHaarMeasure (a := c) := by
        simp_rw [← hpt]
    _ = ∫ U, supplyVec k ((U * Vbar : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) p *
          conj (supplyVec k ((U * Vbar : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) p')
          ∂QIT.unitaryHaarMeasure (a := c) := by
        congr 1
        funext U
        rw [hmulVec]
        rfl
    _ = supplyState k p p' := by
        exact integral_mul_right_eq_self
          (fun U : Matrix.unitaryGroup c ℂ =>
            supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p'))
          Vbar

/-- **`[ρ, Q_H] = 0`** (`[H24](3)`, "right invariance gives `[ρ,Q_H]=0`"). `ρ` commutes with the
one-body operator `∑ₜ (A ⊗ 1)ₜ` on the retained legs for every `A`, in particular with
`Q_H = symOneBody k (Hᵀ ⊗ₖ 1)`. -/
theorem supplyState_commute (k : ℕ) (A : Matrix c c ℂ) :
    Commute (supplyState (c := c) k) (symOneBody k (A ⊗ₖ (1 : Matrix c c ℂ))) :=
  LAppSupplyAux.commute_symOneBody_of_commute_rotation
    (fun V W hW => LAppSupplyAux.occupationRotation_mul_eq_mul_of_conj
      (ICO.MHSymmetric.occupationRotation_gram W k) (supplyState_conj_retained k V W hW)) A

/-- **The retained halves are maximally mixed** (`[H25](1)`). In the supply state, measuring the
retained legs of the `k` pairs in the computational basis gives independent uniform outcomes: the
law of the retained-row occupation `retainedCount` under the diagonal of `ρ` is the law of the
letter counts of a uniform word `w : Fin k → c`. With `supplyState_conj_retained` this gives the
law `Bin(k, 1/n)` of the count in any unit direction. -/
theorem sum_retainedCount_supplyState (k : ℕ) (F : (c → ℕ) → ℂ) :
    ∑ p : TensorPowerProfile (c × c) k, F (retainedCount p) * supplyState k p p =
      (∑ w : Fin k → c, F fun j => (Finset.univ.filter fun t => w t = j).card) /
        (Fintype.card c : ℂ) ^ k := by
  have hint := fun p => LAppSupplyAux.integrable_supplyVec_mul_conj (c := c) k p p
  simp_rw [supplyState_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ => (hint p).const_mul (F (retainedCount p))]
  have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
      ∑ p : TensorPowerProfile (c × c) k,
        F (retainedCount p) *
          (supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p)) =
      (∑ w : Fin k → c, F fun j => (Finset.univ.filter fun t => w t = j).card) /
        (Fintype.card c : ℂ) ^ k := by
    intro U
    let v := supplyPair (U : Matrix c c ℂ)
    let ψ := supplyVec k (U : Matrix c c ℂ)
    let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) k
    have hEψ : ∀ w : QIT.TensorPower (c × c) k, ∀ p : TensorPowerProfile (c × c) k,
        w ∈ tensorPowerProfileClass p →
        tpVec v k w = (Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹ * ψ p := by
      intro w p hw
      have h1 := congrFun (occupationEmbedding_mulVec_supplyVec k (U : Matrix c c ℂ)) w
      rw [← h1, Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
      · simp only [ICO.MHSymmetric.occupationEmbedding, tensorPowerProfileUnitVector_apply,
          if_pos hw]
        rfl
      · intro p' _ hp'
        have hnot : w ∉ tensorPowerProfileClass p' := by
          intro h'
          exact hp' (Subtype.ext (((mem_tensorPowerProfileClass p' w).mp h').symm.trans
            ((mem_tensorPowerProfileClass p w).mp hw)))
        simp only [ICO.MHSymmetric.occupationEmbedding, tensorPowerProfileUnitVector_apply,
          if_neg hnot, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ p) h
    have hclass : ∀ p : TensorPowerProfile (c × c) k,
        F (retainedCount p) * (ψ p * conj (ψ p)) =
          ∑ w ∈ tensorPowerProfileClass p,
            F (fun j => (Finset.univ.filter fun t => (tensorPowerEquiv k w t).1 = j).card) *
              (tpVec v k w * conj (tpVec v k w)) := by
      intro p
      have hne : (tensorPowerProfileClass p).Nonempty := p.class_nonempty
      have hpos : (0 : ℝ) < ((tensorPowerProfileClass p).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hsq : (Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹ *
          conj (Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹ =
          ((tensorPowerProfileClass p).card : ℂ)⁻¹ := by
        rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
      have hsum : ∑ w ∈ tensorPowerProfileClass p,
            F (fun j => (Finset.univ.filter fun t => (tensorPowerEquiv k w t).1 = j).card) *
              (tpVec v k w * conj (tpVec v k w)) =
          ∑ _w ∈ tensorPowerProfileClass p,
            ((tensorPowerProfileClass p).card : ℂ)⁻¹ * (F (retainedCount p) * (ψ p * conj (ψ p))) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [← LAppSupplyAux.retainedCount_eq_word_card p w hw, hEψ w p hw, map_mul]
        calc F (retainedCount p) *
              ((Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹ * ψ p *
                (conj (Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹ * conj (ψ p)))
            = ((Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹ *
                conj (Real.sqrt (tensorPowerProfileClass p).card : ℂ)⁻¹) *
                (F (retainedCount p) * (ψ p * conj (ψ p))) := by ring
          _ = _ := by rw [hsq]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hcne : ((tensorPowerProfileClass p).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      calc F (retainedCount p) * (ψ p * conj (ψ p))
          = 1 * (F (retainedCount p) * (ψ p * conj (ψ p))) := (one_mul _).symm
        _ = (((tensorPowerProfileClass p).card : ℂ) * ((tensorPowerProfileClass p).card : ℂ)⁻¹) *
              (F (retainedCount p) * (ψ p * conj (ψ p))) := by rw [mul_inv_cancel₀ hcne]
        _ = _ := by ring
    rw [show (∑ p : TensorPowerProfile (c × c) k,
        F (retainedCount p) *
          (supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p))) =
        ∑ p : TensorPowerProfile (c × c) k, F (retainedCount p) * (ψ p * conj (ψ p)) from rfl]
    simp_rw [hclass]
    let prof : QIT.TensorPower (c × c) k → TensorPowerProfile (c × c) k :=
      fun w => ⟨tensorPowerTypeProfile k w, tensorPowerTypeProfile_mem_profiles k w⟩
    have hfib : ∑ p : TensorPowerProfile (c × c) k,
          ∑ w ∈ tensorPowerProfileClass p,
            F (fun j => (Finset.univ.filter fun t => (tensorPowerEquiv k w t).1 = j).card) *
              (tpVec v k w * conj (tpVec v k w)) =
        ∑ w : QIT.TensorPower (c × c) k,
          F (fun j => (Finset.univ.filter fun t => (tensorPowerEquiv k w t).1 = j).card) *
            (tpVec v k w * conj (tpVec v k w)) := by
      have hset : ∀ p : TensorPowerProfile (c × c) k,
          tensorPowerProfileClass p = Finset.univ.filter fun w => prof w = p := by
        intro p
        ext w
        simp only [mem_tensorPowerProfileClass, Finset.mem_filter, Finset.mem_univ, true_and, prof]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp_rw [hset]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib, ← Equiv.sum_comp (tensorPowerEquiv (a := c × c) k).symm]
    simp only [tpVec_apply, Equiv.apply_symm_apply, map_prod]
    let pairEquiv : (Fin k → c) × (Fin k → c) ≃ (Fin k → c × c) :=
      { toFun := fun q t => (q.1 t, q.2 t)
        invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
    change ∑ w₁ : Fin k → c, ∑ w₂ : Fin k → c,
        (F fun j => (Finset.univ.filter fun t => w₁ t = j).card) *
          ((∏ t, v (w₁ t, w₂ t)) * (∏ t, conj (v (w₁ t, w₂ t)))) = _
    have hprod_sum : ∀ w₁ : Fin k → c,
        ∑ w₂ : Fin k → c, (∏ t, v (w₁ t, w₂ t)) * (∏ t, conj (v (w₁ t, w₂ t))) =
          ((Fintype.card c : ℂ) ^ k)⁻¹ := by
      intro w₁
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun (t : Fin k) (i : c) => v (w₁ t, i) * conj (v (w₁ t, i))]
      have hterm : ∀ t : Fin k, ∑ i : c, v (w₁ t, i) * conj (v (w₁ t, i)) =
          (Fintype.card c : ℂ)⁻¹ := fun t => by
        have h := sum_supplyPair_mul_conj U.2 (w₁ t) (w₁ t)
        simpa only [if_true] using h
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_fin, inv_pow]
    simp_rw [← Finset.mul_sum, hprod_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-! ### The square root `ρ^{1/2}` and the purification -/

/-- `ρ^{1/2}`, the positive semidefinite square root of the supply state (QIT `psdSqrt`). -/
def supplySqrt (k : ℕ) :
    Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ :=
  QIT.psdSqrt (supplyState k)

theorem supplySqrt_isHermitian (k : ℕ) : (supplySqrt (c := c) k).IsHermitian :=
  QIT.psdSqrt_isHermitian _

theorem supplySqrt_mul_self (k : ℕ) :
    supplySqrt (c := c) k * supplySqrt k = supplyState k :=
  QIT.psdSqrt_mul_self_of_posSemidef (supplyState_posSemidef k)

/-- `[ρ^{1/2}, Q_H] = 0`: the square root commutes with everything that commutes with `ρ`. -/
theorem supplySqrt_commute (k : ℕ) (A : Matrix c c ℂ) :
    Commute (supplySqrt (c := c) k) (symOneBody k (A ⊗ₖ (1 : Matrix c c ℂ))) := by
  refine LAppSupplyAux.commute_symOneBody_of_commute_rotation (fun V W hW => ?_) A
  let R := ICO.MHSymmetric.occupationRotation W k
  have hR1 : Rᴴ * R = 1 := ICO.MHSymmetric.occupationRotation_gram W k
  have hR2 : R * Rᴴ = 1 := mul_eq_one_comm.mp hR1
  have hconjρ : Rᴴ * supplyState k * R = supplyState k := supplyState_conj_retained k V W hW
  let S' := Rᴴ * supplySqrt k * R
  have hsq : S' * S' = supplyState k := by
    calc (Rᴴ * supplySqrt k * R) * (Rᴴ * supplySqrt k * R)
        = Rᴴ * supplySqrt k * (R * Rᴴ) * supplySqrt k * R := by simp only [Matrix.mul_assoc]
      _ = Rᴴ * (supplySqrt k * supplySqrt k) * R := by
          rw [hR2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Rᴴ * supplyState k * R := by rw [supplySqrt_mul_self]
      _ = supplyState k := hconjρ
  have hpos : S'.PosSemidef :=
    (QIT.psdSqrt_pos (supplyState k)).conjTranspose_mul_mul_same R
  have hS' : S' = supplySqrt k :=
    (CFC.sqrt_unique (a := supplyState k) (b := S') hsq hpos.nonneg).symm
  exact LAppSupplyAux.occupationRotation_mul_eq_mul_of_conj hR1 hS'

/-- The purification `ξ = vec(ρ^{1/2})` of `ρ`, with the center first (the shape of the inputs of
`gaussBra` and `gaussNu`): `ξ (z, p) = (ρ^{1/2})_{p z}`. Then `gaussNu k (supplyPurif k)` is the
supply measure with density `‖ρ^{1/2} q(g)‖²` (`sum_normSq_gaussBra_supplyPurif`). -/
def supplyPurif (k : ℕ) : TensorPowerProfile (c × c) k × TensorPowerProfile (c × c) k → ℂ :=
  fun z => supplySqrt k z.2 z.1

theorem supplyPurif_apply (k : ℕ)
    (z : TensorPowerProfile (c × c) k × TensorPowerProfile (c × c) k) :
    supplyPurif k z = supplySqrt k z.2 z.1 :=
  rfl

theorem inner_kronecker_supplyPurif (k : ℕ)
    (X : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ) :
    star (supplyPurif k) ⬝ᵥ
        (((1 : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ) ⊗ₖ X) *ᵥ
          supplyPurif k) =
      (X * supplyState k).trace := by
  rw [← supplySqrt_mul_self]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, supplyPurif_apply]
  have hinner : ∀ z p : TensorPowerProfile (c × c) k,
      ∑ z', ∑ p', (if z = z' then (1 : ℂ) else 0) * X p p' * supplySqrt k p' z' =
        ∑ p', X p p' * supplySqrt k p' z := by
    intro z p
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hz'
      simp [Ne.symm hz']
    · intro h
      exact absurd (Finset.mem_univ z) h
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hH : star (supplySqrt (c := c) k p z) = supplySqrt (c := c) k z p :=
    congrFun (congrFun (supplySqrt_isHermitian (c := c) k).eq z) p
  rw [hH]
  ring

/-- The purification is a unit vector: `‖ξ‖² = Tr ρ = 1`. -/
theorem sum_normSq_supplyPurif (k : ℕ) : ∑ z, ‖supplyPurif (c := c) k z‖ ^ 2 = 1 := by
  have h := inner_kronecker_supplyPurif (c := c) k 1
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec, Matrix.one_mul, trace_supplyState] at h
  have hL : star (supplyPurif (c := c) k) ⬝ᵥ supplyPurif (c := c) k =
      ((∑ z, ‖supplyPurif (c := c) k z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun z _ => ?_
    change conj _ * _ = _
    rw [Complex.conj_mul']
  rw [hL] at h
  exact_mod_cast h

/-- The density of the supply measure: `‖(1 ⊗ ⟨q(g)|) ξ‖² = ‖ρ^{1/2} q(g)‖²`. -/
theorem sum_normSq_gaussBra_supplyPurif (k : ℕ) (g : c × c → ℂ) :
    ∑ z, ‖(gaussBra k g *ᵥ supplyPurif k) z‖ ^ 2 =
      ∑ p, ‖(supplySqrt k *ᵥ gaussQ k g) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : (gaussBra k g *ᵥ supplyPurif k) z = conj ((supplySqrt k *ᵥ gaussQ k g) z) := by
    rw [gaussBra_mulVec_apply, LAppSupplyAux.gaussAmp_eq_sum']
    simp only [supplyPurif_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hH : supplySqrt (c := c) k p z = conj (supplySqrt (c := c) k z p) :=
      (congrFun (congrFun (supplySqrt_isHermitian (c := c) k).eq p) z).symm
    rw [hH]
    ring
  rw [h, Complex.norm_conj]

/-- "The resulting supply states average to `ρ`":
`∫ (ρ^{1/2} q(g)) (ρ^{1/2} q(g))† dμ(g) = ρ`, entrywise. -/
theorem integral_supplySqrt_gaussQ (k : ℕ) (p p' : TensorPowerProfile (c × c) k) :
    ∫ g, (supplySqrt k *ᵥ gaussQ k g) p * conj ((supplySqrt k *ᵥ gaussQ k g) p')
        ∂cgaussPi (c × c) =
      supplyState k p p' := by
  have h := LAppSupplyAux.integral_mulVec_gaussQ' (gaussTsIntegrable_const (ι := c × c) k 1)
    (supplySqrt (c := c) k) (supplySqrt (c := c) k) p p'
  simp only [one_mul, gaussTs_one, Matrix.mul_one] at h
  rw [h, (supplySqrt_isHermitian (c := c) k).eq, supplySqrt_mul_self]

end State

/-! ### The random matrix `M(g)` -/

/-- `M(g) = (D - av(D) I)/n` with `D = gg†` (`gaussD`) and `av(D) = Tr(D)/n` (`app:supply`, after
`eq:deriv`). It is the image of `∑_{H ≠ I} Tr(Hᵀ D) Hᵀ / N` under Pauli completeness
(`pauli_completeness` in `LAppSupply`). -/
def supplyM (g : c × c → ℂ) : Matrix c c ℂ :=
  (Fintype.card c : ℂ)⁻¹ • (gaussD g - ((Fintype.card c : ℂ)⁻¹ * (gaussD g).trace) • 1)

/-! ### The second inequality of `eq:deriv` -/

/-- **The second inequality of `eq:deriv`** (`[H24](4)–(5)`, flag FL10). For traceless `H a` and
arbitrary coefficients `B a` on `Sym^k`,
`‖∑ₐ B_a Q_{H_a}‖²_HS ≤ ∫ ‖∑ₐ Tr(H_aᵀ D) B_a q(g)‖² dμ(g)`.
Proof idea: `Q_H = 𝒯(Tr(Hᵀ D))` (`gaussTs_trace_pauli`) turns the left side into the HS norm of
`∫ a(g) ⊗ conj q(g) dμ`, and the pointwise-integral lemma `norm_integral_tensor_conj_le` bounds it.
Norms are written as sums of squared entries. -/
theorem hs_le_integral_gauss {Y κ : Type*} [Fintype Y] [Fintype κ] (k : ℕ)
    (B : κ → Matrix Y (TensorPowerProfile (c × c) k) ℂ) (H : κ → Matrix c c ℂ)
    (hH : ∀ a, (H a).trace = 0) :
    ∑ y, ∑ p, ‖(∑ a, B a * symOneBody k ((H a)ᵀ ⊗ₖ (1 : Matrix c c ℂ))) y p‖ ^ 2 ≤
      ∫ g, ∑ y, ‖(∑ a, ((H a)ᵀ * gaussD g).trace • (B a *ᵥ gaussQ k g)) y‖ ^ 2
        ∂cgaussPi (c × c) := by
  let F : κ → (c × c → ℂ) → ℂ := fun a g => ((H a)ᵀ * gaussD g).trace
  let avec : (c × c → ℂ) → Y → ℂ := fun g y => (∑ a, F a g • (B a *ᵥ gaussQ k g)) y
  have hFint : ∀ a, GaussTsIntegrable k (F a) := fun a => by
    have heq : F a = gaussQuad ((H a)ᵀ ⊗ₖ (1 : Matrix c c ℂ)) :=
      funext fun g => trace_mul_gaussD (H a) g
    rw [heq]
    exact gaussTsIntegrable_gaussQuad k _
  have hFcont : ∀ a, Continuous (F a) := fun a => by
    have heq : F a = fun g => ∑ i, ∑ j, ((H a)ᵀ i j) * ∑ α, g (j, α) * conj (g (i, α)) :=
      funext fun g => by
        dsimp only [F]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gaussD_apply, Finset.mul_sum]
    rw [heq]
    fun_prop
  have hQcont : ∀ y, Continuous (fun g => avec g y) := fun y => by
    dsimp only [avec]
    have heq : (fun g => (∑ a, F a g • (B a *ᵥ gaussQ k g)) y) =
        fun g => ∑ a, F a g * ∑ p, B a y p * gaussQ k g p := funext fun g => by
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    refine continuous_finsetSum _ fun a _ => (hFcont a).mul ?_
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_gaussQ k p)
  have hterm : ∀ (a : κ) (y : Y) (p : TensorPowerProfile (c × c) k),
      Integrable (fun g => F a g * ((B a *ᵥ gaussQ k g) y * conj (gaussQ k g p)))
        (cgaussPi (c × c)) := by
    intro a y p
    have hpt : (fun g => F a g * ((B a *ᵥ gaussQ k g) y * conj (gaussQ k g p))) =
        fun g => ∑ r, B a y r * (F a g * (gaussQ k g r * conj (gaussQ k g p))) := funext fun g => by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpt]
    exact integrable_finsetSum _ fun r _ => (hFint a r p).const_mul _
  have hcoeff : ∀ (y : Y) (p : TensorPowerProfile (c × c) k),
      (∑ a, B a * symOneBody k ((H a)ᵀ ⊗ₖ (1 : Matrix c c ℂ))) y p =
        ∫ g, avec g y * conj (gaussQ k g p) ∂cgaussPi (c × c) := by
    intro y p
    have hpt : (fun g => avec g y * conj (gaussQ k g p)) =
        fun g => ∑ a, F a g * ((B a *ᵥ gaussQ k g) y * conj (gaussQ k g p)) := funext fun g => by
      dsimp only [avec]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hpt, integral_finsetSum _ fun a _ => hterm a y p, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← gaussTs_trace_pauli k (hH a)]
    have h := LAppSupplyAux.integral_mulVec_gaussQ' (hFint a) (B a) 1 y p
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at h
    exact h.symm
  have hint_avec : Integrable (fun g => ∑ y, ‖avec g y‖ ^ 2) (cgaussPi (c × c)) := by
    let Cterm : κ → ℝ := fun a => 2 * (∑ i, ∑ j, ‖(H a)ᵀ i j‖) * (∑ y, ∑ p, ‖B a y p‖)
    let C : ℝ := (Fintype.card Y : ℝ) * (∑ a, Cterm a) ^ 2
    refine integrable_cgaussPi_of_norm_le_poly (C := C) (m := 2 * (k + 1))
      (continuous_finsetSum _ fun y _ => (hQcont y).norm.pow 2).aestronglyMeasurable fun g => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => sq_nonneg _)]
    have h1pos : 0 ≤ 1 + ∑ x, ‖g x‖ ^ 2 :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hDle : ∀ j i : c, ‖gaussD g j i‖ ≤ 2 * (1 + ∑ x, ‖g x‖ ^ 2) := by
      intro j i
      rw [gaussD_apply]
      calc ‖∑ α, g (j, α) * conj (g (i, α))‖
          ≤ ∑ α, ‖g (j, α)‖ * ‖g (i, α)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
            rw [norm_mul, Complex.norm_conj]
        _ ≤ ∑ α, (‖g (j, α)‖ ^ 2 + ‖g (i, α)‖ ^ 2) :=
            Finset.sum_le_sum fun α _ => by nlinarith [sq_nonneg (‖g (j, α)‖ - ‖g (i, α)‖)]
        _ = (∑ α, ‖g (j, α)‖ ^ 2) + ∑ α, ‖g (i, α)‖ ^ 2 := Finset.sum_add_distrib
        _ ≤ (∑ x, ‖g x‖ ^ 2) + ∑ x, ‖g x‖ ^ 2 := by
            have hj : ∑ α, ‖g (j, α)‖ ^ 2 ≤ ∑ x, ‖g x‖ ^ 2 := by
              rw [Fintype.sum_prod_type]
              exact Finset.single_le_sum (f := fun r => ∑ α, ‖g (r, α)‖ ^ 2)
                (fun r _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ j)
            have hi : ∑ α, ‖g (i, α)‖ ^ 2 ≤ ∑ x, ‖g x‖ ^ 2 := by
              rw [Fintype.sum_prod_type]
              exact Finset.single_le_sum (f := fun r => ∑ α, ‖g (r, α)‖ ^ 2)
                (fun r _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ i)
            linarith
        _ ≤ 2 * (1 + ∑ x, ‖g x‖ ^ 2) := by linarith
    have hFle : ∀ a : κ, ‖F a g‖ ≤ 2 * (∑ i, ∑ j, ‖(H a)ᵀ i j‖) * (1 + ∑ x, ‖g x‖ ^ 2) := by
      intro a
      dsimp only [F]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      calc ‖∑ i, ∑ j, (H a)ᵀ i j * gaussD g j i‖
          ≤ ∑ i, ∑ j, ‖(H a)ᵀ i j‖ * ‖gaussD g j i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul]))
        _ ≤ ∑ i, ∑ j, ‖(H a)ᵀ i j‖ * (2 * (1 + ∑ x, ‖g x‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hDle j i) (norm_nonneg _)
        _ = 2 * (∑ i, ∑ j, ‖(H a)ᵀ i j‖) * (1 + ∑ x, ‖g x‖ ^ 2) := by
            simp_rw [← Finset.sum_mul]
            ring
    have hBle : ∀ (a : κ) (y : Y),
        ‖(B a *ᵥ gaussQ k g) y‖ ≤ (∑ y', ∑ p, ‖B a y' p‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ k := by
      intro a y
      simp only [Matrix.mulVec, dotProduct]
      calc ‖∑ p, B a y p * gaussQ k g p‖
          ≤ ∑ p, ‖B a y p‖ * ‖gaussQ k g p‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul])
        _ ≤ ∑ p, ‖B a y p‖ * (1 + ∑ x, ‖g x‖ ^ 2) ^ k :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left (norm_gaussQ_le k g p) (norm_nonneg _)
        _ = (∑ p, ‖B a y p‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ k := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ y', ∑ p, ‖B a y' p‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ k :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun y' => ∑ p, ‖B a y' p‖)
                (fun y' _ => Finset.sum_nonneg fun p _ => norm_nonneg _) (Finset.mem_univ y))
              (pow_nonneg h1pos _)
    have hyle : ∀ y : Y, ‖avec g y‖ ≤ (∑ a, Cterm a) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (k + 1) := by
      intro y
      dsimp only [avec]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ‖∑ a, F a g * (B a *ᵥ gaussQ k g) y‖
          ≤ ∑ a, ‖F a g‖ * ‖(B a *ᵥ gaussQ k g) y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by rw [norm_mul])
        _ ≤ ∑ a, (2 * (∑ i, ∑ j, ‖(H a)ᵀ i j‖) * (1 + ∑ x, ‖g x‖ ^ 2)) *
              ((∑ y', ∑ p, ‖B a y' p‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ k) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul (hFle a) (hBle a y) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num)
                  (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)) h1pos)
        _ = (∑ a, Cterm a) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (k + 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [Cterm]
            rw [pow_succ]
            ring
    calc ∑ y, ‖avec g y‖ ^ 2
        ≤ ∑ _y : Y, ((∑ a, Cterm a) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (k + 1)) ^ 2 :=
          Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hyle y) 2
      _ = C * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * (k + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← pow_mul, mul_comm (k + 1) 2]
          dsimp only [C]
          ring
  have hnorm := norm_integral_tensor_conj_le k avec (fun y => (hQcont y).aestronglyMeasurable) hint_avec
  rw [Fintype.sum_prod_type] at hnorm
  refine le_trans ?_ hnorm
  refine le_of_eq (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_)
  rw [hcoeff y p]

end

end Indefinite.LApp
