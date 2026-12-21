import Indefinite.LAppGaussRes
import Indefinite.LAppLoewner

/-!
# The inverse under the Gaussian compression, part A: integrability, affine integrands, bounds

First part of the Tier C module `LAppInvCompression` (`[L17]`, `eq:invcompression`), namespace
`Indefinite.LApp`. It imports the Tier C modules `LAppGaussRes` and `LAppLoewner` and no other
Tier C module. Consumers import `Indefinite.LAppInvCompression`, which imports this file and
contains `[L17]` itself; the module docstring there has the paper and plan references, the names
table and the conventions (which apply here too).

**Paper.** Appendix D (`weights.tex`), subsections `app:gaussian-moments` (`eq:invcompression`)
and `app:lost` (its two uses: `H = I + λY` in the first term of `eq:splitweights`, with
"`2λ²x/(1 + λx)² ≤ λ/2` for `x ≥ 0`"; `H_i = I + θ ∑_{j ≤ i} (Y_jᵀ − I) ⪰ I/2` for the long
intervals of `eq:dyadic`).

**Plan.** lower-bound appendix outline §5.1 (module `LAppInvCompression`), `[L17]` (Parts 1.B and
2.B: "integrable since the integrands are polynomially bounded against the Gaussian"), `[L18]` (3),
`[L19]` (4), flag FL10; Tier C outline Part 5.6 (row `LAppInvCompression`), Part 9 item 4.

## Main declarations

* `integrable_gaussT_inner`: the integrands `⟪W_g ξ, f(g) W_g η⟫` of `gaussT_inner` are integrable;
* `gaussTIntegrable_inv`: `g ↦ H(g)⁻¹` is in the class `GaussTIntegrable` when `H` is measurable
  and `c · 1 ⪯ H(g)`, `c > 0`;
* affine integrands `M + bY`: `gaussTIntegrable_const_add_smul`,
  `gaussTIntegrable_const_add_smul_sq`, `gaussT_const_add_smul` (`𝒯(M + bY) = M ⊗ 1 + b 𝒯(Y)`),
  `gaussT_one_add_smul` (`𝒯(1 + bY) = 1 + b 𝒯(Y)`), `gaussT_sq_sub_sq_const_add_smul` (the
  variance of `M + bY` is `b²` times that of `Y`);
* scalar bounds through `𝒯`: `scalar_le_gaussT`, `gaussT_le_scalar`, `gaussT_posDef_of_scalar_le`,
  `inv_gaussT_le_of_scalar_le`;
* the scalar inequality of `app:lost` in operator form: `two_mul_sq_smul_inv_conj_le`
  (`2λ² (1 + λX)⁻¹ X (1 + λX)⁻¹ ⪯ λ/2` for `X ⪰ 0`).

## Route

Write `V = gaussBra k g`, `⟪x, y⟫ = star x ⬝ᵥ y`.
1. `integrable_gaussT_inner`: `(V ξ) z = ∑ₚ conj ⟨p|q(g)⟩ ξ (z, p)` (`gaussBra_mulVec_apply`,
   `gaussAmp`), so the integrand is the finite sum
   `∑ z z' p p', conj (ξ (z, p)) * η (z', p') * (f g z z' * (gaussQ k g p * conj (gaussQ k g p')))`
   of multiples of the integrable functions `hf z z' p p'` (`integrable_finsetSum`,
   `Integrable.const_mul`); this is the computation behind `gaussT_inner`.
2. `gaussTIntegrable_inv`: `gaussTIntegrable_of_norm_le_poly` with `C = c⁻¹`, `m = 0`. The bound:
   an entry is at most the operator norm (`TC.norm_mulVec_le` on a basis vector) and
   `‖H(g)⁻¹‖ ≤ c⁻¹` (`norm_inv_le_of_scalar_le`). Measurability: `Matrix.inv_def`
   (`M⁻¹ = M.det⁻¹ʳ • M.adjugate`, and `Ring.inverse_eq_inv'` on `ℂ`); `det` and the entries of
   `adjugate` (`Matrix.det_apply`, `Matrix.adjugate_apply`) are polynomials in the entries
   (`Finset.aestronglyMeasurable_fun_sum`, `Finset.aestronglyMeasurable_fun_prod`,
   `AEStronglyMeasurable.mul`, or `fun_prop`), and `z ↦ z⁻¹` is measurable (`AEMeasurable.inv`,
   then `AEMeasurable.aestronglyMeasurable`).
3. `gaussTIntegrable_const_add_smul_sq`: `(M + bY)² = M² + b • (M * Y + Y * M) + b² • Y²`
   (`sq`, `add_mul`, `mul_add`, `smul_mul_assoc`, `mul_smul_comm`, `smul_smul`); closure lemmas
   `GaussTIntegrable.const_mul`, `.mul_const`, `.smul`, `.add`, `gaussTIntegrable_const`.
4. `gaussT_sq_sub_sq_const_add_smul`: the same expansion; `gaussT_add`, `gaussT_smul`,
   `gaussT_const_mul hY M`, `gaussT_mul_const hY M`, `gaussT_const` and `Matrix.mul_kronecker_mul`
   (`M² ⊗ 1 = (M ⊗ 1)²`); expand `(M ⊗ 1 + b • 𝒯(Y))²` the same way and cancel (`abel`/`module`).
5. `two_mul_sq_smul_inv_conj_le`: `B = 1 + λX ≻ 0` (`LC.posDef_one_add_smul`) commutes with `X`,
   hence `B⁻¹` commutes with `X` (`commute_nonsing_inv`); then
   `(λ/2) · 1 − 2λ² B⁻¹ X B⁻¹ = (λ/2) • B⁻¹ (1 − λX)² B⁻¹`, because `B⁻¹ B² B⁻¹ = 1` and
   `(λ/2) B² − 2λ² X = (λ/2) (1 − λX)²`; the right side is `⪰ 0` as a congruence by the Hermitian
   `B⁻¹` of the square of the Hermitian `1 − λX` (`Matrix.PosSemidef.conjTranspose_mul_mul_same`).
   (Alternatively: functional calculus of `X`, `2λ²x/(1 + λx)² ≤ λ/2 ⟺ (1 − λx)² ≥ 0`.)
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### Integrability -/

/-- The integrands of `gaussT_inner` are integrable: `g ↦ ⟪W_g ξ, f(g) W_g η⟫` is a finite linear
combination of the functions `f(g)_{z z'} ⟨p|q(g)⟩ conj ⟨p'|q(g)⟩`. -/
theorem integrable_gaussT_inner {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (ξ η : Z × TensorPowerProfile ι k → ℂ) :
    Integrable (fun g => star (gaussBra k g *ᵥ ξ) ⬝ᵥ (f g *ᵥ (gaussBra k g *ᵥ η)))
      (cgaussPi ι) := by
  have hexp : ∀ g, star (gaussBra k g *ᵥ ξ) ⬝ᵥ (f g *ᵥ (gaussBra k g *ᵥ η)) =
      ∑ z, ∑ z', ∑ p, ∑ p',
        (star (ξ (z, p)) * η (z', p')) *
          (f g z z' * (gaussQ k g p * conj (gaussQ k g p'))) := by
    intro g
    have hbra : ∀ (v : Z × TensorPowerProfile ι k → ℂ) (z : Z),
        (gaussBra k g *ᵥ v) z = ∑ p, star (gaussQ k g p) * v (z, p) := by
      intro v z
      rw [gaussBra_mulVec_apply, gaussAmp, dotProduct]
      rfl
    have hstep1 : ∀ z, star ((gaussBra k g *ᵥ ξ) z) * ∑ z', f g z z' * (gaussBra k g *ᵥ η) z' =
        ∑ p, ∑ z', ∑ p', (star (ξ (z, p)) * gaussQ k g p) *
          (f g z z' * (star (gaussQ k g p') * η (z', p'))) := by
      intro z
      rw [hbra, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [hbra, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => by ring
    change ∑ z, star ((gaussBra k g *ᵥ ξ) z) * ∑ z', f g z z' * (gaussBra k g *ᵥ η) z' = _
    congr 1
    funext z
    rw [hstep1 z, Finset.sum_comm]
    congr 1
    funext z'
    congr 1
    funext p
    congr 1
    funext p'
    change (star (ξ (z, p)) * gaussQ k g p) * (f g z z' * (star (gaussQ k g p') * η (z', p'))) =
      (star (ξ (z, p)) * η (z', p')) * (f g z z' * (gaussQ k g p * star (gaussQ k g p')))
    ring
  simp_rw [hexp]
  refine integrable_finsetSum Finset.univ fun z _ =>
    integrable_finsetSum Finset.univ fun z' _ =>
      integrable_finsetSum Finset.univ fun p _ =>
        integrable_finsetSum Finset.univ fun p' _ => ?_
  exact (hf z z' p p').const_mul (star (ξ (z, p)) * η (z', p'))

section L2NormHelper

open scoped Matrix.Norms.L2Operator

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_entry_le_opNorm (M : Matrix Z Z ℂ) (z z' : Z) :
    ‖M z z'‖ ≤ ‖M‖ := by
  let v : Z → ℂ := Pi.single z' 1
  have heq : (M *ᵥ v) z = M z z' := by
    simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : ‖M z z'‖ ^ 2 ≤ ∑ i, ‖(M *ᵥ v) i‖ ^ 2 := by
    rw [← heq]
    exact Finset.single_le_sum (f := fun i => ‖(M *ᵥ v) i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  have h2 : ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
    TC.sum_norm_sq_mulVec_le M v
  have h3 : ∑ j, ‖v j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z']
    · simp [v]
    · intro j _ hj
      simp [v, Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ z') h
  rw [h3, mul_one] at h2
  nlinarith [norm_nonneg (M z z'), norm_nonneg M, h1, h2]

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_inv_entry_le_of_scalar_le {M : Matrix Z Z ℂ} {c : ℝ} (hc : 0 < c)
    (hM : (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ M) (z z' : Z) :
    ‖M⁻¹ z z'‖ ≤ c⁻¹ :=
  (norm_entry_le_opNorm M⁻¹ z z').trans (norm_inv_le_of_scalar_le hc hM)

end L2NormHelper

/-- **Integrability of the inverse**: if the entries of `H` are a.e. strongly measurable and
`c · 1 ⪯ H(g)` with `c > 0`, then `g ↦ H(g)⁻¹` is in the class `GaussTIntegrable` (its entries
are measurable and bounded by `‖H(g)⁻¹‖ ≤ c⁻¹`). -/
theorem gaussTIntegrable_inv {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hmeas : ∀ z z', AEStronglyMeasurable (fun g => H g z z') (cgaussPi ι)) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) :
    GaussTIntegrable k fun g => (H g)⁻¹ := by
  have hdet_of : ∀ M : (ι → ℂ) → Matrix Z Z ℂ,
      (∀ a b, AEMeasurable (fun g => M g a b) (cgaussPi ι)) →
      AEMeasurable (fun g => (M g).det) (cgaussPi ι) := by
    intro M hM
    have hEq : (fun g => (M g).det) =
        fun g => ∑ σ : Equiv.Perm Z, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M g (σ i) i := by
      funext g
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    refine Finset.aemeasurable_fun_sum Finset.univ fun σ _ => ?_
    exact (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hM (σ i) i).const_mul _
  have hmeas_inv : ∀ z z', AEStronglyMeasurable (fun g => (H g)⁻¹ z z') (cgaussPi ι) := by
    intro z z'
    have hdet : AEMeasurable (fun g => (H g).det) (cgaussPi ι) :=
      hdet_of H fun a b => (hmeas a b).aemeasurable
    have hadj : AEMeasurable (fun g => (H g).adjugate z z') (cgaussPi ι) := by
      have hEq : (fun g => (H g).adjugate z z') =
          fun g => ((H g).updateRow z' (Pi.single z 1)).det := by
        funext g
        exact Matrix.adjugate_apply (H g) z z'
      rw [hEq]
      refine hdet_of _ fun a b => ?_
      by_cases ha : a = z'
      · subst ha
        simpa only [Matrix.updateRow_self] using aemeasurable_const
      · simpa only [Matrix.updateRow_ne ha] using (hmeas a b).aemeasurable
    have hEq : (fun g => (H g)⁻¹ z z') = fun g => (H g).det⁻¹ * (H g).adjugate z z' := by
      funext g
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hEq]
    exact (hdet.inv.mul hadj).aestronglyMeasurable
  refine gaussTIntegrable_of_norm_le_poly hmeas_inv (C := c⁻¹) (m := 0) fun g z z' => ?_
  simpa using norm_inv_entry_le_of_scalar_le hc (hH g) z z'

/-- Affine integrands `M + bY` are integrable with `Y`. -/
theorem gaussTIntegrable_const_add_smul {k : ℕ} {Y : (ι → ℂ) → Matrix Z Z ℂ}
    (hY : GaussTIntegrable k Y) (M : Matrix Z Z ℂ) (b : ℂ) :
    GaussTIntegrable k fun g => M + b • Y g :=
  (gaussTIntegrable_const k M).add (hY.smul b)

/-- Squares of affine integrands: `(M + bY)² = M² + b (MY + YM) + b² Y²` is integrable with `Y`
and `Y²`. -/
theorem gaussTIntegrable_const_add_smul_sq {k : ℕ} {Y : (ι → ℂ) → Matrix Z Z ℂ}
    (hY : GaussTIntegrable k Y) (hY2 : GaussTIntegrable k fun g => Y g ^ 2) (M : Matrix Z Z ℂ)
    (b : ℂ) : GaussTIntegrable k fun g => (M + b • Y g) ^ 2 := by
  have e : (fun g => (M + b • Y g) ^ 2) =
      fun g => (M * M + b • (M * Y g + Y g * M)) + (b * b) • Y g ^ 2 := by
    funext g
    calc (M + b • Y g) ^ 2
        = (M + b • Y g) * (M + b • Y g) := sq _
      _ = M * M + b • (M * Y g) + b • (Y g * M) + (b * b) • (Y g * Y g) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          abel
      _ = (M * M + b • (M * Y g + Y g * M)) + (b * b) • Y g ^ 2 := by
          rw [sq (Y g), smul_add]
          abel
  rw [e]
  exact ((gaussTIntegrable_const k (M * M)).add
    (((hY.const_mul M).add (hY.mul_const M)).smul b)).add (hY2.smul (b * b))

/-! ### Affine integrands: mean and variance -/

/-- `𝒯(M + bY) = M ⊗ 1 + b 𝒯(Y)` (for `M = 1`: `𝒯(1 + λY) = 1 + λ𝒯(Y)` with
`Matrix.one_kronecker_one`). -/
theorem gaussT_const_add_smul {k : ℕ} {Y : (ι → ℂ) → Matrix Z Z ℂ} (hY : GaussTIntegrable k Y)
    (M : Matrix Z Z ℂ) (b : ℂ) :
    gaussT k (fun g => M + b • Y g) =
      M ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ) + b • gaussT k Y := by
  rw [gaussT_add (gaussTIntegrable_const k M) (hY.smul b), gaussT_const, gaussT_smul]

/-- `𝒯(1 + bY) = 1 + b 𝒯(Y)` (`[L18]` (2)–(3): `𝒯(H) = 1 + λ𝒯(Y)` for `H = 1 + λY`). -/
theorem gaussT_one_add_smul {k : ℕ} {Y : (ι → ℂ) → Matrix Z Z ℂ} (hY : GaussTIntegrable k Y)
    (b : ℂ) : gaussT k (fun g => 1 + b • Y g) = 1 + b • gaussT k Y := by
  rw [gaussT_const_add_smul hY, Matrix.one_kronecker_one]

/-- **The variance of an affine integrand** (`[L18]` (3), `[L19]` (4)): for a constant `M` (not
necessarily commuting with `Y`) and `b ∈ ℂ`,
`𝒯((M + bY)²) − 𝒯(M + bY)² = b² (𝒯(Y²) − 𝒯(Y)²)`. -/
theorem gaussT_sq_sub_sq_const_add_smul {k : ℕ} {Y : (ι → ℂ) → Matrix Z Z ℂ}
    (hY : GaussTIntegrable k Y) (hY2 : GaussTIntegrable k fun g => Y g ^ 2) (M : Matrix Z Z ℂ)
    (b : ℂ) :
    gaussT k (fun g => (M + b • Y g) ^ 2) - gaussT k (fun g => M + b • Y g) ^ 2 =
      b ^ 2 • (gaussT k (fun g => Y g ^ 2) - gaussT k Y ^ 2) := by
  have e : (fun g => (M + b • Y g) ^ 2) =
      fun g => (M * M + b • (M * Y g + Y g * M)) + (b * b) • Y g ^ 2 := by
    funext g
    calc (M + b • Y g) ^ 2
        = (M + b • Y g) * (M + b • Y g) := sq _
      _ = M * M + b • (M * Y g) + b • (Y g * M) + (b * b) • (Y g * Y g) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          abel
      _ = (M * M + b • (M * Y g + Y g * M)) + (b * b) • Y g ^ 2 := by
          rw [sq (Y g), smul_add]
          abel
  rw [e]
  have hMM := gaussTIntegrable_const (ι := ι) k (M * M)
  have hMY := hY.const_mul M
  have hYM := hY.mul_const M
  have hmid := (hMY.add hYM).smul b
  have h2 := hY2.smul (b * b)
  rw [gaussT_add (hMM.add hmid) h2, gaussT_add hMM hmid, gaussT_smul, gaussT_add hMY hYM,
    gaussT_smul, gaussT_const, gaussT_const_mul hY M, gaussT_mul_const hY M,
    gaussT_const_add_smul hY M b]
  have hK : (M ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ)) *
      (M ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ)) =
      (M * M) ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    smul_sub, hK]
  abel

/-! ### Scalar bounds pass through the compression -/

/-- `c · 1 ⪯ H(g)` for all `g` gives `c · 1 ⪯ 𝒯(H)` (unitality and monotonicity). -/
theorem scalar_le_gaussT {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ} (hint : GaussTIntegrable k H)
    {c : ℝ} (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) :
    (c : ℂ) • (1 : Matrix (Z × TensorPowerProfile ι k) (Z × TensorPowerProfile ι k) ℂ) ≤
      gaussT k H := by
  have h := gaussT_mono (gaussTIntegrable_const k ((c : ℂ) • (1 : Matrix Z Z ℂ))) hint hH
  rwa [gaussT_const, Matrix.smul_kronecker, Matrix.one_kronecker_one] at h

/-- `H(g) ⪯ C · 1` for all `g` gives `𝒯(H) ⪯ C · 1`. -/
theorem gaussT_le_scalar {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ} (hint : GaussTIntegrable k H)
    {C : ℝ} (hH : ∀ g, H g ≤ (C : ℂ) • (1 : Matrix Z Z ℂ)) :
    gaussT k H ≤
      (C : ℂ) • (1 : Matrix (Z × TensorPowerProfile ι k) (Z × TensorPowerProfile ι k) ℂ) := by
  have h := gaussT_mono hint (gaussTIntegrable_const k ((C : ℂ) • (1 : Matrix Z Z ℂ))) hH
  rwa [gaussT_const, Matrix.smul_kronecker, Matrix.one_kronecker_one] at h

/-- `𝒯(H)` is positive definite (so `A = 𝒯(H)` is invertible) when `c · 1 ⪯ H` with `c > 0`. -/
theorem gaussT_posDef_of_scalar_le {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) : (gaussT k H).PosDef :=
  posDef_of_scalar_le hc (scalar_le_gaussT hint hH)

/-- `𝒯(H)⁻¹ ⪯ c⁻¹ · 1` when `c · 1 ⪯ H` with `c > 0`. -/
theorem inv_gaussT_le_of_scalar_le {k : ℕ} {H : (ι → ℂ) → Matrix Z Z ℂ}
    (hint : GaussTIntegrable k H) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g, (c : ℂ) • (1 : Matrix Z Z ℂ) ≤ H g) :
    (gaussT k H)⁻¹ ≤
      ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Z × TensorPowerProfile ι k) (Z × TensorPowerProfile ι k) ℂ) :=
  LC.inv_le_of_scalar_le hc (scalar_le_gaussT hint hH)

/-! ### The scalar inequality of the first term (`app:lost`, `[L18]` (3)) -/

/-- **`2λ²x/(1 + λx)² ≤ λ/2` for `x ≥ 0`** (`app:lost`, first term of `eq:splitweights`) in
operator form: for `X ⪰ 0` and `λ ≥ 0`, `2λ² (1 + λX)⁻¹ X (1 + λX)⁻¹ ⪯ (λ/2) · 1`. -/
theorem two_mul_sq_smul_inv_conj_le {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((2 * lam ^ 2 : ℝ) : ℂ) • ((1 + (lam : ℂ) • X)⁻¹ * X * (1 + (lam : ℂ) • X)⁻¹) ≤
      ((lam / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  let B : Matrix n n ℂ := 1 + (lam : ℂ) • X
  have hB : B.PosDef := LC.posDef_one_add_smul hX hlam
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB.isUnit
  have hBB1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hBB2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hBinvh : B⁻¹ᴴ = B⁻¹ := hB.inv.isHermitian.eq
  let D : Matrix n n ℂ := 1 - (lam : ℂ) • X
  have hDh : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hX.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hpsd : (B⁻¹ᴴ * (Dᴴ * D) * B⁻¹).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self D).conjTranspose_mul_mul_same B⁻¹
  have hscaled : (((lam / 2 : ℝ) : ℂ) • (B⁻¹ᴴ * (Dᴴ * D) * B⁻¹)).PosSemidef :=
    hpsd.smul (Complex.zero_le_real.2 (by linarith))
  have hBsq_sub : Dᴴ * D = B * B - (4 * (lam : ℂ)) • X := by
    rw [hDh]
    simp only [D, B, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h4 : (4 * (lam : ℂ)) • X =
        (lam : ℂ) • X + (lam : ℂ) • X + (lam : ℂ) • X + (lam : ℂ) • X := by
      rw [← add_smul, ← add_smul, ← add_smul]
      congr 1
      ring
    rw [h4]
    abel
  have hEq : ((lam / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      ((2 * lam ^ 2 : ℝ) : ℂ) • (B⁻¹ * X * B⁻¹) =
      ((lam / 2 : ℝ) : ℂ) • (B⁻¹ᴴ * (Dᴴ * D) * B⁻¹) := by
    rw [hBinvh, hBsq_sub, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    have h1 : B⁻¹ * (B * B) * B⁻¹ = 1 := by
      calc B⁻¹ * (B * B) * B⁻¹ = (B⁻¹ * B) * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hBB1, hBB2, Matrix.mul_one]
    have h2 : B⁻¹ * ((4 * (lam : ℂ)) • X) * B⁻¹ = (4 * (lam : ℂ)) • (B⁻¹ * X * B⁻¹) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, h2, smul_smul,
      show ((lam / 2 : ℝ) : ℂ) * (4 * (lam : ℂ)) = ((2 * lam ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
  rw [Matrix.le_iff]
  change (((lam / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
    ((2 * lam ^ 2 : ℝ) : ℂ) • (B⁻¹ * X * B⁻¹)).PosSemidef
  rw [hEq]
  exact hscaled

end

end Indefinite.LApp
