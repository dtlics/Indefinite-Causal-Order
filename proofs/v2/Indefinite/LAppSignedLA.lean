import Indefinite.LAppCoherent
import Indefinite.LAppGaussMGF
import Indefinite.LAppFreedman
import Indefinite.LAppNet

/-!
# Signed Gaussian resolution and `eq:signed` (`LAppSignedLA`, `[H22]`)

First, self-contained part of the Tier C module `LAppSignedL` (claim `[H22]`, `eq:signed`);
contains the two-Gaussian compression `gaussT2`/`gaussTs2`, the product measures `gaussNu2`,
the concentration bound `eq:signed` on `‖(D₊ᵀ - D₋ᵀ) / n‖`, its layer-cake squared-tail
corollary `eq_signed_sq_tail`, and the deterministic register-level operator inequality
`signedBellSum_sq_le_of_tails` / `regSignedBellSum_sq_le_of_count_and_diff` used by both
`Indefinite.LAppSignedL` (`L_t(M)`) and `Indefinite.LAppSignedF` (`F_t`).
Consumers import only `Indefinite.LAppSignedL`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:signed` ("Two signed sums of
Bell tests", lines 328–349):
* Split the surviving registers by sign and apply the Gaussian resolution on each list; the
  signed Bell sum is the compression of `(D_+ᵀ - D_-ᵀ) / n`.
* For a fixed unit direction `z`, if the unsigned directional count is `O(K r)` with tail
  `O(e^{-c K b})` on good samples (`r ≥ n`) and signed outcomes are conditionally centered,
  Freedman's inequality at deviation `K √(n r)` gives tail `O(e^{-c K n})`.
* Gamma fluctuations of `z† D_± z` around `n + K_±(z)` are `≤ K √(n r)` off `e^{-c K n}`; the
  offsets `n` cancel; a `1/4`-net on the single Hermitian matrix `D_+ᵀ - D_-ᵀ` gives
  `Pr{‖D_+ᵀ - D_-ᵀ‖ / n > C K √(r / n), good} ≤ C e^{-c' K n}` (`eq:signed`).
* Applied under the integral using Kadison–Schwarz `‖𝒯(f) ξ‖² ≤ ⟨𝒯(f† f)⟩_ξ` (E10), and
  integrated over the tail wherever `n` may be much smaller than `b`.

**Plan.**  Tier C outline Part 5.8 (row `LAppSignedL`: imports `LAppCoherent`,
`LAppGaussMGF`, `LAppFreedman`, `LAppNet`); lower-bound appendix outline claim `[H22]` (Part 1.D,
Part 2.D steps (1)–(5)) and §5.4 entry `LAppSignedL` (`eq_signed`).

## Names (plan → Lean)

| plan | here |
|---|---|
| `D₊ᵀ - D₋ᵀ` divided by `n` | `gaussDiff` |
| two-Gaussian compression `𝒯₂`, `ν₂` | `gaussT2`, `gaussTs2`, `gaussT2_kadison`, `gaussNu2` |
| two-sided sector gamma tail (`[H22]` (3)) | `gaussTs_indicator_abs_sub_le_countProj`, `gaussTs2_indicator_norm_diff_le` |
| `eq_signed` (`[H22]`) | `eq_signed`, `eq_signed_sq_tail` |
| register-level signed Bell sum bound (for `LAppSignedL` & `LAppSignedF`) | `signedBellSum_sq_le_of_tails`, `regSignedBellSum_sq_le_of_count_and_diff` |

## Conventions

* `c` is the single-leg finite type (`TC.Dat k` on registers, `h = Fintype.card c = 2^k`).
  The product Gaussian space `(c × c → ℂ) × (c × c → ℂ)` does **not** depend on `(k₁, k₂)`, so
  measures `gaussNu2 k₁ k₂ (ξ ω)` with varying `(k₁, k₂) = ((S_pos ω).card, (S_neg ω).card)` can
  be summed directly over `ω ∈ G`.
* With `a = 144 * √(1 + c₁) * √(r_scale / h)`, `u ≥ 1`, `h ≤ r_scale`, and `0 ≤ c₁`:
  `δ = h * (a * u) / 6 = 24 * √(1 + c₁) * u * √(h * r_scale)` yields both gamma exponent
  `min(δ² / (h + c₁ u r_scale), δ) / 4 ≥ 6 u h` and Freedman exponent
  `δ² / (2 (c₁ u r_scale + δ / 3)) ≥ 6 u h`, so `|𝒩| ≤ e^{5h}` leaves `exp(-(u * h))`.
* Notice the scaling `a = O(√(1 + c₁) √(r_scale / h))`, so `a² = O((1 + c₁) r_scale / h)`.
* In `eq_signed_sq_tail` and `signedBellSum_sq_le_of_tails`, layer-cake integration is done via
  the discrete sum `∑' j : ℕ, (a * (u₀ + j + 1))² * 1_{a * (u₀ + j) < ‖gaussDiff‖}`, giving
  coefficient `96` with `exp(-(u₀ * h / 2))` and zero dependence on `m` or `max(k₁, k₂)`.
* All statements hold at edge cases `IsEmpty c` (where `gaussDiff = 0`), `k₁ = 0`, `k₂ = 0`,
  `G = ∅`, `c₁ = 0`, `c₂ = 0`, `C_B = 0`, and `k = 0` (`h = 1`).

## Consumers

* `LAppSignedL` (`[H21]` L part): `regSignedBellSum_sq_le_of_count_and_diff` (with
  `r_scale = HP.T₀`, `c₁ = 1 / cs.lam + 306`, `u₀ = 4`, `C_B = 15`).
* `LAppSignedF` (`[H21]` F part): `eq_signed`, `eq_signed_sq_tail`, `exists_symExt2_vector`,
  `signedBellSum_sq_le_of_tails`, `regSignedBellSum_sq_le_of_count_and_diff` (with `r_scale = HP.b`,
  `Y = .ref`, `S_pos, S_neg ⊆ {.slotIn s}`).

## Proof routes

* `gaussDiff_isHermitian`, `reQuad_gaussDiff`: `(gaussD g).IsHermitian` (PSD), transpose preserves
  Hermiticity, and `LAppCountsAAux.reQuad_gaussD_transpose`.
* `gaussT2_kadison` / `norm_gaussT2_mulVec_sq_le`: mirror `LAppGaussRes.norm_gaussT_mulVec_sq_le`
  using pointwise Cauchy–Schwarz on the product measure `(cgaussPi ι₁).prod (cgaussPi ι₂)` and
  `integral_normSq_gaussBra2` (`∫ ‖gaussBra2 *ᵥ ξ‖² = ‖ξ‖²` by Fubini + `integral_normSq_gaussBra`).
* `gaussNu2_real_univ`, `integral_gaussNu2_eq_inner`: mirror `LAppGaussMGF.gaussNu_real_univ` and
  `integral_gaussNu_eq_inner`.
* `gaussTs_indicator_abs_sub_le_countProj`: both sides are Hermitian; test quadratic forms against
  `ξ : TensorPowerProfile (c × c) m → ℂ` via `integral_gaussNu_eq_inner`, `mgf_gaussDirVar_sector`,
  `integrable_exp_gaussDirVar`, and `LAppChernoff.tail_of_mgf` (`Z = PUnit`).
* `gaussTs2_indicator_norm_diff_le`: vacuous if `IsEmpty c`; else `h ≥ 1`.  By
  `exists_mem_sphereNet_lt_abs_reQuad` and `reQuad_gaussDiff`, cover `{a u < ‖gaussDiff‖}` by
  `⋃_{z ∈ 𝒩} {h a u / 2 < |gaussDirVar (star z) g₁ - gaussDirVar (star z) g₂|}`.  For each
  `z ∈ 𝒩` (`w = star z`), insert `∑_{K₁, K₂} P₁ K₁ ⊗ P₂ K₂ = 1` using `countProj_commute_gaussTs`
  (applied per coordinate via Fubini `MeasureTheory.integral_prod`).  For `(K₁, K₂)` with
  `K₁ + K₂ ≤ R` and `|K₁ - K₂| ≤ δ = h a u / 6`, triangle inequality splits the indicator into the
  two one-variable tails `δ ≤ |gaussDirVar w gᵢ - (h + Kᵢ)|`, bounded by
  `gaussTs_indicator_abs_sub_le_countProj` and `min(δ²/(h + R), δ) / 4 ≥ 6 u h`; for the remaining
  `(K₁, K₂)`, bound the indicator by `1`.
* `eq_signed`: apply `integral_gaussNu2_eq_inner` and `gaussTs2_indicator_norm_diff_le` to each
  `ω ∈ G`, sum over `ω ∈ G`, apply `hcount` and `LAppNet.card_sphereNet_le_exp` (`|𝒩| ≤ e^{5h}`).
* `eq_signed_sq_tail`: pointwise `X² ≤ ∑' j, (a (u₀ + j + 1))² * 1_{a (u₀ + j) < X}` on
  `{a u₀ < X}` (take `j = ⌈X / a - u₀⌉₊ - 1`); apply `lintegral_tsum`, `eq_signed`, and the
  elementary sum `∑' j : ℕ, (u₀ + j + 1)² * exp(-(u₀ + j) * h) ≤ 96 * exp(-(u₀ * h / 2))`
  (`4 (u₀+j)² ≤ 32 exp((u₀+j) h / 2)` and `∑' j, exp(-h/2)^j = (1 - exp(-h/2))⁻¹ ≤ 3`).
* `exists_symExt2_vector`: apply `LAppSymExt.symExt_vector` first on the `k₁` factor (with center
  `Z × TensorPower c k₂`) and then on the `k₂` factor (with center `Z × TensorPowerProfile _ k₁`),
  reindexing by `Equiv.prodAssoc` and `Equiv.prodComm`.
* `regCountProj_commute_of_disjoint`, `regCountProj_union_eq_sum`, `sum_regCountProj_pair_le`:
  expand `regCountProj` via `regDirWord` and split `A ⊆ S₁ ∪ S₂` into `(A ∩ S₁, A ∩ S₂)`.
* `signedBellSum_sq_le_of_tails`: for each `ω ∈ G`, lift `S_pos ω` and `S_neg ω` via
  `sitesLens ℛ p₁` and `sitesLens ℛ p₂` (`centerSitesLens2`), push `η ω = B ω *ᵥ ξ ω` into
  `exists_symExt2_vector`, apply `survivor_bell_sum` per factor and `norm_gaussT2_mulVec_sq_le`
  to bound `‖(Ssum S_pos - Ssum S_neg) *ᵥ η ω‖² ≤ ∫ ‖gaussDiff‖² ∂ν_{ψ η}`, split on
  `‖gaussDiff‖ ≤ a u₀` vs `a u₀ < ‖gaussDiff‖`, bound the tail terms using `eq_signed_sq_tail`'s
  stepwise `gaussTs2_indicator_norm_diff_le` + `hB_comm` + `hB_norm`
  (`‖Q *ᵥ (B ω *ᵥ ξ ω)‖² = ‖B ω *ᵥ (Q *ᵥ ξ ω)‖² ≤ C_B² ‖Q *ᵥ ξ ω‖²`), and apply `hcount` +
  `card_sphereNet_le_exp`.
* `regSignedBellSum_sq_le_of_count_and_diff`: plug `sum_regCountProj_pair_le` into
  `signedBellSum_sq_le_of_tails`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT MeasureTheory ComplexConjugate

namespace Indefinite.LApp

noncomputable section

/-! ### The signed Gaussian matrix `gaussDiff = (D₊ᵀ - D₋ᵀ) / h` -/

section GaussDiff

variable {c : Type*} [Fintype c] [DecidableEq c]

/-- The Hermitian random matrix `(D₊ᵀ - D₋ᵀ) / h` (`h = card c = n`) whose compression gives the
signed Bell-test sum (`[H22]`). -/
def gaussDiff (g₁ g₂ : c × c → ℂ) : Matrix c c ℂ :=
  (((Fintype.card c : ℝ)⁻¹ : ℝ) : ℂ) • ((gaussD g₁)ᵀ - (gaussD g₂)ᵀ)

omit [DecidableEq c] in
theorem gaussDiff_isHermitian (g₁ g₂ : c × c → ℂ) : (gaussDiff g₁ g₂).IsHermitian := by
  have hT : ∀ g : c × c → ℂ, (gaussD g)ᵀ.IsHermitian := fun g => by
    ext i j
    have h := congrFun (congrFun (gaussD_posSemidef g).isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  show (gaussDiff g₁ g₂)ᴴ = gaussDiff g₁ g₂
  rw [gaussDiff, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_sub, (hT g₁).eq, (hT g₂).eq]

omit [DecidableEq c] in
/-- Quadratic form of `gaussDiff` at `z`: `(z̄† D₊ z̄ - z̄† D₋ z̄) / h`. -/
theorem reQuad_gaussDiff (g₁ g₂ : c × c → ℂ) (z : EuclideanSpace ℂ c) :
    reQuad (gaussDiff g₁ g₂) z =
      (Fintype.card c : ℝ)⁻¹ *
        (gaussDirVar (star (WithLp.ofLp z)) g₁ - gaussDirVar (star (WithLp.ofLp z)) g₂) := by
  rw [gaussDiff, Complex.coe_smul, reQuad_smul, reQuad_sub,
    LAppCountsAAux.reQuad_gaussD_transpose, LAppCountsAAux.reQuad_gaussD_transpose]

/-- Norm bound `‖gaussDiff g₁ g₂‖ ≤ (‖g₁‖² + ‖g₂‖²) / h`. -/
theorem norm_gaussDiff_le (g₁ g₂ : c × c → ℂ) :
    ‖gaussDiff g₁ g₂‖ ≤ (Fintype.card c : ℝ)⁻¹ * (gaussNormSq g₁ + gaussNormSq g₂) := by
  unfold gaussDiff
  rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ‖(gaussD g₁)ᵀ - (gaussD g₂)ᵀ‖
      ≤ ‖(gaussD g₁)ᵀ‖ + ‖(gaussD g₂)ᵀ‖ := norm_sub_le _ _
    _ = ‖gaussD g₁‖ + ‖gaussD g₂‖ := by rw [norm_gaussD_transpose_eq, norm_gaussD_transpose_eq]
    _ ≤ gaussNormSq g₁ + gaussNormSq g₂ :=
        add_le_add (norm_gaussD_le_gaussNormSq g₁) (norm_gaussD_le_gaussNormSq g₂)

theorem continuous_gaussDiff_norm :
    Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => ‖gaussDiff g.1 g.2‖ := by
  have hmat : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => gaussDiff g.1 g.2 := by
    have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) => gaussDiff g.1 g.2) =
        fun g => ∑ i : c, ∑ j : c, gaussDiff g.1 g.2 i j • Matrix.single i j (1 : ℂ) := by
      funext g; ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [heq]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.smul ?_ continuous_const
    simp only [gaussDiff, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply,
      gaussD_apply]
    fun_prop
  exact hmat.norm

end GaussDiff

/-! ### Two-Gaussian compression `gaussT2` / `gaussTs2` and product measures `gaussNu2` -/

section TwoGauss

variable {ι₁ ι₂ c Z : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype c] [DecidableEq c] [Fintype Z] [DecidableEq Z]

/-- Entrywise integrability class for the two-Gaussian scalar compression `gaussTs2`. -/
def GaussTs2Integrable (k₁ k₂ : ℕ) (F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ) : Prop :=
  ∀ (p₁ p₁' : TensorPowerProfile ι₁ k₁) (p₂ p₂' : TensorPowerProfile ι₂ k₂),
    Integrable
      (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        F g.1 g.2 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
          (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))))
      ((cgaussPi ι₁).prod (cgaussPi ι₂))

/-- Entrywise integrability class for the two-Gaussian matrix compression `gaussT2`. -/
def GaussT2Integrable (k₁ k₂ : ℕ) (f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ) : Prop :=
  ∀ z z' : Z, GaussTs2Integrable k₁ k₂ fun g₁ g₂ => f g₁ g₂ z z'

/-- **Scalar two-Gaussian compression** `𝒯₂(F) = ∫ F(g₁, g₂) |q(g₁)⟩⟨q(g₁)| ⊗ |q(g₂)⟩⟨q(g₂)| d(μ₁ × μ₂)`. -/
def gaussTs2 (k₁ k₂ : ℕ) (F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ) :
    Matrix (TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂)
           (TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ :=
  Matrix.of fun i j =>
    ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      F g.1 g.2 * (gaussQ k₁ g.1 i.1 * conj (gaussQ k₁ g.1 j.1) *
        (gaussQ k₂ g.2 i.2 * conj (gaussQ k₂ g.2 j.2)))
      ∂((cgaussPi ι₁).prod (cgaussPi ι₂))

/-- **Matrix two-Gaussian compression** `𝒯₂(f)` on `ℂ^Z ⊗ Sym^{k₁}(ℂ^{ι₁}) ⊗ Sym^{k₂}(ℂ^{ι₂})`. -/
def gaussT2 (k₁ k₂ : ℕ) (f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ) :
    Matrix (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂)
           (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ :=
  Matrix.of fun i j => gaussTs2 k₁ k₂ (fun g₁ g₂ => f g₁ g₂ i.1 j.1) i.2 j.2

/-- Vectorized bra `1_Z ⊗ ⟨q(g₁)| ⊗ ⟨q(g₂)|` mapping `ℂ^Z ⊗ Sym^{k₁} ⊗ Sym^{k₂}` to `ℂ^Z`. -/
def gaussBra2 (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ) :
    Matrix Z (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ :=
  Matrix.of fun z i => if z = i.1 then conj (gaussQ k₁ g₁ i.2.1) * conj (gaussQ k₂ g₂ i.2.2) else 0

namespace LAppSignedLAAux

/-- Helper: `star z = conj z`. -/
theorem star_eq_conj' (z : ℂ) : star z = conj z := rfl

/-- Helper: `Re (star v ⬝ᵥ v) = ∑ i, ‖v i‖²`. -/
theorem re_star_dotProduct_self' {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, star_eq_conj', Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem normSq_mulVec_eq' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [← re_star_dotProduct_self' (A *ᵥ v), Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem re_star_dotProduct_le' {n : Type*} [Fintype n] (u v : n → ℂ) :
    (star u ⬝ᵥ v).re ≤ (∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) / 2 := by
  have h0 : 0 ≤ (star (u - v) ⬝ᵥ (u - v)).re := by
    rw [re_star_dotProduct_self']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (star (u - v) ⬝ᵥ (u - v)).re =
      (star u ⬝ᵥ u).re + (star v ⬝ᵥ v).re - 2 * (star u ⬝ᵥ v).re := by
    simp only [star_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re]
    have hsym : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
      have h : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
        simp only [dotProduct, star_sum, star_mul', star_star, mul_comm, Pi.star_apply]
      rw [← h, Complex.star_def, Complex.conj_re]
    linarith
  have hu := re_star_dotProduct_self' u
  have hv := re_star_dotProduct_self' v
  linarith

theorem integral_nonneg_complex' {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ}
    (hh : ∀ x, 0 ≤ h x) : 0 ≤ ∫ x, h x ∂μ := by
  have hre : ∀ x, h x = ((h x).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp (hh x)).2.symm])
  rw [integral_congr_ae (ae_of_all _ hre), integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.nonneg_iff.mp (hh x)).1)

theorem integrable_complex_re' {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) : Integrable (fun x => (F x).re) μ :=
  Complex.reCLM.integrable_comp hF

theorem integral_complex_re' {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) : ∫ x, (F x).re ∂μ = (∫ x, F x ∂μ).re :=
  Complex.reCLM.integral_comp_comm hF

theorem integrable_of_eq_fun' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : Integrable f μ) (h : ∀ x, f x = g x) : Integrable g μ := by
  have e : f = g := funext h; subst e; exact hf

theorem gaussAmp_eq_sum' {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    gaussAmp k ψ g = ∑ p, conj (gaussQ k g p) * ψ p := rfl

theorem norm_entry_le' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have he : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))‖ := by
    have hs : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ‖A i j‖ ^ 2 = ‖(A *ᵥ Pi.single j (1 : ℂ)) i‖ ^ 2 := by simp [Matrix.mulVec_single]
        _ ≤ ∑ r : m, ‖(A *ᵥ Pi.single j (1 : ℂ)) r‖ ^ 2 :=
            Finset.single_le_sum (f := fun r : m => ‖(A *ᵥ Pi.single j (1 : ℂ)) r‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j), norm_nonneg (WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ)))]
  have hj : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ)‖ = 1 := by
    have hs : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ j) h
    nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ))]
  exact he.trans (by simpa [hj] using h1)

theorem nonempty_of_unit' {c : Type*} [Fintype c] {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) :
    Nonempty c := by
  by_contra h
  haveI : IsEmpty c := not_nonempty_iff.mp h
  simp [dotProduct] at hz

theorem measurableEmbedding_mulVec' {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix.unitaryGroup n ℂ) :
    MeasurableEmbedding (fun g : n → ℂ => (W : Matrix n n ℂ) *ᵥ g) := by
  let e : (n → ℂ) ≃ₜ (n → ℂ) :=
    { toFun := fun g => (W : Matrix n n ℂ) *ᵥ g
      invFun := fun g => (star (W : Matrix n n ℂ)) *ᵥ g
      left_inv := fun g => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 := W.2.1
        rw [h, Matrix.one_mulVec]
      right_inv := fun g => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 := W.2.2
        rw [h, Matrix.one_mulVec]
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j) }
  exact e.measurableEmbedding

theorem norm_eq_one_of_mul_star' {w : ℂ} (h : w * star w = 1) : ‖w‖ = 1 := by
  have h1 : (‖w‖ ^ 2 : ℝ) = 1 := by
    have := congrArg Complex.re h
    rw [star_eq_conj', Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at this
    exact this
  nlinarith [norm_nonneg w]

theorem occupationRotation_star' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    ICO.MHSymmetric.occupationRotation (star W) k =
      (ICO.MHSymmetric.occupationRotation W k)ᴴ := by
  rw [Unitary.star_eq_inv]
  simp only [ICO.MHSymmetric.occupationRotation, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h : (unitaryTensorPowerMatrix (W⁻¹ : Matrix.unitaryGroup ι ℂ) k :
        CMatrix (QIT.TensorPower ι k)) =
      (unitaryTensorPowerMatrix W k : CMatrix (QIT.TensorPower ι k))ᴴ := by
    rw [unitaryTensorPowerMatrix_conjTranspose]
  rw [h]

theorem conj_diagonal_commute' {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (d d' : n → ℂ) :
    U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal d' * Uᴴ) =
      U * Matrix.diagonal d' * Uᴴ * (U * Matrix.diagonal d * Uᴴ) := by
  have hmul : ∀ a b : n → ℂ,
      U * Matrix.diagonal a * Uᴴ * (U * Matrix.diagonal b * Uᴴ) =
        U * (Matrix.diagonal a * Matrix.diagonal b) * Uᴴ := fun a b => by
    calc U * Matrix.diagonal a * Uᴴ * (U * Matrix.diagonal b * Uᴴ)
        = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, hmul, (Matrix.commute_diagonal d d').eq]

theorem gaussDirVar_legUnitary_mulVec' {c : Type*} [Fintype c] [DecidableEq c]
    (V : Matrix.unitaryGroup c ℂ) (i₀ : c) {z : c → ℂ}
    (hV : ∀ i, (V : Matrix c c ℂ) i i₀ = z i) (g : c × c → ℂ) :
    gaussDirVar z ((legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g) = ∑ α, ‖g (i₀, α)‖ ^ 2 := by
  have h1 : (V : Matrix c c ℂ)ᴴ * (V : Matrix c c ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
  have h2 : ∀ j, (∑ i, conj (z i) * (V : Matrix c c ℂ) i j) = if j = i₀ then 1 else 0 := by
    intro j
    have h := congrFun (congrFun h1 i₀) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_eq_conj', hV,
      Matrix.one_apply] at h
    simpa [eq_comm] using h
  have hsum : ∀ α : c, ∑ i, conj (z i) * ((legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g) (i, α) =
      g (i₀, α) := fun α => by
    have hleg : ∀ i, ((legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g) (i, α) =
        ∑ j, (V : Matrix c c ℂ) i j * g (j, α) := fun i => by
      simp only [legUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβ; simp [Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ α) h
    simp_rw [hleg, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, h2]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  unfold gaussDirVar
  set g' : c × c → ℂ := (legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g
  have hq : star z ⬝ᵥ (gaussD g' *ᵥ z) =
      ((∑ α, ‖∑ i, conj (z i) * g' (i, α)‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs : star z ⬝ᵥ (gaussD g' *ᵥ z) =
        ∑ i, ∑ j, ∑ α, conj (z i) * (g' (i, α) * conj (g' (j, α)) * z j) := by
      simp only [dotProduct, Matrix.mulVec, gaussD_apply, Pi.star_apply, star_eq_conj',
        Finset.mul_sum, Finset.sum_mul]
    rw [hlhs, Complex.ofReal_sum]
    calc ∑ i, ∑ j, ∑ α, conj (z i) * (g' (i, α) * conj (g' (j, α)) * z j)
        = ∑ i, ∑ α, ∑ j, conj (z i) * (g' (i, α) * conj (g' (j, α)) * z j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α, ∑ i, ∑ j, conj (z i) * (g' (i, α) * conj (g' (j, α)) * z j) :=
            Finset.sum_comm
      _ = ∑ α, ∑ i, ∑ j, (conj (z i) * g' (i, α)) * conj (conj (z j) * g' (j, α)) :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by simp [map_mul]; ring
      _ = ∑ α, (∑ i, conj (z i) * g' (i, α)) * conj (∑ j, conj (z j) * g' (j, α)) :=
            Finset.sum_congr rfl fun α _ => by rw [map_sum, Finset.sum_mul_sum]
      _ = ∑ α, ((‖∑ i, conj (z i) * g' (i, α)‖ ^ 2 : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun α _ => by rw [Complex.mul_conj', Complex.ofReal_pow]
  have hq' : star z ⬝ᵥ (gaussD g' *ᵥ z) = ((∑ α, ‖g (i₀, α)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hq]; congr 1; exact Finset.sum_congr rfl fun α _ => by rw [hsum α]
  exact (congrArg Complex.re hq').trans (Complex.ofReal_re _)

theorem one_kronecker_mulVec' {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X]
    (A : Matrix X X ℂ) (v : W × X → ℂ) (p : W × X) :
    (((1 : Matrix W W ℂ) ⊗ₖ A) *ᵥ v) p = (A *ᵥ fun x => v (p.1, x)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ p.1) h

theorem quad_submatrix_equiv' {m n : Type*} [Fintype m] [Fintype n] (M : Matrix n n ℂ)
    (e : m ≃ n) (u : n → ℂ) :
    star (u ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (u ∘ e)) = star u ⬝ᵥ (M *ᵥ u) := by
  have hu : (u ∘ e) ∘ e.symm = u := funext fun j => by simp
  rw [Matrix.submatrix_mulVec_equiv, hu]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun x => star (u x) * (M *ᵥ u) x

theorem sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

def arbTensorPower {α : Type*} [Inhabited α] : ∀ m : ℕ, QIT.TensorPower α m
  | 0 => PUnit.unit
  | m + 1 => (default, arbTensorPower m)

theorem gaussTs_apply_eq_zero_of_phase' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {H : (ι → ℂ) → ℂ}
    (hH : ∀ u : ι → ℂ, (∀ x, u x * star (u x) = 1) → ∀ g, H (Matrix.diagonal u *ᵥ g) = H g)
    {p p' : TensorPowerProfile ι k} (hpp : p ≠ p') : gaussTs k H p p' = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, p.1 x₀ ≠ p'.1 x₀ := by
    by_contra h; push Not at h; exact hpp (Subtype.ext (funext h))
  have hm0 : ((p.1 x₀ : ℝ) - (p'.1 x₀ : ℝ)) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hx₀
  let θ : ι → ℝ := fun x => if x = x₀ then Real.pi / ((p.1 x₀ : ℝ) - (p'.1 x₀ : ℝ)) else 0
  let u : ι → ℂ := fun x => Complex.exp ((θ x : ℂ) * Complex.I)
  have hu : ∀ x, u x * star (u x) = 1 := fun x => by
    dsimp [u]
    rw [Complex.mul_conj', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  have hprod : ∀ n : ι → ℕ, ∏ x, u x ^ n x = u x₀ ^ n x₀ := fun n => by
    rw [Finset.prod_eq_single x₀]
    · intro b _ hb
      simp [u, θ, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hphase : (∏ x, u x ^ p.1 x) * conj (∏ x, u x ^ p'.1 x) = -1 := by
    rw [hprod, hprod]
    dsimp [u, θ]
    rw [if_pos rfl, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.1 x₀ : ℂ) * ((Real.pi / ((p.1 x₀ : ℝ) - (p'.1 x₀ : ℝ)) : ℝ) * Complex.I) +
        (p'.1 x₀ : ℂ) * ((Real.pi / ((p.1 x₀ : ℝ) - (p'.1 x₀ : ℝ)) : ℝ) * -Complex.I) =
        Real.pi * Complex.I := by
      have hm0c : ((p.1 x₀ : ℂ) - (p'.1 x₀ : ℂ)) ≠ 0 := by
        exact_mod_cast hm0
      push_cast
      field_simp [hm0c]
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  let W : Matrix.unitaryGroup ι ℂ := QIT.diagonalPhaseUnitary u hu
  have hW : (W : Matrix ι ι ℂ) = Matrix.diagonal u := rfl
  have key := (measurePreserving_cgaussPi_mulVec W).integral_comp (measurableEmbedding_mulVec' W)
    (fun g => H g * (gaussQ k g p * conj (gaussQ k g p')))
  have hfac : ∀ g : ι → ℂ,
      H ((W : Matrix ι ι ℂ) *ᵥ g) *
        (gaussQ k ((W : Matrix ι ι ℂ) *ᵥ g) p * conj (gaussQ k ((W : Matrix ι ι ℂ) *ᵥ g) p')) =
      -(H g * (gaussQ k g p * conj (gaussQ k g p'))) := fun g => by
    have hqd : ∀ q : TensorPowerProfile ι k,
        gaussQ k (Matrix.diagonal u *ᵥ g) q = (∏ x, u x ^ q.1 x) * gaussQ k g q := fun q => by
      simp only [gaussQ, Matrix.mulVec_diagonal, mul_pow, Finset.prod_mul_distrib, mul_div_assoc]
    rw [hW, hH u hu g, hqd p, hqd p', map_mul]
    calc H g * ((∏ x, u x ^ p.1 x) * gaussQ k g p *
            (conj (∏ x, u x ^ p'.1 x) * conj (gaussQ k g p')))
        = ((∏ x, u x ^ p.1 x) * conj (∏ x, u x ^ p'.1 x)) *
            (H g * (gaussQ k g p * conj (gaussQ k g p'))) := by ring
      _ = -(H g * (gaussQ k g p * conj (gaussQ k g p'))) := by rw [hphase]; ring
  simp_rw [hfac, integral_neg] at key
  rw [gaussTs_apply]
  have h2 : (2 : ℂ) * ∫ g, H g * (gaussQ k g p * conj (gaussQ k g p')) ∂cgaussPi ι = 0 := by
    linear_combination -key
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Helper: `((a + b : ℝ) : ℂ) ≤ ((1 + a)(1 + b))` style polynomial integrability on the product
Gaussian measure. -/
theorem integrable_cgaussPi_prod_of_norm_le_poly {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {F : (ι₁ → ℂ) × (ι₂ → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F ((cgaussPi ι₁).prod (cgaussPi ι₂)))
    {C : ℝ} {m₁ m₂ : ℕ}
    (hb : ∀ g₁ g₂, ‖F (g₁, g₂)‖ ≤
      C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) :
    Integrable F ((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  have hcont1 : Continuous fun g₁ : ι₁ → ℂ => (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ :=
    (continuous_const.add (continuous_finsetSum _ fun x _ =>
      ((continuous_apply x).norm).pow 2)).pow m₁
  have hcont2 : Continuous fun g₂ : ι₂ → ℂ => (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂ :=
    (continuous_const.add (continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).norm).pow 2)).pow m₂
  have h1 : Integrable (fun g₁ : ι₁ → ℂ => (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁) (cgaussPi ι₁) :=
    integrable_cgaussPi_of_norm_le_poly (C := 1) (m := m₁) hcont1.aestronglyMeasurable fun g₁ => by
      have hp : 0 ≤ (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ :=
        pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
      rw [Real.norm_of_nonneg hp, one_mul]
  have h2 : Integrable (fun g₂ : ι₂ → ℂ => (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) (cgaussPi ι₂) :=
    integrable_cgaussPi_of_norm_le_poly (C := 1) (m := m₂) hcont2.aestronglyMeasurable fun g₂ => by
      have hp : 0 ≤ (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂ :=
        pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
      rw [Real.norm_of_nonneg hp, one_mul]
  refine ((h1.mul_prod h2).const_mul C).mono' hF (ae_of_all _ fun ⟨g₁, g₂⟩ => ?_)
  simpa only [mul_assoc] using hb g₁ g₂

/-- Polynomial integrability criterion for `GaussTs2Integrable`. -/
theorem gaussTs2Integrable_of_norm_le_poly {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hmeas : AEStronglyMeasurable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => F g.1 g.2)
      ((cgaussPi ι₁).prod (cgaussPi ι₂)))
    {C : ℝ} {m₁ m₂ : ℕ}
    (hb : ∀ g₁ g₂, ‖F g₁ g₂‖ ≤
      C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) :
    GaussTs2Integrable k₁ k₂ F := by
  intro p₁ p₁' p₂ p₂'
  have hcont : Continuous fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) := by
    have hc1 := continuous_gaussQ k₁ p₁
    have hc1' := Complex.continuous_conj.comp (continuous_gaussQ k₁ p₁')
    have hc2 := continuous_gaussQ k₂ p₂
    have hc2' := Complex.continuous_conj.comp (continuous_gaussQ k₂ p₂')
    exact ((hc1.comp continuous_fst).mul (hc1'.comp continuous_fst)).mul
      ((hc2.comp continuous_snd).mul (hc2'.comp continuous_snd))
  refine integrable_cgaussPi_prod_of_norm_le_poly (C := C) (m₁ := m₁ + 2 * k₁) (m₂ := m₂ + 2 * k₂)
    (hmeas.mul hcont.aestronglyMeasurable) fun g₁ g₂ => ?_
  have h1 : (0 : ℝ) ≤ 1 + ∑ x, ‖g₁ x‖ ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : (0 : ℝ) ≤ 1 + ∑ y, ‖g₂ y‖ ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq1 : ‖gaussQ k₁ g₁ p₁ * conj (gaussQ k₁ g₁ p₁')‖ ≤ (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ (2 * k₁) := by
    rw [norm_mul, Complex.norm_conj, two_mul, pow_add]
    exact mul_le_mul (norm_gaussQ_le k₁ g₁ p₁) (norm_gaussQ_le k₁ g₁ p₁') (norm_nonneg _)
      (pow_nonneg h1 _)
  have hq2 : ‖gaussQ k₂ g₂ p₂ * conj (gaussQ k₂ g₂ p₂')‖ ≤ (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ (2 * k₂) := by
    rw [norm_mul, Complex.norm_conj, two_mul, pow_add]
    exact mul_le_mul (norm_gaussQ_le k₂ g₂ p₂) (norm_gaussQ_le k₂ g₂ p₂') (norm_nonneg _)
      (pow_nonneg h2 _)
  calc ‖F g₁ g₂ * (gaussQ k₁ g₁ p₁ * conj (gaussQ k₁ g₁ p₁') *
          (gaussQ k₂ g₂ p₂ * conj (gaussQ k₂ g₂ p₂')))‖
      = ‖F g₁ g₂‖ * (‖gaussQ k₁ g₁ p₁ * conj (gaussQ k₁ g₁ p₁')‖ *
          ‖gaussQ k₂ g₂ p₂ * conj (gaussQ k₂ g₂ p₂')‖) := by rw [norm_mul, norm_mul]
    _ ≤ (C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) *
          ((1 + ∑ x, ‖g₁ x‖ ^ 2) ^ (2 * k₁) * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ (2 * k₂)) :=
        mul_le_mul (hb g₁ g₂) (mul_le_mul hq1 hq2 (norm_nonneg _) (pow_nonneg h1 _))
          (by positivity) ((norm_nonneg _).trans (hb g₁ g₂))
    _ = C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ (m₁ + 2 * k₁) * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ (m₂ + 2 * k₂) := by
        rw [pow_add, pow_add]; ring

theorem gaussTs2Integrable_congr {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ} (hF : GaussTs2Integrable k₁ k₂ F)
    (h : ∀ g₁ g₂, F g₁ g₂ = F' g₁ g₂) : GaussTs2Integrable k₁ k₂ F' := by
  have e : F = F' := funext fun g₁ => funext fun g₂ => h g₁ g₂
  subst e; exact hF

theorem gaussTs2Integrable_const {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ) (a : ℂ) :
    GaussTs2Integrable (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ fun _ _ => a :=
  gaussTs2Integrable_of_norm_le_poly aestronglyMeasurable_const (C := ‖a‖) (m₁ := 0) (m₂ := 0)
    fun _ _ => by simp

theorem gaussTs2Integrable_add {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => F g₁ g₂ + F' g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun' ((hF p₁ p₁' p₂ p₂').fun_add (hF' p₁ p₁' p₂ p₂')) fun _ =>
    by ring

theorem gaussTs2Integrable_sub {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => F g₁ g₂ - F' g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun' ((hF p₁ p₁' p₂ p₂').sub' (hF' p₁ p₁' p₂ p₂')) fun _ =>
    by ring

theorem gaussTs2Integrable_const_mul {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (a : ℂ) :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => a * F g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun' ((hF p₁ p₁' p₂ p₂').const_mul a) fun _ => by ring

theorem gaussTs2Integrable_sum {α ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} (s : Finset α) {F : α → (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : ∀ a ∈ s, GaussTs2Integrable k₁ k₂ (F a)) :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => ∑ a ∈ s, F a g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun'
    (integrable_finsetSum s fun a ha => hF a ha p₁ p₁' p₂ p₂') fun _ => by
      rw [Finset.sum_mul]

theorem gaussT2Integrable_smul_const {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (M : Matrix Z Z ℂ) :
    GaussT2Integrable k₁ k₂ fun g₁ g₂ => F g₁ g₂ • M := fun z z' =>
  gaussTs2Integrable_congr (gaussTs2Integrable_const_mul hF (M z z')) fun g₁ g₂ => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem gaussT2Integrable_sub {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {f f' : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f) (hf' : GaussT2Integrable k₁ k₂ f') :
    GaussT2Integrable k₁ k₂ fun g₁ g₂ => f g₁ g₂ - f' g₁ g₂ := fun z z' =>
  gaussTs2Integrable_sub (hf z z') (hf' z z')

theorem gaussTs2_one {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ) :
    gaussTs2 (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ (fun _ _ => 1) = 1 := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, one_mul, Matrix.one_apply, Prod.mk.injEq]
  have hi : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (integrable_gaussQ_mul_conj k₁ p₁ p₁').mul_prod (integrable_gaussQ_mul_conj k₂ p₂ p₂')
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul, integral_gaussQ_mul_conj k₂ p₂ p₂', integral_mul_const,
    integral_gaussQ_mul_conj k₁ p₁ p₁']
  by_cases h1 : p₁ = p₁' <;> by_cases h2 : p₂ = p₂' <;> simp [h1, h2]

theorem gaussTs2_left {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ)
    {F : (ι₁ → ℂ) → ℂ} (hF : GaussTsIntegrable k₁ F) :
    gaussTs2 (ι₂ := ι₂) k₁ k₂ (fun g₁ _ => F g₁) = gaussTs k₁ F ⊗ₖ 1 := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.kroneckerMap_apply, gaussTs_apply, Matrix.one_apply]
  have hi : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      (F g.1 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (hF p₁ p₁').mul_prod (integrable_gaussQ_mul_conj k₂ p₂ p₂')
  have heq : (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      F g.1 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
      fun g => (F g.1 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) := funext fun _ => by ring
  rw [heq, integral_prod _ hi]
  simp_rw [integral_const_mul, integral_gaussQ_mul_conj k₂ p₂ p₂', integral_mul_const]

theorem gaussTs2_right {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ)
    {G : (ι₂ → ℂ) → ℂ} (hG : GaussTsIntegrable k₂ G) :
    gaussTs2 (ι₁ := ι₁) k₁ k₂ (fun _ g₂ => G g₂) = 1 ⊗ₖ gaussTs k₂ G := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.kroneckerMap_apply, gaussTs_apply, Matrix.one_apply]
  have hi : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (G g.2 * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (integrable_gaussQ_mul_conj k₁ p₁ p₁').mul_prod (hG p₂ p₂')
  have heq : (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      G g.2 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
      fun g => (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (G g.2 * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) := funext fun _ => by ring
  rw [heq, integral_prod _ hi]
  simp_rw [integral_const_mul, integral_mul_const, integral_gaussQ_mul_conj k₁ p₁ p₁']

theorem gaussTs2_add {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => F g₁ g₂ + F' g₁ g₂) = gaussTs2 k₁ k₂ F + gaussTs2 k₁ k₂ F' := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.add_apply]
  rw [← integral_add (hF p₁ p₁' p₂ p₂') (hF' p₁ p₁' p₂ p₂')]
  congr 1; funext g; ring

theorem gaussTs2_sub {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => F g₁ g₂ - F' g₁ g₂) = gaussTs2 k₁ k₂ F - gaussTs2 k₁ k₂ F' := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.sub_apply]
  rw [← integral_sub (hF p₁ p₁' p₂ p₂') (hF' p₁ p₁' p₂ p₂')]
  congr 1; funext g; ring

theorem gaussTs2_const_mul {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (k₁ k₂ : ℕ) (a : ℂ) (F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => a * F g₁ g₂) = a • gaussTs2 k₁ k₂ F := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext g; ring

theorem gaussTs2_sum {α ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} (s : Finset α) {F : α → (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : ∀ a ∈ s, GaussTs2Integrable k₁ k₂ (F a)) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => ∑ a ∈ s, F a g₁ g₂) = ∑ a ∈ s, gaussTs2 k₁ k₂ (F a) := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.sum_apply]
  rw [← integral_finsetSum s fun a ha => hF a ha p₁ p₁' p₂ p₂']
  congr 1; funext g; rw [Finset.sum_mul]

theorem gaussTs2_isHermitian {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ} (hF : ∀ g₁ g₂, conj (F g₁ g₂) = F g₁ g₂) :
    (gaussTs2 k₁ k₂ F).IsHermitian := by
  show (gaussTs2 k₁ k₂ F)ᴴ = gaussTs2 k₁ k₂ F
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [Matrix.conjTranspose_apply, gaussTs2, Matrix.of_apply,
    star_eq_conj', ← integral_conj]
  congr 1; funext g
  simp only [map_mul, Complex.conj_conj, hF g.1 g.2]; ring

theorem gaussTs2_posSemidef_of_nonneg {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℝ}
    (hF : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F g₁ g₂ : ℂ))
    (hnn : ∀ g₁ g₂, 0 ≤ F g₁ g₂) :
    (gaussTs2 k₁ k₂ fun g₁ g₂ => (F g₁ g₂ : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gaussTs2_isHermitian fun g₁ g₂ => Complex.conj_ofReal _) fun ξ => ?_
  have hpt : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      (F g.1 g.2 : ℂ) * (conj (gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1) *
        gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1) =
      ∑ i : TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
        ∑ j : TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
          star (ξ i) * ξ j * ((F g.1 g.2 : ℂ) * (gaussQ k₁ g.1 i.1 * conj (gaussQ k₁ g.1 j.1) *
            (gaussQ k₂ g.2 i.2 * conj (gaussQ k₂ g.2 j.2)))) := by
    intro g
    have hamp : gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1 =
        ∑ i : TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
          conj (gaussQ k₁ g.1 i.1) * conj (gaussQ k₂ g.2 i.2) * ξ i := by
      simp only [gaussAmp_eq_sum', Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hamp, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_conj, star_eq_conj']; ring
  have hsum : star ξ ⬝ᵥ (gaussTs2 k₁ k₂ (fun g₁ g₂ => (F g₁ g₂ : ℂ)) *ᵥ ξ) =
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        (F g.1 g.2 : ℂ) * ((‖gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1‖ ^ 2 : ℝ) : ℂ)
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
    have hnorm : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        ((‖gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1‖ ^ 2 : ℝ) : ℂ) =
          conj (gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1) *
            gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1 := fun g => by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hnorm, hpt]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hF i.1 j.1 i.2 j.2).const_mul (star (ξ i) * ξ j)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hF i.1 j.1 i.2 j.2).const_mul (star (ξ i) * ξ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, gaussTs2, Matrix.of_apply]; ring
  rw [hsum]
  exact integral_nonneg_complex' fun g => by
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg (hnn g.1 g.2) (sq_nonneg _))

theorem gaussTs2_mono_real {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℝ}
    (hF : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F g₁ g₂ : ℂ))
    (hF' : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F' g₁ g₂ : ℂ))
    (hle : ∀ g₁ g₂, F g₁ g₂ ≤ F' g₁ g₂) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => (F g₁ g₂ : ℂ)) ≤
      gaussTs2 k₁ k₂ (fun g₁ g₂ => (F' g₁ g₂ : ℂ)) := by
  rw [Matrix.le_iff, ← gaussTs2_sub hF' hF]
  have hsub : (fun g₁ g₂ => (F' g₁ g₂ : ℂ) - (F g₁ g₂ : ℂ)) =
      fun g₁ g₂ => ((F' g₁ g₂ - F g₁ g₂ : ℝ) : ℂ) := by
    funext g₁ g₂; exact (Complex.ofReal_sub _ _).symm
  rw [hsub]
  exact gaussTs2_posSemidef_of_nonneg (gaussTs2Integrable_congr (gaussTs2Integrable_sub hF' hF)
    fun g₁ g₂ => (Complex.ofReal_sub _ _).symm) fun g₁ g₂ => sub_nonneg.mpr (hle g₁ g₂)

theorem gaussT2_conjTranspose {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} (f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ) :
    (gaussT2 k₁ k₂ f)ᴴ = gaussT2 k₁ k₂ fun g₁ g₂ => (f g₁ g₂)ᴴ := by
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [Matrix.conjTranspose_apply, gaussT2, gaussTs2, Matrix.of_apply,
    star_eq_conj', ← integral_conj]
  congr 1; funext g
  simp only [map_mul, Complex.conj_conj]; ring

theorem gaussT2_isHermitian {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : ∀ g₁ g₂, (f g₁ g₂).IsHermitian) : (gaussT2 k₁ k₂ f).IsHermitian := by
  show (gaussT2 k₁ k₂ f)ᴴ = gaussT2 k₁ k₂ f
  rw [gaussT2_conjTranspose]
  congr 1; funext g₁ g₂; exact (hf g₁ g₂).eq

theorem gaussT2_sub {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {f f' : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f) (hf' : GaussT2Integrable k₁ k₂ f') :
    gaussT2 k₁ k₂ (fun g₁ g₂ => f g₁ g₂ - f' g₁ g₂) = gaussT2 k₁ k₂ f - gaussT2 k₁ k₂ f' := by
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [gaussT2, Matrix.of_apply, Matrix.sub_apply]
  have hh := congrFun (congrFun (gaussTs2_sub (hf z z') (hf' z z')) (p₁, p₂)) (p₁', p₂')
  simpa only [gaussTs2, Matrix.of_apply, Matrix.sub_apply] using hh

theorem gaussBra2_mulVec_eq_slice {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) (z : Z) :
    (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) z =
      (gaussBra k₂ g₂ *ᵥ fun p : Z × TensorPowerProfile ι₂ k₂ =>
        gaussAmp k₁ (fun p₁ => ξ (p.1, p₁, p.2)) g₁) z := by
  rw [gaussBra_mulVec_apply, gaussAmp_eq_sum']
  simp only [Matrix.mulVec, dotProduct, gaussBra2, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, gaussAmp_eq_sum', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => by ring
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hz']
  · intro h; exact absurd (Finset.mem_univ z) h

theorem gaussBra2_conj_mul_mul_apply {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ) (M : Matrix Z Z ℂ)
    (i j : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) :
    (((gaussBra2 (Z := Z) k₁ k₂ g₁ g₂)ᴴ * M * gaussBra2 (Z := Z) k₁ k₂ g₁ g₂) :
      Matrix (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂)
             (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ) i j =
      M i.1 j.1 * (gaussQ k₁ g₁ i.2.1 * conj (gaussQ k₁ g₁ j.2.1) *
        (gaussQ k₂ g₂ i.2.2 * conj (gaussQ k₂ g₂ j.2.2))) := by
  let B : Matrix Z (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ :=
    gaussBra2 k₁ k₂ g₁ g₂
  have h1 : (Bᴴ * M * B) i j = ∑ z : Z, ∑ z' : Z, Bᴴ i z * M z z' * B z' j := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  change (Bᴴ * M * B) i j = _
  rw [h1, Finset.sum_eq_single i.1]
  · rw [Finset.sum_eq_single j.1]
    · simp only [B, Matrix.conjTranspose_apply, gaussBra2, Matrix.of_apply, ↓reduceIte,
        star_eq_conj', map_mul, Complex.conj_conj]; ring
    · intro z' _ hz'
      simp only [B, gaussBra2, Matrix.of_apply, if_neg hz', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    exact Finset.sum_eq_zero fun z' _ => by
      simp only [B, Matrix.conjTranspose_apply, gaussBra2, Matrix.of_apply, if_neg hz,
        star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gaussBra2_inner_expand {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ) (M : Matrix Z Z ℂ)
    (ξ η : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    star (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) ⬝ᵥ (M *ᵥ (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ η)) =
      ∑ i, ∑ j, star (ξ i) * η j * (M i.1 j.1 *
        (gaussQ k₁ g₁ i.2.1 * conj (gaussQ k₁ g₁ j.2.1) *
          (gaussQ k₂ g₂ i.2.2 * conj (gaussQ k₂ g₂ j.2.2)))) := by
  have h1 : star (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) ⬝ᵥ (M *ᵥ (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ η)) =
      star ξ ⬝ᵥ (((gaussBra2 k₁ k₂ g₁ g₂)ᴴ * M * gaussBra2 k₁ k₂ g₁ g₂) *ᵥ η) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gaussBra2_conj_mul_mul_apply]; ring

theorem integrable_gaussT2_integrand {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f)
    (ξ η : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) ⬝ᵥ (f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ η)))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  simp only [gaussBra2_inner_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2).const_mul (star (ξ i) * η j)

theorem gaussT2_inner {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f)
    (ξ η : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    star ξ ⬝ᵥ (gaussT2 k₁ k₂ f *ᵥ η) =
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) ⬝ᵥ (f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ η))
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  have hint : ∀ i j : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
      Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        star (ξ i) * η j * (f g.1 g.2 i.1 j.1 *
          (gaussQ k₁ g.1 i.2.1 * conj (gaussQ k₁ g.1 j.2.1) *
            (gaussQ k₂ g.2 i.2.2 * conj (gaussQ k₂ g.2 j.2.2)))))
        ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    fun i j => (hf i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2).const_mul (star (ξ i) * η j)
  simp only [gaussBra2_inner_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [integral_const_mul, gaussT2, gaussTs2, Matrix.of_apply]; ring

end LAppSignedLAAux

omit [Fintype Z] [DecidableEq Z] in
theorem gaussT2_smul_const (k₁ k₂ : ℕ) (F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ) (M : Matrix Z Z ℂ) :
    gaussT2 k₁ k₂ (fun g₁ g₂ => F g₁ g₂ • M) = M ⊗ₖ gaussTs2 k₁ k₂ F := by
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [gaussT2, gaussTs2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  ring

theorem integrable_normSq_gaussBra2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => ∑ z, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z‖ ^ 2)
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  have hpt : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      ∑ z, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z‖ ^ 2 =
        (star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) ⬝ᵥ
          ((1 : Matrix Z Z ℂ) *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ))).re := fun g => by
    rw [Matrix.one_mulVec, LAppSignedLAAux.re_star_dotProduct_self']
  simp_rw [hpt]
  have hf : GaussT2Integrable (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ (fun _ _ => (1 : Matrix Z Z ℂ)) :=
    fun z z' => LAppSignedLAAux.gaussTs2Integrable_const k₁ k₂ ((1 : Matrix Z Z ℂ) z z')
  exact LAppSignedLAAux.integrable_complex_re' (LAppSignedLAAux.integrable_gaussT2_integrand hf ξ ξ)

theorem integral_normSq_gaussBra2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ), ∑ z, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z‖ ^ 2
      ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) = ∑ i, ‖ξ i‖ ^ 2 := by
  have hpt : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      ∑ z, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z‖ ^ 2 =
        (star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) ⬝ᵥ
          ((1 : Matrix Z Z ℂ) *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ))).re := fun g => by
    rw [Matrix.one_mulVec, LAppSignedLAAux.re_star_dotProduct_self']
  have hf : GaussT2Integrable (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ (fun _ _ => (1 : Matrix Z Z ℂ)) :=
    fun z z' => LAppSignedLAAux.gaussTs2Integrable_const k₁ k₂ ((1 : Matrix Z Z ℂ) z z')
  have hT1 : gaussT2 (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ (fun _ _ => (1 : Matrix Z Z ℂ)) = 1 := by
    have h := gaussT2_smul_const (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ (fun _ _ => 1) (1 : Matrix Z Z ℂ)
    simp only [one_smul, LAppSignedLAAux.gaussTs2_one, Matrix.one_kronecker_one] at h
    exact h
  simp_rw [hpt]
  rw [LAppSignedLAAux.integral_complex_re' (LAppSignedLAAux.integrable_gaussT2_integrand hf ξ ξ),
    ← LAppSignedLAAux.gaussT2_inner hf ξ ξ, hT1, Matrix.one_mulVec,
    LAppSignedLAAux.re_star_dotProduct_self']

/-- Vector form of Kadison–Schwarz for `gaussT2`: `‖𝒯₂(f) ξ‖² ≤ ⟨ξ, 𝒯₂(f† f) ξ⟩`. -/
theorem norm_gaussT2_mulVec_sq_le {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f)
    (hff : GaussT2Integrable k₁ k₂ fun g₁ g₂ => (f g₁ g₂)ᴴ * f g₁ g₂)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    ∑ i, ‖(gaussT2 k₁ k₂ f *ᵥ ξ) i‖ ^ 2 ≤
      (star ξ ⬝ᵥ (gaussT2 k₁ k₂ (fun g₁ g₂ => (f g₁ g₂)ᴴ * f g₁ g₂) *ᵥ ξ)).re := by
  have hI1 := LAppSignedLAAux.integrable_gaussT2_integrand hf (gaussT2 k₁ k₂ f *ᵥ ξ) ξ
  have hI2 := LAppSignedLAAux.integrable_gaussT2_integrand hff ξ ξ
  have hA : ∑ i, ‖(gaussT2 k₁ k₂ f *ᵥ ξ) i‖ ^ 2 =
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        (star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ (gaussT2 k₁ k₂ f *ᵥ ξ)) ⬝ᵥ
          (f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ))).re
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
    rw [LAppSignedLAAux.integral_complex_re' hI1, ← LAppSignedLAAux.gaussT2_inner hf,
      LAppSignedLAAux.re_star_dotProduct_self']
  have hV : ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        ∑ z, ‖(f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ)) z‖ ^ 2
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) =
      (star ξ ⬝ᵥ (gaussT2 k₁ k₂ (fun g₁ g₂ => (f g₁ g₂)ᴴ * f g₁ g₂) *ᵥ ξ)).re := by
    rw [LAppSignedLAAux.gaussT2_inner hff, ← LAppSignedLAAux.integral_complex_re' hI2]
    congr 1; funext g
    exact LAppSignedLAAux.normSq_mulVec_eq' (f g.1 g.2) (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ)
  have hU := integral_normSq_gaussBra2 k₁ k₂ (gaussT2 k₁ k₂ f *ᵥ ξ)
  have hint1 := integrable_normSq_gaussBra2 k₁ k₂ (gaussT2 k₁ k₂ f *ᵥ ξ)
  have hint3 : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        ∑ z, ‖(f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ)) z‖ ^ 2)
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (LAppSignedLAAux.integrable_complex_re' hI2).congr (ae_of_all _ fun g =>
      (LAppSignedLAAux.normSq_mulVec_eq' (f g.1 g.2) (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ)).symm)
  have hle := integral_mono (LAppSignedLAAux.integrable_complex_re' hI1)
    ((hint1.fun_add hint3).div_const 2) fun g =>
      LAppSignedLAAux.re_star_dotProduct_le'
        (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ (gaussT2 k₁ k₂ f *ᵥ ξ))
        (f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ))
  rw [integral_div, integral_add hint1 hint3, hU, hV] at hle
  linarith [hA, hle]

/-- **Kadison–Schwarz for `gaussT2`** (E10, `[H22]` (5)): `𝒯₂(f)† 𝒯₂(f) ⪯ 𝒯₂(f† f)`. -/
theorem gaussT2_kadison {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f)
    (hff : GaussT2Integrable k₁ k₂ fun g₁ g₂ => (f g₁ g₂)ᴴ * f g₁ g₂) :
    (gaussT2 k₁ k₂ f)ᴴ * gaussT2 k₁ k₂ f ≤ gaussT2 k₁ k₂ fun g₁ g₂ => (f g₁ g₂)ᴴ * f g₁ g₂ := by
  rw [Matrix.le_iff]
  have hH : (gaussT2 k₁ k₂ (fun g₁ g₂ => (f g₁ g₂)ᴴ * f g₁ g₂) -
      (gaussT2 k₁ k₂ f)ᴴ * gaussT2 k₁ k₂ f).IsHermitian :=
    (LAppSignedLAAux.gaussT2_isHermitian fun g₁ g₂ =>
      Matrix.isHermitian_conjTranspose_mul_self (f g₁ g₂)).sub
      (Matrix.isHermitian_conjTranspose_mul_self _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun ξ => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hH.im_star_dotProduct_mulVec_self ξ).symm⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    LAppSignedLAAux.re_star_dotProduct_self']
  exact norm_gaussT2_mulVec_sq_le hf hff ξ

/-- **The two-Gaussian measure** `ν₂(dg₁, dg₂) = ‖(1 ⊗ ⟨q(g₁)| ⊗ ⟨q(g₂)|) ξ‖² d(μ₁ × μ₂)`.
Its ambient measurable space `(ι₁ → ℂ) × (ι₂ → ℂ)` is independent of `(k₁, k₂)`. -/
def gaussNu2 (k₁ k₂ : ℕ) (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    Measure ((ι₁ → ℂ) × (ι₂ → ℂ)) :=
  ((cgaussPi ι₁).prod (cgaussPi ι₂)).withDensity fun g =>
    ENNReal.ofReal (∑ z, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z‖ ^ 2)

instance isFiniteMeasure_gaussNu2 (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    IsFiniteMeasure (gaussNu2 k₁ k₂ ξ) :=
  isFiniteMeasure_withDensity_ofReal (integrable_normSq_gaussBra2 k₁ k₂ ξ).2

theorem gaussNu2_real_univ (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    (gaussNu2 k₁ k₂ ξ).real Set.univ = ∑ i, ‖ξ i‖ ^ 2 := by
  rw [measureReal_def, gaussNu2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_normSq_gaussBra2 k₁ k₂ ξ)
      (ae_of_all _ fun g => Finset.sum_nonneg fun _ _ => by positivity),
    integral_normSq_gaussBra2, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)]

theorem integral_gaussNu2_eq_inner (k₁ k₂ : ℕ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ)
    {F : (ι₁ → ℂ) × (ι₂ → ℂ) → ℝ} (hF : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F (g₁, g₂) : ℂ)) :
    ∫ g, F g ∂gaussNu2 k₁ k₂ ξ =
      (star ξ ⬝ᵥ
        (((1 : Matrix Z Z ℂ) ⊗ₖ gaussTs2 k₁ k₂ (fun g₁ g₂ => (F (g₁, g₂) : ℂ))) *ᵥ ξ)).re := by
  have hmeas : Measurable fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      ENNReal.ofReal (∑ z, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z‖ ^ 2) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun z _ => ?_)
    have hcont : Continuous fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) z := by
      simp only [Matrix.mulVec, dotProduct, gaussBra2, Matrix.of_apply]
      refine continuous_finsetSum _ fun i _ => ?_
      by_cases hz : z = i.1
      · simp only [hz, ↓reduceIte]
        have h1 : Continuous fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => conj (gaussQ k₁ g.1 i.2.1) :=
          (Complex.continuous_conj.comp (continuous_gaussQ k₁ i.2.1)).comp continuous_fst
        have h2 : Continuous fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => conj (gaussQ k₂ g.2 i.2.2) :=
          (Complex.continuous_conj.comp (continuous_gaussQ k₂ i.2.2)).comp continuous_snd
        exact (h1.mul h2).mul continuous_const
      · simp [hz]; exact continuous_const
    exact hcont.measurable.norm.pow_const 2
  have hint := LAppSignedLAAux.gaussT2Integrable_smul_const hF (1 : Matrix Z Z ℂ)
  have hint_g := LAppSignedLAAux.integrable_gaussT2_integrand hint ξ ξ
  rw [gaussNu2, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← gaussT2_smul_const k₁ k₂ (fun g₁ g₂ => (F (g₁, g₂) : ℂ)) (1 : Matrix Z Z ℂ),
    LAppSignedLAAux.gaussT2_inner hint ξ ξ, ← LAppSignedLAAux.integral_complex_re' hint_g]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_eq_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.re_ofReal_mul,
    LAppSignedLAAux.re_star_dotProduct_self']
  exact mul_comm _ _

theorem gaussTs2Integrable_of_norm_le (k₁ k₂ : ℕ) {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hmeas : AEStronglyMeasurable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => F g.1 g.2)
      ((cgaussPi ι₁).prod (cgaussPi ι₂)))
    {M : ℝ} (hM : ∀ g₁ g₂, ‖F g₁ g₂‖ ≤ M) :
    GaussTs2Integrable k₁ k₂ F :=
  LAppSignedLAAux.gaussTs2Integrable_of_norm_le_poly hmeas (C := M) (m₁ := 0) (m₂ := 0)
    fun g₁ g₂ => by simpa using hM g₁ g₂

theorem gaussT2Integrable_gaussDiff (k₁ k₂ : ℕ) :
    GaussT2Integrable k₁ k₂ (fun g₁ g₂ : c × c → ℂ => gaussDiff g₁ g₂) := by
  intro z z'
  have hcont : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => gaussDiff g.1 g.2 z z' := by
    simp only [gaussDiff, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply,
      gaussD_apply]
    fun_prop
  refine LAppSignedLAAux.gaussTs2Integrable_of_norm_le_poly hcont.aestronglyMeasurable
    (C := (Fintype.card c : ℝ)⁻¹) (m₁ := 1) (m₂ := 1) fun g₁ g₂ => ?_
  have h1 : 0 ≤ gaussNormSq g₁ := gaussNormSq_nonneg g₁
  have h2 : 0 ≤ gaussNormSq g₂ := gaussNormSq_nonneg g₂
  calc ‖gaussDiff g₁ g₂ z z'‖
      ≤ ‖gaussDiff g₁ g₂‖ := LAppSignedLAAux.norm_entry_le' _ _ _
    _ ≤ (Fintype.card c : ℝ)⁻¹ * (gaussNormSq g₁ + gaussNormSq g₂) := norm_gaussDiff_le g₁ g₂
    _ ≤ (Fintype.card c : ℝ)⁻¹ * ((1 + gaussNormSq g₁) * (1 + gaussNormSq g₂)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card c : ℝ)⁻¹ * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ 1 * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ 1 := by
        simp only [gaussNormSq, pow_one]; ring

theorem gaussT2Integrable_gaussDiff_sq (k₁ k₂ : ℕ) :
    GaussT2Integrable k₁ k₂ (fun g₁ g₂ : c × c → ℂ => (gaussDiff g₁ g₂)ᴴ * gaussDiff g₁ g₂) := by
  intro z z'
  have hcont : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) =>
      ((gaussDiff g.1 g.2)ᴴ * gaussDiff g.1 g.2) z z' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gaussDiff, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply, gaussD_apply]
    fun_prop
  refine LAppSignedLAAux.gaussTs2Integrable_of_norm_le_poly hcont.aestronglyMeasurable
    (C := (Fintype.card c : ℝ)⁻¹ ^ 2) (m₁ := 2) (m₂ := 2) fun g₁ g₂ => ?_
  have h1 : 0 ≤ gaussNormSq g₁ := gaussNormSq_nonneg g₁
  have h2 : 0 ≤ gaussNormSq g₂ := gaussNormSq_nonneg g₂
  have hnorm : ‖gaussDiff g₁ g₂‖ ≤
      (Fintype.card c : ℝ)⁻¹ * (1 + gaussNormSq g₁) * (1 + gaussNormSq g₂) :=
    (norm_gaussDiff_le g₁ g₂).trans (by
      have hc : (0 : ℝ) ≤ (Fintype.card c : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have h12 : gaussNormSq g₁ + gaussNormSq g₂ ≤ (1 + gaussNormSq g₁) * (1 + gaussNormSq g₂) := by
        nlinarith [mul_nonneg h1 h2]
      calc (Fintype.card c : ℝ)⁻¹ * (gaussNormSq g₁ + gaussNormSq g₂)
          ≤ (Fintype.card c : ℝ)⁻¹ * ((1 + gaussNormSq g₁) * (1 + gaussNormSq g₂)) :=
            mul_le_mul_of_nonneg_left h12 hc
        _ = _ := by ring)
  calc ‖((gaussDiff g₁ g₂)ᴴ * gaussDiff g₁ g₂) z z'‖
      ≤ ‖(gaussDiff g₁ g₂)ᴴ * gaussDiff g₁ g₂‖ := LAppSignedLAAux.norm_entry_le' _ _ _
    _ ≤ ‖(gaussDiff g₁ g₂)ᴴ‖ * ‖gaussDiff g₁ g₂‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖gaussDiff g₁ g₂‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
    _ ≤ ((Fintype.card c : ℝ)⁻¹ * (1 + gaussNormSq g₁) * (1 + gaussNormSq g₂)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (Fintype.card c : ℝ)⁻¹ ^ 2 * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ 2 * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ 2 := by
        simp only [gaussNormSq]; ring

theorem gaussTs2Integrable_norm_gaussDiff_sq (k₁ k₂ : ℕ) :
    GaussTs2Integrable k₁ k₂
      (fun g₁ g₂ : c × c → ℂ => ((‖gaussDiff g₁ g₂‖ ^ 2 : ℝ) : ℂ)) := by
  have hcont : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) =>
      ((‖gaussDiff g.1 g.2‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_gaussDiff_norm.pow 2)
  refine LAppSignedLAAux.gaussTs2Integrable_of_norm_le_poly hcont.aestronglyMeasurable
    (C := (Fintype.card c : ℝ)⁻¹ ^ 2) (m₁ := 2) (m₂ := 2) fun g₁ g₂ => ?_
  have h1 : 0 ≤ gaussNormSq g₁ := gaussNormSq_nonneg g₁
  have h2 : 0 ≤ gaussNormSq g₂ := gaussNormSq_nonneg g₂
  have hnorm : ‖gaussDiff g₁ g₂‖ ≤
      (Fintype.card c : ℝ)⁻¹ * (1 + gaussNormSq g₁) * (1 + gaussNormSq g₂) :=
    (norm_gaussDiff_le g₁ g₂).trans (by
      have hc : (0 : ℝ) ≤ (Fintype.card c : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have h12 : gaussNormSq g₁ + gaussNormSq g₂ ≤ (1 + gaussNormSq g₁) * (1 + gaussNormSq g₂) := by
        nlinarith [mul_nonneg h1 h2]
      calc (Fintype.card c : ℝ)⁻¹ * (gaussNormSq g₁ + gaussNormSq g₂)
          ≤ (Fintype.card c : ℝ)⁻¹ * ((1 + gaussNormSq g₁) * (1 + gaussNormSq g₂)) :=
            mul_le_mul_of_nonneg_left h12 hc
        _ = _ := by ring)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖gaussDiff g₁ g₂‖ ^ 2
      ≤ ((Fintype.card c : ℝ)⁻¹ * (1 + gaussNormSq g₁) * (1 + gaussNormSq g₂)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (Fintype.card c : ℝ)⁻¹ ^ 2 * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ 2 * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ 2 := by
        simp only [gaussNormSq]; ring

/-- The joint count-sector component `(1 ⊗ P_{K₁}^{(w)} ⊗ P_{K₂}^{(w)}) ξ`. -/
def sectorVec2 (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂)) *ᵥ ξ

/-- The joint count-sector weight `‖(1 ⊗ P_{K₁}^{(w)} ⊗ P_{K₂}^{(w)}) ξ‖²`. -/
def countWeight2 (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) : ℝ :=
  ∑ i, ‖sectorVec2 k₁ k₂ w K₁ K₂ ξ i‖ ^ 2

theorem countWeight2_eq_inner (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1) (K₁ K₂ : ℕ)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    (countWeight2 k₁ k₂ w K₁ K₂ ξ : ℂ) =
      star ξ ⬝ᵥ (((1 : Matrix Z Z ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂)) *ᵥ ξ) := by
  let P : Matrix (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂)
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) ℂ :=
    (1 : Matrix Z Z ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂)
  have hPh : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (countProj_isHermitian k₁ hw K₁).eq, (countProj_isHermitian k₂ hw K₂).eq]
  have hP2 : P * P = P := by
    dsimp [P]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      countProj_mul_countProj k₁ hw K₁ K₁, countProj_mul_countProj k₂ hw K₂ K₂,
      if_pos rfl, if_pos rfl]
  have h1 : (countWeight2 k₁ k₂ w K₁ K₂ ξ : ℂ) = star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ) := by
    simp only [countWeight2, sectorVec2, dotProduct, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPh, hP2]

theorem sum_countWeight2 (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (ξ : Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ) :
    ∑ p ∈ Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1), countWeight2 k₁ k₂ w p.1 p.2 ξ =
      ∑ i, ‖ξ i‖ ^ 2 := by
  have hsum : ∑ p ∈ Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1),
      (1 : Matrix Z Z ℂ) ⊗ₖ (countProj k₁ w p.1 ⊗ₖ countProj k₂ w p.2) = 1 := by
    ext ⟨z, q₁, q₂⟩ ⟨z', q₁', q₂'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Matrix.sum_apply, sum_countProj k₂ w,
      ← Finset.sum_mul, ← Matrix.sum_apply, sum_countProj k₁ w]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hc : ((∑ p ∈ Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1),
        countWeight2 k₁ k₂ w p.1 p.2 ξ : ℝ) : ℂ) = ((∑ i, ‖ξ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [countWeight2_eq_inner k₁ k₂ hw _ _ ξ]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', Pi.star_apply, LAppSignedLAAux.star_eq_conj']
  exact Complex.ofReal_injective hc

end TwoGauss

/-! ### Sector gamma tails, `eq_signed`, and `eq_signed_sq_tail` (`[H22]`) -/

section EqSigned

variable {c : Type*} [Fintype c] [DecidableEq c]

namespace LAppSignedLAAux

/-- Helper: `gaussTs2` preserves equivariance under simultaneous unitary rotations on both legs. -/
theorem gaussTs2_comp_unitary {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F)
    (W₁ : Matrix.unitaryGroup ι₁ ℂ) (W₂ : Matrix.unitaryGroup ι₂ ℂ) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g₁) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g₂)) =
      ((ICO.MHSymmetric.occupationRotation W₁ k₁)ᴴ ⊗ₖ
          (ICO.MHSymmetric.occupationRotation W₂ k₂)ᴴ) *
        gaussTs2 k₁ k₂ F *
        (ICO.MHSymmetric.occupationRotation W₁ k₁ ⊗ₖ
          ICO.MHSymmetric.occupationRotation W₂ k₂) := by
  let U₁ := ICO.MHSymmetric.occupationRotation W₁ k₁
  let U₂ := ICO.MHSymmetric.occupationRotation W₂ k₂
  have hq₁ : ∀ g₁ : ι₁ → ℂ, gaussQ k₁ g₁ = U₁ᴴ *ᵥ gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g₁) :=
    fun g₁ => by
      rw [gaussQ_mulVec_unitary, Matrix.mulVec_mulVec, ICO.MHSymmetric.occupationRotation_gram,
        Matrix.one_mulVec]
  have hq₂ : ∀ g₂ : ι₂ → ℂ, gaussQ k₂ g₂ = U₂ᴴ *ᵥ gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g₂) :=
    fun g₂ => by
      rw [gaussQ_mulVec_unitary, Matrix.mulVec_mulVec, ICO.MHSymmetric.occupationRotation_gram,
        Matrix.one_mulVec]
  have hmp : MeasurePreserving
      (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1, (W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (measurePreserving_cgaussPi_mulVec W₁).prod (measurePreserving_cgaussPi_mulVec W₂)
  have hemb : MeasurableEmbedding
      (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1, (W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2)) :=
    (measurableEmbedding_mulVec' W₁).prodMap (measurableEmbedding_mulVec' W₂)
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  rw [gaussTs2, Matrix.of_apply]
  have hpt : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
          (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
            (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) =
        ∑ q₁, ∑ q₁', ∑ q₂, ∑ q₂',
          U₁ᴴ p₁ q₁ * U₂ᴴ p₂ q₂ * (U₁ q₁' p₁' * U₂ q₂' p₂') *
            (F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
              (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁ *
                conj (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁') *
                (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂ *
                  conj (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂')))) := by
    intro g
    rw [hq₁ g.1, hq₂ g.2]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
      star_eq_conj', Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ x, ∑ x_1, ∑ i, ∑ x_2,
            F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
              (conj (U₁ i p₁) * gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) i *
                (U₁ x_2 p₁' * conj (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) x_2)) *
                (conj (U₂ x_1 p₂) * gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) x_1 *
                  (U₂ x p₂' * conj (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) x)))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ x_1, ∑ x_2, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ x_2, ∑ x_1, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ x_2, ∑ x_1, _ := Finset.sum_comm
      _ = ∑ i, ∑ x_2, ∑ x, ∑ x_1, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ x_2, ∑ x_1, ∑ x, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hint_c : ∀ q₁ q₁' q₂ q₂',
      Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        U₁ᴴ p₁ q₁ * U₂ᴴ p₂ q₂ * (U₁ q₁' p₁' * U₂ q₂' p₂') *
          (F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
            (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁ *
              conj (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁') *
              (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂ *
                conj (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂')))))
        ((cgaussPi ι₁).prod (cgaussPi ι₂)) := fun q₁ q₁' q₂ q₂' =>
    ((hmp.integrable_comp_emb hemb).mpr (hF q₁ q₁' q₂ q₂')).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₁' _ =>
    integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₂' _ => hint_c q₁ q₁' q₂ q₂']
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul,
    gaussTs2, Matrix.of_apply]
  have hchg : ∀ q₁ q₁' q₂ q₂',
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
          (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁ *
            conj (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁') *
            (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂ *
              conj (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂')))
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) =
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        F g.1 g.2 * (gaussQ k₁ g.1 q₁ * conj (gaussQ k₁ g.1 q₁') *
          (gaussQ k₂ g.2 q₂ * conj (gaussQ k₂ g.2 q₂')))
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := fun q₁ q₁' q₂ q₂' =>
    hmp.integral_comp hemb fun g =>
      F g.1 g.2 * (gaussQ k₁ g.1 q₁ * conj (gaussQ k₁ g.1 q₁') *
        (gaussQ k₂ g.2 q₂ * conj (gaussQ k₂ g.2 q₂')))
  calc ∑ q₁, ∫ g, ∑ q₁', ∑ q₂, ∑ q₂', _ ∂((cgaussPi ι₁).prod (cgaussPi ι₂))
      = ∑ q₁, ∑ q₁', ∑ q₂, ∑ q₂',
          U₁ᴴ p₁ q₁ * U₂ᴴ p₂ q₂ * (U₁ q₁' p₁' * U₂ q₂' p₂') *
            ∫ g, F g.1 g.2 * (gaussQ k₁ g.1 q₁ * conj (gaussQ k₁ g.1 q₁') *
              (gaussQ k₂ g.2 q₂ * conj (gaussQ k₂ g.2 q₂')))
              ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [integral_finsetSum _ fun q₁' _ =>
          integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₂' _ =>
            hint_c q₁ q₁' q₂ q₂']
        refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [integral_finsetSum _ fun q₂ _ =>
          integrable_finsetSum _ fun q₂' _ => hint_c q₁ q₁' q₂ q₂']
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [integral_finsetSum _ fun q₂' _ => hint_c q₁ q₁' q₂ q₂']
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [integral_const_mul, hchg]
    _ = ∑ q₁', ∑ q₂', ∑ q₁, ∑ q₂,
          U₁ᴴ p₁ q₁ * U₂ᴴ p₂ q₂ *
            (∫ g, F g.1 g.2 * (gaussQ k₁ g.1 q₁ * conj (gaussQ k₁ g.1 q₁') *
              (gaussQ k₂ g.2 q₂ * conj (gaussQ k₂ g.2 q₂')))
              ∂((cgaussPi ι₁).prod (cgaussPi ι₂))) *
            (U₁ q₁' p₁' * U₂ q₂' p₂') := by
        trans ∑ q₁, ∑ q₁', ∑ q₂', ∑ q₂,
          U₁ᴴ p₁ q₁ * U₂ᴴ p₂ q₂ * (U₁ q₁' p₁' * U₂ q₂' p₂') *
            ∫ g, F g.1 g.2 * (gaussQ k₁ g.1 q₁ * conj (gaussQ k₁ g.1 q₁') *
              (gaussQ k₂ g.2 q₂ * conj (gaussQ k₂ g.2 q₂')))
              ∂((cgaussPi ι₁).prod (cgaussPi ι₂))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring

private theorem gaussTs2Integrable_comp_unitary {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ} (hF : GaussTs2Integrable k₁ k₂ F)
    (W₁ : Matrix.unitaryGroup ι₁ ℂ) (W₂ : Matrix.unitaryGroup ι₂ ℂ) :
    GaussTs2Integrable k₁ k₂
      (fun g₁ g₂ => F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g₁) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g₂)) := by
  let U₁ := ICO.MHSymmetric.occupationRotation W₁ k₁
  let U₂ := ICO.MHSymmetric.occupationRotation W₂ k₂
  have hq₁ : ∀ g₁ : ι₁ → ℂ, gaussQ k₁ g₁ = U₁ᴴ *ᵥ gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g₁) :=
    fun g₁ => by
      rw [gaussQ_mulVec_unitary, Matrix.mulVec_mulVec, ICO.MHSymmetric.occupationRotation_gram,
        Matrix.one_mulVec]
  have hq₂ : ∀ g₂ : ι₂ → ℂ, gaussQ k₂ g₂ = U₂ᴴ *ᵥ gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g₂) :=
    fun g₂ => by
      rw [gaussQ_mulVec_unitary, Matrix.mulVec_mulVec, ICO.MHSymmetric.occupationRotation_gram,
        Matrix.one_mulVec]
  have hmp : MeasurePreserving
      (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1, (W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (measurePreserving_cgaussPi_mulVec W₁).prod (measurePreserving_cgaussPi_mulVec W₂)
  have hemb : MeasurableEmbedding
      (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1, (W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2)) :=
    (measurableEmbedding_mulVec' W₁).prodMap (measurableEmbedding_mulVec' W₂)
  intro p₁ p₁' p₂ p₂'
  have hpt : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
          (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
            (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) =
        ∑ q₁, ∑ q₁', ∑ q₂, ∑ q₂',
          U₁ᴴ p₁ q₁ * conj (U₁ᴴ p₁' q₁') * (U₂ᴴ p₂ q₂ * conj (U₂ᴴ p₂' q₂')) *
            (F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
              (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁ *
                conj (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) q₁') *
                (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂ *
                  conj (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) q₂')))) := fun g => by
    rw [hq₁ g.1, hq₂ g.2]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ x, ∑ x_1, ∑ i, ∑ x_2,
            F ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) *
              (U₁ᴴ p₁ i * gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) i *
                (conj (U₁ᴴ p₁' x_2) * conj (gaussQ k₁ ((W₁ : Matrix ι₁ ι₁ ℂ) *ᵥ g.1) x_2)) *
                (U₂ᴴ p₂ x_1 * gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) x_1 *
                  (conj (U₂ᴴ p₂' x) * conj (gaussQ k₂ ((W₂ : Matrix ι₂ ι₂ ℂ) *ᵥ g.2) x)))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ x_1, ∑ x_2, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ x_2, ∑ x_1, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ x_2, ∑ x_1, _ := Finset.sum_comm
      _ = ∑ i, ∑ x_2, ∑ x, ∑ x_1, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ x_2, ∑ x_1, ∑ x, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hpt]
  exact integrable_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₁' _ =>
    integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₂' _ =>
      ((hmp.integrable_comp_emb hemb).mpr (hF q₁ q₁' q₂ q₂')).const_mul _

private theorem gaussTs2_diag_of_phase {c : Type*} [Fintype c] [DecidableEq c]
    (k₁ k₂ : ℕ) {F : ℝ → ℝ → ℂ} (i₀ : c)
    (hGint : GaussTs2Integrable k₁ k₂
      fun g₁ g₂ : c × c → ℂ => F (∑ α, ‖g₁ (i₀, α)‖ ^ 2) (∑ α, ‖g₂ (i₀, α)‖ ^ 2)) :
    let G : (c × c → ℂ) → (c × c → ℂ) → ℂ :=
      fun g₁ g₂ => F (∑ α, ‖g₁ (i₀, α)‖ ^ 2) (∑ α, ‖g₂ (i₀, α)‖ ^ 2)
    gaussTs2 k₁ k₂ G = Matrix.diagonal (fun p => gaussTs2 k₁ k₂ G p p) := by
  intro G
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  rw [Matrix.diagonal_apply]
  by_cases h1 : p₁ = p₁'
  · by_cases h2 : p₂ = p₂'
    · subst h1; subst h2; simp
    · rw [if_neg (fun he => h2 (congrArg Prod.snd he)), gaussTs2, Matrix.of_apply]
      have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
          G g.1 g.2 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
            (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
          fun g => (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
            (G g.1 g.2 * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) :=
        funext fun _ => by ring
      rw [heq, integral_prod _ (by simpa only [← heq] using hGint p₁ p₁' p₂ p₂')]
      refine integral_eq_zero_of_ae (ae_of_all _ fun g₁ => ?_)
      dsimp only
      rw [integral_const_mul]
      have h0 : gaussTs k₂ (fun g₂ => G g₁ g₂) p₂ p₂' = 0 :=
        LAppSignedLAAux.gaussTs_apply_eq_zero_of_phase' k₂ (fun u hu g₂ => by
          dsimp [G]; congr 1; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Matrix.mulVec_diagonal, norm_mul,
            LAppSignedLAAux.norm_eq_one_of_mul_star' (hu (i₀, α)), one_mul]) h2
      rw [gaussTs_apply] at h0; rw [h0, mul_zero]; rfl
  · rw [if_neg (fun he => h1 (congrArg Prod.fst he)), gaussTs2, Matrix.of_apply]
    have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        G g.1 g.2 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
          (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
        fun g => (G g.1 g.2 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
          (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) :=
      funext fun _ => by ring
    rw [heq, integral_prod_symm _ (by simpa only [← heq] using hGint p₁ p₁' p₂ p₂')]
    refine integral_eq_zero_of_ae (ae_of_all _ fun g₂ => ?_)
    dsimp only
    rw [integral_mul_const]
    have h0 : gaussTs k₁ (fun g₁ => G g₁ g₂) p₁ p₁' = 0 :=
      LAppSignedLAAux.gaussTs_apply_eq_zero_of_phase' k₁ (fun u hu g₁ => by
        dsimp [G]; congr 1; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Matrix.mulVec_diagonal, norm_mul,
          LAppSignedLAAux.norm_eq_one_of_mul_star' (hu (i₀, α)), one_mul]) h1
    rw [gaussTs_apply] at h0; rw [h0, zero_mul]; rfl

private theorem commute_kron_conj_diag {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (U₁ : Matrix n₁ n₁ ℂ) (U₂ : Matrix n₂ n₂ ℂ)
    (h₁ : U₁ᴴ * U₁ = 1) (h₂ : U₂ᴴ * U₂ = 1)
    (d₁ : n₁ → ℂ) (d₂ : n₂ → ℂ) (D : n₁ × n₂ → ℂ) :
    (U₁ * Matrix.diagonal d₁ * U₁ᴴ) ⊗ₖ (U₂ * Matrix.diagonal d₂ * U₂ᴴ) *
      ((U₁ ⊗ₖ U₂) * Matrix.diagonal D * (U₁ ⊗ₖ U₂)ᴴ) =
    ((U₁ ⊗ₖ U₂) * Matrix.diagonal D * (U₁ ⊗ₖ U₂)ᴴ) *
      ((U₁ * Matrix.diagonal d₁ * U₁ᴴ) ⊗ₖ (U₂ * Matrix.diagonal d₂ * U₂ᴴ)) := by
  have hkron : (U₁ * Matrix.diagonal d₁ * U₁ᴴ) ⊗ₖ (U₂ * Matrix.diagonal d₂ * U₂ᴴ) =
      (U₁ ⊗ₖ U₂) * (Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂) * (U₁ ⊗ₖ U₂)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hDkron : Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂ =
      Matrix.diagonal (fun p : n₁ × n₂ => d₁ p.1 * d₂ p.2) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
  have hUgram : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.one_kronecker_one]
  rw [hkron, hDkron]
  exact conj_diagonal_commute' (U₁ ⊗ₖ U₂) hUgram _ D

set_option maxHeartbeats 800000 in
/-- `countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂` commutes with `gaussTs2` of any bounded measurable
function of `(gaussDirVar w g₁, gaussDirVar w g₂)`. -/
theorem commute_kron_countProj_gaussTs2 {c : Type*} [Fintype c] [DecidableEq c]
    (k₁ k₂ : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1) {F : ℝ → ℝ → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ fun g₁ g₂ : c × c → ℂ => F (gaussDirVar w g₁) (gaussDirVar w g₂))
    (K₁ K₂ : ℕ) :
    Commute (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂)
      (gaussTs2 k₁ k₂ fun g₁ g₂ : c × c → ℂ => F (gaussDirVar w g₁) (gaussDirVar w g₂)) := by
  obtain ⟨i₀⟩ := nonempty_of_unit' hw
  obtain ⟨V, hV⟩ := exists_unitary_col hw i₀
  let W : Matrix.unitaryGroup (c × c) ℂ := legUnitary V
  let G : (c × c → ℂ) → (c × c → ℂ) → ℂ :=
    fun g₁ g₂ => F (∑ α, ‖g₁ (i₀, α)‖ ^ 2) (∑ α, ‖g₂ (i₀, α)‖ ^ 2)
  have hGeq : G = fun g₁ g₂ =>
      F (gaussDirVar w ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g₁))
        (gaussDirVar w ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g₂)) :=
    funext fun g₁ => funext fun g₂ => by
      dsimp only [G]
      rw [gaussDirVar_legUnitary_mulVec' V i₀ hV g₁, gaussDirVar_legUnitary_mulVec' V i₀ hV g₂]
  have hGint : GaussTs2Integrable k₁ k₂ G := by
    rw [hGeq]; exact gaussTs2Integrable_comp_unitary hF W W
  have hGF : (fun g₁ g₂ : c × c → ℂ => F (gaussDirVar w g₁) (gaussDirVar w g₂)) =
      fun g₁ g₂ => G ((star W : Matrix.unitaryGroup (c × c) ℂ) *ᵥ g₁)
        ((star W : Matrix.unitaryGroup (c × c) ℂ) *ᵥ g₂) := by
    funext g₁ g₂
    rw [hGeq]
    dsimp only
    have hinv : ∀ g : c × c → ℂ, (W : Matrix (c × c) (c × c) ℂ) *ᵥ
        (((star W : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) *ᵥ g) = g := by
      intro g; rw [Matrix.mulVec_mulVec]
      change ((W : Matrix (c × c) (c × c) ℂ) * star (W : Matrix (c × c) (c × c) ℂ)) *ᵥ g = g
      rw [Unitary.mul_star_self_of_mem W.2, Matrix.one_mulVec]
    rw [hinv g₁, hinv g₂]
  have hGdiag : gaussTs2 k₁ k₂ G = Matrix.diagonal (fun p => gaussTs2 k₁ k₂ G p p) :=
    gaussTs2_diag_of_phase k₁ k₂ i₀ hGint
  change (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂) *
      gaussTs2 k₁ k₂ (fun g₁ g₂ => F (gaussDirVar w g₁) (gaussDirVar w g₂)) =
    gaussTs2 k₁ k₂ (fun g₁ g₂ => F (gaussDirVar w g₁) (gaussDirVar w g₂)) *
      (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂)
  rw [hGF, gaussTs2_comp_unitary hGint (star W) (star W),
    occupationRotation_star', occupationRotation_star',
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    ← Matrix.conjTranspose_kronecker, hGdiag,
    countProj_eq_conj k₁ V i₀ hV K₁, countProj_eq_conj k₂ V i₀ hV K₂]
  exact commute_kron_conj_diag
    (ICO.MHSymmetric.occupationRotation W k₁) (ICO.MHSymmetric.occupationRotation W k₂)
    (ICO.MHSymmetric.occupationRotation_gram W k₁) (ICO.MHSymmetric.occupationRotation_gram W k₂)
    _ _ _

/-- Elementary series bound used in `eq_signed_sq_tail` and `signedBellSum_sq_le_of_tails`:
for `u₀ ≥ 1` and `h ≥ 1`, `∑' j : ℕ, (u₀ + j + 1)² * exp(-((u₀ + j) * h)) ≤ 96 * exp(-(u₀ * h / 2))`. -/
theorem tsum_sq_mul_exp_le {u₀ h : ℝ} (hu₀ : 1 ≤ u₀) (hh : 1 ≤ h) :
    ∑' j : ℕ, (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h)) ≤
      96 * Real.exp (-(u₀ * h / 2)) := by
  have hr0 : 0 ≤ Real.exp (-(h / 2)) := (Real.exp_pos _).le
  have hr_le : Real.exp (-(h / 2)) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (h / 2) := by
      linarith [Real.add_one_le_exp (h / 2)]
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp (h / 2) := Real.exp_pos _
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  have hr1 : Real.exp (-(h / 2)) < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have hgeom : HasSum (fun j : ℕ => 32 * Real.exp (-(u₀ * h / 2)) * Real.exp (-(h / 2)) ^ j)
      (32 * Real.exp (-(u₀ * h / 2)) * (1 - Real.exp (-(h / 2)))⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hterm : ∀ j : ℕ,
      (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h)) ≤
        32 * Real.exp (-(u₀ * h / 2)) * Real.exp (-(h / 2)) ^ j := by
    intro j
    set t : ℝ := u₀ + (j : ℝ)
    have ht : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx : 0 ≤ t * h / 2 := by positivity
    have hsq_exp : (t * h / 2) ^ 2 / 2 ≤ Real.exp (t * h / 2) := by
      have := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      nlinarith
    have ht2 : t ^ 2 ≤ 8 * Real.exp (t * h / 2) := by
      have hth : t ≤ t * h := by nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ t)]
      have h1 : t ^ 2 ≤ (t * h) ^ 2 := by nlinarith
      nlinarith
    have h1 : (t + 1) ^ 2 ≤ 32 * Real.exp (t * h / 2) := by nlinarith
    have hmul : (t + 1) ^ 2 * Real.exp (-(t * h)) ≤
        32 * Real.exp (t * h / 2) * Real.exp (-(t * h)) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hpow : Real.exp (t * h / 2) * Real.exp (-(t * h)) =
        Real.exp (-(u₀ * h / 2)) * Real.exp (-(h / 2)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [t]; ring
    linarith
  have hsum_lhs : Summable fun j : ℕ =>
      (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm hgeom.summable
  calc ∑' j : ℕ, (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h))
      ≤ ∑' j : ℕ, 32 * Real.exp (-(u₀ * h / 2)) * Real.exp (-(h / 2)) ^ j :=
        hsum_lhs.tsum_le_tsum hterm hgeom.summable
    _ = 32 * Real.exp (-(u₀ * h / 2)) * (1 - Real.exp (-(h / 2)))⁻¹ := hgeom.tsum_eq
    _ ≤ 32 * Real.exp (-(u₀ * h / 2)) * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpos : 0 < 1 - Real.exp (-(h / 2)) := by linarith
        rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 3)]
        linarith
    _ = 96 * Real.exp (-(u₀ * h / 2)) := by ring

/-- Pointwise discrete layer-cake bound for `X²` on `{a * u₀ < X}`. -/
theorem ofReal_sq_le_tsum_indicator {a u₀ x : ℝ} (ha : 0 < a) (hu₀ : 0 ≤ u₀)
    (hx : a * u₀ < x) :
    ENNReal.ofReal (x ^ 2) ≤
      ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
        (if a * (u₀ + (j : ℝ)) < x then (1 : ℝ≥0∞) else 0) := by
  have hpos : 0 < x / a - u₀ := by
    have : u₀ < x / a := (lt_div_iff₀ ha).mpr (by linarith)
    linarith
  set n : ℕ := ⌈x / a - u₀⌉₊
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have := Nat.ceil_eq_zero.mp h0; linarith
  set j : ℕ := n - 1
  have hj1 : (j : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hn_pos)
  have hlo : a * (u₀ + (j : ℝ)) < x := by
    have hlt : (j : ℝ) < x / a - u₀ := by
      by_contra hge
      push Not at hge
      have hle : n ≤ j := Nat.ceil_le.mpr hge
      omega
    have : u₀ + (j : ℝ) < x / a := by linarith
    linarith [(lt_div_iff₀ ha).mp this]
  have hhi : x ≤ a * (u₀ + (j : ℝ) + 1) := by
    have hle : x / a - u₀ ≤ (n : ℝ) := Nat.le_ceil _
    have : x / a ≤ u₀ + (j : ℝ) + 1 := by linarith
    linarith [(div_le_iff₀ ha).mp this]
  calc ENNReal.ofReal (x ^ 2)
      ≤ ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by nlinarith) hhi 2)
    _ = ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
          (if a * (u₀ + (j : ℝ)) < x then (1 : ℝ≥0∞) else 0) := by
        rw [if_pos hlo, mul_one]
    _ ≤ _ := ENNReal.le_tsum j

/-- Helper: `delta` and `gamma` exponent checks for `gaussTs2_indicator_norm_diff_le`. -/
theorem gamma_exp_ge_six {h r_scale c₁ u : ℝ} {K : ℕ}
    (hh : 0 < h) (hr : h ≤ r_scale) (hc₁ : 0 ≤ c₁) (hu : 1 ≤ u)
    (hK : (K : ℝ) ≤ c₁ * u * r_scale) :
    let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)
    6 * u * h ≤ min (δ ^ 2 / (h + (K : ℝ))) δ / 4 := by
  dsimp only
  have hsqrt_c : 1 ≤ Real.sqrt (1 + c₁) := Real.one_le_sqrt.mpr (by linarith)
  have hsqrt_hr : h ≤ Real.sqrt (h * r_scale) := by
    calc h = Real.sqrt (h * h) := by rw [← sq, Real.sqrt_sq hh.le]
      _ ≤ Real.sqrt (h * r_scale) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr hh.le)
  have hδ_ge : 24 * u * h ≤ 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale) := by
    have h1 : 1 * h ≤ Real.sqrt (1 + c₁) * Real.sqrt (h * r_scale) :=
      mul_le_mul hsqrt_c hsqrt_hr hh.le (by positivity)
    nlinarith
  have hδ_sq : (24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)) ^ 2 =
      576 * (1 + c₁) * u ^ 2 * (h * r_scale) := by
    have h1 : Real.sqrt (1 + c₁) ^ 2 = 1 + c₁ := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (h * r_scale) ^ 2 = h * r_scale := Real.sq_sqrt (by nlinarith)
    calc (24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)) ^ 2
        = 576 * Real.sqrt (1 + c₁) ^ 2 * u ^ 2 * Real.sqrt (h * r_scale) ^ 2 := by ring
      _ = 576 * (1 + c₁) * u ^ 2 * (h * r_scale) := by rw [h1, h2]
  have hden_pos : 0 < h + (K : ℝ) := by positivity
  have hden_le : h + (K : ℝ) ≤ (1 + c₁) * u * r_scale := by nlinarith
  have hquot : 24 * u * h ≤
      (24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)) ^ 2 / (h + (K : ℝ)) := by
    rw [le_div_iff₀ hden_pos, hδ_sq]
    nlinarith [mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 24 * u * h by positivity)]
  have hmin : 24 * u * h ≤ min
      ((24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)) ^ 2 / (h + (K : ℝ)))
      (24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)) :=
    le_min hquot hδ_ge
  linarith

end LAppSignedLAAux

open Classical in
/-- **Two-sided gamma tail in one count sector** (`[H22]` (3)): from
`LAppGaussMGF.mgf_gaussDirVar_sector` and `LAppChernoff.tail_of_mgf`. -/
theorem gaussTs_indicator_abs_sub_le_countProj (m : ℕ) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1)
    (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    countProj m w K *
        gaussTs m (fun g : c × c → ℂ =>
          if u ≤ |gaussDirVar w g - ((Fintype.card c : ℝ) + K)| then (1 : ℂ) else 0) *
        countProj m w K ≤
      ((2 * Real.exp (-(min (u ^ 2 / ((Fintype.card c : ℝ) + K)) u / 4)) : ℝ) : ℂ) •
        countProj m w K := by
  let F : (c × c → ℂ) → ℝ := fun g =>
    if u ≤ |gaussDirVar w g - ((Fintype.card c : ℝ) + K)| then 1 else 0
  have hF_eq : (fun g => (F g : ℂ)) = fun g =>
      if u ≤ |gaussDirVar w g - ((Fintype.card c : ℝ) + K)| then (1 : ℂ) else 0 := by
    funext g; dsimp [F]; split_ifs <;> simp
  have hF_meas : MeasurableSet {g : c × c → ℂ |
      u ≤ |gaussDirVar w g - ((Fintype.card c : ℝ) + K)|} :=
    measurableSet_le measurable_const
      (((continuous_gaussDirVar w).sub continuous_const).abs.measurable)
  have hFint : GaussTsIntegrable m (fun g => (F g : ℂ)) := by
    refine gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 0) ?_ fun g => ?_
    · rw [show (fun g => (F g : ℂ)) = fun g =>
          (({g' | u ≤ |gaussDirVar w g' - ((Fintype.card c : ℝ) + K)|}).indicator
            (fun _ => (1 : ℂ)) g) from funext fun g => by
              dsimp [F]; by_cases h : u ≤ |gaussDirVar w g - ((Fintype.card c : ℝ) + K)| <;>
                simp [Set.indicator, h]]
      exact (measurable_const.indicator hF_meas).aestronglyMeasurable
    · dsimp [F]; rw [pow_zero, mul_one, Complex.norm_real]; split_ifs <;> norm_num
  have hPh := countProj_isHermitian m hw K
  have hLHSherm : (countProj m w K * gaussTs m (fun g => (F g : ℂ)) * countProj m w K).IsHermitian := by
    show (countProj m w K * gaussTs m (fun g => (F g : ℂ)) * countProj m w K)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh.eq,
      (gaussTs_isHermitian fun g => Complex.conj_ofReal _).eq, Matrix.mul_assoc]
  have hRHSherm : (((2 * Real.exp (-(min (u ^ 2 / ((Fintype.card c : ℝ) + K)) u / 4)) : ℝ) : ℂ) •
      countProj m w K).IsHermitian := by
    show (_ • _)ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPh.eq]
  rw [← hF_eq, Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hRHSherm.sub hLHSherm) fun ξ => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ((hRHSherm.sub hLHSherm).im_star_dotProduct_mulVec_self ξ).symm⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
  let η : PUnit.{1} × TensorPowerProfile (c × c) m → ℂ := fun p => ξ p.2
  let ηK : PUnit.{1} × TensorPowerProfile (c × c) m → ℂ := sectorVec m w K η
  have hLHS : (star ξ ⬝ᵥ ((countProj m w K * gaussTs m (fun g => (F g : ℂ)) *
        countProj m w K) *ᵥ ξ)).re =
      (gaussNu m ηK).real {g | u ≤ |gaussDirVar w g - ((Fintype.card c : ℝ) + K)|} := by
    have h1 : star ξ ⬝ᵥ ((countProj m w K * gaussTs m (fun g => (F g : ℂ)) *
          countProj m w K) *ᵥ ξ) =
        star ηK ⬝ᵥ (((1 : Matrix PUnit.{1} PUnit.{1} ℂ) ⊗ₖ gaussTs m (fun g => (F g : ℂ))) *ᵥ ηK) := by
      have hsec : ∀ p : PUnit.{1} × TensorPowerProfile (c × c) m,
          ηK p = (countProj m w K *ᵥ ξ) p.2 := fun ⟨u', p⟩ => by
        cases u'
        exact LAppSignedLAAux.one_kronecker_mulVec' (countProj m w K) η (PUnit.unit, p)
      have hmat : ∀ p : PUnit.{1} × TensorPowerProfile (c × c) m,
          (((1 : Matrix PUnit.{1} PUnit.{1} ℂ) ⊗ₖ gaussTs m (fun g => (F g : ℂ))) *ᵥ ηK) p =
            (gaussTs m (fun g => (F g : ℂ)) *ᵥ (countProj m w K *ᵥ ξ)) p.2 := fun ⟨u', p⟩ => by
        cases u'
        rw [LAppSignedLAAux.one_kronecker_mulVec']
        congr 1; funext q; exact hsec (PUnit.unit, q)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdot : star ξ ⬝ᵥ (countProj m w K *ᵥ
          (gaussTs m (fun g => (F g : ℂ)) *ᵥ (countProj m w K *ᵥ ξ))) =
          star (countProj m w K *ᵥ ξ) ⬝ᵥ
            (gaussTs m (fun g => (F g : ℂ)) *ᵥ (countProj m w K *ᵥ ξ)) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hPh.eq]
      rw [hdot]
      simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Finset.univ_unique,
        Finset.sum_singleton, hsec, hmat]
    rw [h1, ← integral_gaussNu_eq_inner m ηK hFint, ← integral_indicator_one hF_meas]
    congr 1
  have hRHS : (star ξ ⬝ᵥ ((((2 * Real.exp (-(min (u ^ 2 / ((Fintype.card c : ℝ) + K)) u / 4)) : ℝ) : ℂ) •
        countProj m w K) *ᵥ ξ)).re =
      2 * countWeight m w K η *
        Real.exp (-(min (u ^ 2 / ((Fintype.card c : ℝ) + K)) u / 4)) := by
    have hcw : countWeight m w K η = (star ξ ⬝ᵥ (countProj m w K *ᵥ ξ)).re := by
      have hc := countWeight_eq_inner m hw K η
      have heq : star η ⬝ᵥ (((1 : Matrix PUnit.{1} PUnit.{1} ℂ) ⊗ₖ countProj m w K) *ᵥ η) =
          star ξ ⬝ᵥ (countProj m w K *ᵥ ξ) := by
        simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, LAppSignedLAAux.one_kronecker_mulVec', η]
      rw [heq] at hc
      have hre := congrArg Complex.re hc
      simpa using hre
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hcw]; ring
  rw [hLHS, hRHS]
  exact tail_of_mgf (μ := gaussNu m ηK) (X := gaussDirVar w)
    (h := (Fintype.card c : ℝ) + K) (M := countWeight m w K η)
    (fun s hs => integrable_exp_gaussDirVar m hw (abs_lt.mp hs).2 ηK)
    (fun s hs => (mgf_gaussDirVar_sector m hw (abs_lt.mp hs).2 K η).le) hu

set_option maxHeartbeats 800000 in
open Classical in
/-- **Core operator inequality for `eq:signed`** (`[H22]` (3)–(4)): for any `0 ≤ c₁`,
`h ≤ r_scale`, and `1 ≤ u`, letting `a = 144 √(1 + c₁) √(r_scale / h)`,
`R = ⌊c₁ u r_scale⌋₊`, and `δ = 24 √(1 + c₁) u √(h r_scale)`, the indicator of
`a u < ‖gaussDiff g₁ g₂‖` compresses under `gaussTs2` to the bad-count projections plus
`4 exp(-(u h)) • 1` (after absorbing the `1/4`-net `|𝒩| ≤ e^{5h}` into `e^{-6 u h}`). -/
theorem gaussTs2_indicator_norm_diff_le (k₁ k₂ : ℕ) {r_scale c₁ u : ℝ}
    (hr : (Fintype.card c : ℝ) ≤ r_scale) (hc₁ : 0 ≤ c₁) (hu : 1 ≤ u) :
    let h : ℝ := (Fintype.card c : ℝ)
    let a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h)
    let R : ℕ := ⌊c₁ * u * r_scale⌋₊
    let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)
    gaussTs2 k₁ k₂ (fun g₁ g₂ : c × c → ℂ =>
        if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0) ≤
      (∑ z ∈ sphereNet c,
        ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          countProj k₁ (star (WithLp.ofLp z)) p.1 ⊗ₖ countProj k₂ (star (WithLp.ofLp z)) p.2) +
      ((4 * Real.exp (-(u * h)) : ℝ) : ℂ) • 1 := by
  dsimp only
  set h : ℝ := (Fintype.card c : ℝ)
  set a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h)
  set R : ℕ := ⌊c₁ * u * r_scale⌋₊
  set δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)
  rcases isEmpty_or_nonempty c with hc | hc
  · have h0 : ∀ g₁ g₂ : c × c → ℂ, gaussDiff g₁ g₂ = 0 := fun _ _ => by ext i; exact isEmptyElim i
    have hlhs : gaussTs2 k₁ k₂ (fun g₁ g₂ : c × c → ℂ =>
        if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0) = 0 := by
      have hfn : (fun g₁ g₂ : c × c → ℂ =>
          if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0) = fun _ _ => 0 := by
        funext g₁ g₂
        rw [h0 g₁ g₂, norm_zero, if_neg (not_lt.mpr (by positivity))]
      rw [hfn]; ext p p'; simp [gaussTs2]
    rw [hlhs, Matrix.le_iff, sub_zero]
    refine Matrix.PosSemidef.add ?_ (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)))
    refine Matrix.posSemidef_sum _ fun z hz => Matrix.posSemidef_sum _ fun p _ => ?_
    have hw := LAppCountsAAux.star_star_dotProduct_star_eq_one
      (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    have hpsd : ∀ (m : ℕ) (K : ℕ), (countProj m (star (WithLp.ofLp z)) K).PosSemidef :=
      fun m K => by
        rw [show countProj m (star (WithLp.ofLp z)) K =
            (countProj m (star (WithLp.ofLp z)) K)ᴴ * countProj m (star (WithLp.ofLp z)) K by
          rw [(countProj_isHermitian m hw K).eq, countProj_mul_countProj m hw K K, if_pos rfl]]
        exact Matrix.posSemidef_conjTranspose_mul_self _
    exact (hpsd k₁ p.1).kronecker (hpsd k₂ p.2)
  · have hh_pos : 0 < h := Nat.cast_pos.mpr Fintype.card_pos
    have hr_pos : 0 < r_scale := lt_of_lt_of_le hh_pos hr
    have ha_pos : 0 < a := by positivity
    have hδ_eq : h * (a * u) / 2 = 3 * δ := by
      dsimp only [a, δ]
      have hsq : h * Real.sqrt (r_scale / h) = Real.sqrt (h * r_scale) := by
        rw [show h * Real.sqrt (r_scale / h) = Real.sqrt (h ^ 2) * Real.sqrt (r_scale / h) by
          rw [Real.sqrt_sq hh_pos.le], ← Real.sqrt_mul (sq_nonneg h)]
        congr 1; field_simp [hh_pos.ne']
      calc h * (144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h) * u) / 2
          = 72 * Real.sqrt (1 + c₁) * u * (h * Real.sqrt (r_scale / h)) := by ring
        _ = 3 * (24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)) := by rw [hsq]; ring
    let f_lhs : (c × c → ℂ) → (c × c → ℂ) → ℝ := fun g₁ g₂ =>
      if a * u < ‖gaussDiff g₁ g₂‖ then 1 else 0
    let f_z : EuclideanSpace ℂ c → (c × c → ℂ) → (c × c → ℂ) → ℝ := fun z g₁ g₂ =>
      if 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z)) g₁ -
          gaussDirVar (star (WithLp.ofLp z)) g₂| then 1 else 0
    have hmeas_lhs : MeasurableSet {g : (c × c → ℂ) × (c × c → ℂ) | a * u < ‖gaussDiff g.1 g.2‖} :=
      measurableSet_lt measurable_const continuous_gaussDiff_norm.measurable
    have hmeas_z : ∀ z : EuclideanSpace ℂ c, MeasurableSet {g : (c × c → ℂ) × (c × c → ℂ) |
        3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z)) g.1 -
          gaussDirVar (star (WithLp.ofLp z)) g.2|} := fun z =>
      measurableSet_le measurable_const
        (((continuous_gaussDirVar (star (WithLp.ofLp z))).comp continuous_fst).sub
          ((continuous_gaussDirVar (star (WithLp.ofLp z))).comp continuous_snd)).abs.measurable
    have hint_ind : ∀ S : Set ((c × c → ℂ) × (c × c → ℂ)), MeasurableSet S →
        GaussTs2Integrable k₁ k₂ (fun g₁ g₂ => ((if (g₁, g₂) ∈ S then (1 : ℝ) else 0) : ℂ)) :=
      fun S hS => gaussTs2Integrable_of_norm_le k₁ k₂
        (show AEStronglyMeasurable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
            ((if g ∈ S then (1 : ℝ) else 0) : ℂ)) _ from
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const (a := (1 : ℝ))).indicator hS)).aestronglyMeasurable.congr
            (ae_of_all _ fun g => by by_cases h : g ∈ S <;> simp [Set.indicator, h]))
        (M := 1) fun g₁ g₂ => by
          by_cases h : (g₁, g₂) ∈ S <;> simp [h]
    have hint_lhs : GaussTs2Integrable k₁ k₂ (fun g₁ g₂ => (f_lhs g₁ g₂ : ℂ)) :=
      LAppSignedLAAux.gaussTs2Integrable_congr (hint_ind _ hmeas_lhs) fun g₁ g₂ => by
        dsimp [f_lhs]; by_cases hg : a * u < ‖gaussDiff g₁ g₂‖ <;> simp [hg]
    have hint_z : ∀ z, GaussTs2Integrable k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) :=
      fun z => LAppSignedLAAux.gaussTs2Integrable_congr (hint_ind _ (hmeas_z z)) fun g₁ g₂ => by
        dsimp [f_z]; by_cases hg : 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z)) g₁ -
            gaussDirVar (star (WithLp.ofLp z)) g₂| <;> simp [hg]
    have hpt_cov : ∀ g₁ g₂ : c × c → ℂ,
        f_lhs g₁ g₂ ≤ ∑ z ∈ sphereNet c, f_z z g₁ g₂ := fun g₁ g₂ => by
      dsimp only [f_lhs, f_z]
      split_ifs with hlt
      · obtain ⟨z₀, hz₀, hq⟩ :=
          exists_mem_sphereNet_lt_abs_reQuad (gaussDiff_isHermitian g₁ g₂) (by positivity) hlt
        rw [reQuad_gaussDiff, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)] at hq
        have h3δ : 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z₀)) g₁ -
            gaussDirVar (star (WithLp.ofLp z₀)) g₂| := by
          have : h * (a * u / 2) < |gaussDirVar (star (WithLp.ofLp z₀)) g₁ -
              gaussDirVar (star (WithLp.ofLp z₀)) g₂| := by
            rw [lt_inv_mul_iff₀ hh_pos] at hq; linarith
          linarith [hδ_eq]
        calc (1 : ℝ) = if 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z₀)) g₁ -
              gaussDirVar (star (WithLp.ofLp z₀)) g₂| then 1 else 0 := (if_pos h3δ).symm
          _ ≤ ∑ z ∈ sphereNet c, if 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z)) g₁ -
                gaussDirVar (star (WithLp.ofLp z)) g₂| then 1 else 0 :=
              Finset.single_le_sum (f := fun z => if 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z)) g₁ -
                    gaussDirVar (star (WithLp.ofLp z)) g₂| then (1 : ℝ) else 0)
                (fun z _ => by
                  dsimp only
                  by_cases hz : 3 * δ ≤ |gaussDirVar (star (WithLp.ofLp z)) g₁ -
                      gaussDirVar (star (WithLp.ofLp z)) g₂|
                  · rw [if_pos hz]; exact zero_le_one
                  · rw [if_neg hz]) hz₀
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hper_z : ∀ z ∈ sphereNet c,
        let w := star (WithLp.ofLp z)
        gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) ≤
          (∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
              (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
            countProj k₁ w p.1 ⊗ₖ countProj k₂ w p.2) +
          ((4 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • 1 := by
      intro z hz
      set w : c → ℂ := star (WithLp.ofLp z)
      have hw : star w ⬝ᵥ w = 1 :=
        LAppCountsAAux.star_star_dotProduct_star_eq_one
          (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
      let P : ℕ × ℕ → Matrix (TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂)
          (TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) ℂ :=
        fun p => countProj k₁ w p.1 ⊗ₖ countProj k₂ w p.2
      let S_all := Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)
      let bad : ℕ × ℕ → Prop := fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|
      have hPh : ∀ p, (P p)ᴴ = P p := fun p => by
        dsimp [P]; rw [Matrix.conjTranspose_kronecker, (countProj_isHermitian k₁ hw p.1).eq,
          (countProj_isHermitian k₂ hw p.2).eq]
      have hPP : ∀ p, P p * P p = P p := fun p => by
        dsimp [P]; rw [← Matrix.mul_kronecker_mul, countProj_mul_countProj k₁ hw p.1 p.1,
          countProj_mul_countProj k₂ hw p.2 p.2, if_pos rfl, if_pos rfl]
      have hPpsd : ∀ m K, (countProj m w K).PosSemidef := fun m K => by
        rw [show countProj m w K = (countProj m w K)ᴴ * countProj m w K by
          rw [(countProj_isHermitian m hw K).eq, countProj_mul_countProj m hw K K, if_pos rfl]]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      have hPsum : ∑ p ∈ S_all, P p = 1 := by
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        simp only [S_all, P, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Matrix.sum_apply, sum_countProj k₂ w,
          ← Finset.sum_mul, ← Matrix.sum_apply, sum_countProj k₁ w]
        simp only [Matrix.one_apply, Prod.mk.injEq]
        split_ifs <;> simp_all
      have hcomm : ∀ p, Commute (P p) (gaussTs2 k₁ k₂ fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) := fun p => by
        have heq_f : (fun g₁ g₂ : c × c → ℂ =>
            (if 3 * δ ≤ |gaussDirVar w g₁ - gaussDirVar w g₂| then (1 : ℂ) else 0)) =
            fun g₁ g₂ => (f_z z g₁ g₂ : ℂ) := by
          funext g₁ g₂; dsimp [f_z, w]; split_ifs <;> simp
        have h := LAppSignedLAAux.commute_kron_countProj_gaussTs2 k₁ k₂ hw
          (F := fun x y => if 3 * δ ≤ |x - y| then (1 : ℂ) else 0)
          (by rw [heq_f]; exact hint_z z) p.1 p.2
        simpa only [heq_f] using h
      have hdecomp : gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) =
          ∑ p ∈ S_all, P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p := by
        calc gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ))
            = (∑ p ∈ S_all, P p) * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) := by
              rw [hPsum, Matrix.one_mul]
          _ = ∑ p ∈ S_all, P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) :=
              Finset.sum_mul _ _ _
          _ = ∑ p ∈ S_all, P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p :=
              Finset.sum_congr rfl fun p _ => by
                rw [Matrix.mul_assoc, ← (hcomm p).eq, ← Matrix.mul_assoc, hPP p]
      have hterm_bad : ∀ p ∈ S_all.filter bad,
          P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p ≤ P p := fun p _ => by
        have hle1 : gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) ≤ 1 := by
          rw [← LAppSignedLAAux.gaussTs2_one (ι₁ := c × c) (ι₂ := c × c) k₁ k₂]
          exact LAppSignedLAAux.gaussTs2_mono_real (hint_z z)
            (LAppSignedLAAux.gaussTs2Integrable_const k₁ k₂ 1) fun g₁ g₂ => by
              dsimp [f_z]; split_ifs <;> norm_num
        rw [Matrix.le_iff] at hle1 ⊢
        have : P p - P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p =
            (P p)ᴴ * (1 - gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ))) * P p := by
          rw [hPh p, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP p]
        rw [this]
        exact hle1.conjTranspose_mul_mul_same (P p)
      have hterm_good : ∀ p ∈ S_all.filter (fun p => ¬ bad p),
          P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p ≤
            ((4 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • P p := fun p hp => by
        have hnb := (Finset.mem_filter.mp hp).2
        dsimp only [bad] at hnb
        push Not at hnb
        obtain ⟨hR, hdiff⟩ := hnb
        have hR' : (p.1 : ℝ) + (p.2 : ℝ) ≤ c₁ * u * r_scale := by
          calc (p.1 : ℝ) + (p.2 : ℝ) = ((p.1 + p.2 : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ (R : ℝ) := by exact_mod_cast hR
            _ ≤ c₁ * u * r_scale := Nat.floor_le (by positivity)
        let G₁ : (c × c → ℂ) → ℝ := fun g₁ => if δ ≤ |gaussDirVar w g₁ - (h + p.1)| then 1 else 0
        let G₂ : (c × c → ℂ) → ℝ := fun g₂ => if δ ≤ |gaussDirVar w g₂ - (h + p.2)| then 1 else 0
        have hG₁int : GaussTsIntegrable k₁ (fun g₁ => (G₁ g₁ : ℂ)) :=
          gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 0)
            (by
              have hms : MeasurableSet {g₁ : c × c → ℂ | δ ≤ |gaussDirVar w g₁ - (h + p.1)|} :=
                measurableSet_le measurable_const
                  ((continuous_gaussDirVar w).sub continuous_const).abs.measurable
              exact ((measurable_const (a := (1 : ℂ))).indicator hms).aestronglyMeasurable.congr
                (ae_of_all _ fun g₁ => by
                  dsimp [G₁]
                  by_cases hx : δ ≤ |gaussDirVar w g₁ - (h + p.1)| <;> simp [Set.indicator, hx]))
            fun g₁ => by dsimp [G₁]; rw [pow_zero, mul_one, Complex.norm_real]; split_ifs <;> norm_num
        have hG₂int : GaussTsIntegrable k₂ (fun g₂ => (G₂ g₂ : ℂ)) :=
          gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 0)
            (by
              have hms : MeasurableSet {g₂ : c × c → ℂ | δ ≤ |gaussDirVar w g₂ - (h + p.2)|} :=
                measurableSet_le measurable_const
                  ((continuous_gaussDirVar w).sub continuous_const).abs.measurable
              exact ((measurable_const (a := (1 : ℂ))).indicator hms).aestronglyMeasurable.congr
                (ae_of_all _ fun g₂ => by
                  dsimp [G₂]
                  by_cases hx : δ ≤ |gaussDirVar w g₂ - (h + p.2)| <;> simp [Set.indicator, hx]))
            fun g₂ => by dsimp [G₂]; rw [pow_zero, mul_one, Complex.norm_real]; split_ifs <;> norm_num
        have hpt2 : ∀ g₁ g₂, f_z z g₁ g₂ ≤ G₁ g₁ + G₂ g₂ := fun g₁ g₂ => by
          dsimp only [f_z, G₁, G₂]
          change (if 3 * δ ≤ |gaussDirVar w g₁ - gaussDirVar w g₂| then (1 : ℝ) else 0) ≤
            (if δ ≤ |gaussDirVar w g₁ - (h + p.1)| then 1 else 0) +
              (if δ ≤ |gaussDirVar w g₂ - (h + p.2)| then 1 else 0)
          by_cases h3 : 3 * δ ≤ |gaussDirVar w g₁ - gaussDirVar w g₂|
          · by_cases h1 : δ ≤ |gaussDirVar w g₁ - (h + p.1)|
            · by_cases h2 : δ ≤ |gaussDirVar w g₂ - (h + p.2)| <;> simp [h3, h1, h2]
            · by_cases h2 : δ ≤ |gaussDirVar w g₂ - (h + p.2)|
              · simp [h3, h1, h2]
              · exfalso
                push Not at h1 h2
                have htri : |gaussDirVar w g₁ - gaussDirVar w g₂| ≤
                    |gaussDirVar w g₁ - (h + p.1)| + |gaussDirVar w g₂ - (h + p.2)| +
                      |(p.1 : ℝ) - (p.2 : ℝ)| := by
                  have heq : gaussDirVar w g₁ - gaussDirVar w g₂ =
                      (gaussDirVar w g₁ - (h + p.1)) - (gaussDirVar w g₂ - (h + p.2)) +
                        ((p.1 : ℝ) - (p.2 : ℝ)) := by ring
                  rw [heq]
                  calc _ ≤ |(gaussDirVar w g₁ - (h + p.1)) - (gaussDirVar w g₂ - (h + p.2))| +
                          |(p.1 : ℝ) - (p.2 : ℝ)| := abs_add_le _ _
                    _ ≤ _ := add_le_add (abs_sub _ _) le_rfl
                linarith
          · by_cases h1 : δ ≤ |gaussDirVar w g₁ - (h + p.1)| <;>
              by_cases h2 : δ ≤ |gaussDirVar w g₂ - (h + p.2)| <;> simp [h3, h1, h2]
        have hG₁2int : GaussTs2Integrable k₁ k₂ (fun g₁ g₂ => ((G₁ g₁ + G₂ g₂ : ℝ) : ℂ)) :=
          LAppSignedLAAux.gaussTs2Integrable_congr
            (LAppSignedLAAux.gaussTs2Integrable_add (fun a b d e =>
                by
                  have hi : Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
                      ((G₁ g.1 : ℂ) * (gaussQ k₁ g.1 a * conj (gaussQ k₁ g.1 b))) *
                        (gaussQ k₂ g.2 d * conj (gaussQ k₂ g.2 e)))
                      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) :=
                    (hG₁int a b).mul_prod (integrable_gaussQ_mul_conj k₂ d e)
                  exact LAppSignedLAAux.integrable_of_eq_fun' hi fun _ => by ring)
              (fun a b d e =>
                by
                  have hi : Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
                      (gaussQ k₁ g.1 a * conj (gaussQ k₁ g.1 b)) *
                        ((G₂ g.2 : ℂ) * (gaussQ k₂ g.2 d * conj (gaussQ k₂ g.2 e))))
                      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) :=
                    (integrable_gaussQ_mul_conj k₁ a b).mul_prod (hG₂int d e)
                  exact LAppSignedLAAux.integrable_of_eq_fun' hi fun _ => by ring))
            fun g₁ g₂ => (Complex.ofReal_add _ _).symm
        have hsplit_le : gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) ≤
            gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) ⊗ₖ 1 +
              1 ⊗ₖ gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) := by
          have h1 := LAppSignedLAAux.gaussTs2_mono_real (hint_z z) hG₁2int hpt2
          have hadd : gaussTs2 k₁ k₂ (fun g₁ g₂ => ((G₁ g₁ + G₂ g₂ : ℝ) : ℂ)) =
              gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) ⊗ₖ 1 +
                1 ⊗ₖ gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) := by
            have heq : (fun g₁ g₂ : c × c → ℂ => ((G₁ g₁ + G₂ g₂ : ℝ) : ℂ)) =
                fun g₁ g₂ => (G₁ g₁ : ℂ) + (G₂ g₂ : ℂ) := funext fun _ => funext fun _ => by
                  push_cast; rfl
            rw [heq, LAppSignedLAAux.gaussTs2_add
              (fun a b d e => LAppSignedLAAux.integrable_of_eq_fun'
                ((hG₁int a b).mul_prod (integrable_gaussQ_mul_conj k₂ d e)) fun _ => by ring)
              (fun a b d e => LAppSignedLAAux.integrable_of_eq_fun'
                ((integrable_gaussQ_mul_conj k₁ a b).mul_prod (hG₂int d e)) fun _ => by ring),
              LAppSignedLAAux.gaussTs2_left k₁ k₂ hG₁int,
              LAppSignedLAAux.gaussTs2_right k₁ k₂ hG₂int]
          rwa [hadd] at h1
        have hb₁ : countProj k₁ w p.1 * gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) * countProj k₁ w p.1 ≤
            ((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • countProj k₁ w p.1 := by
          have h0 := gaussTs_indicator_abs_sub_le_countProj k₁ hw p.1 (u := δ) (by positivity)
          have hge := LAppSignedLAAux.gamma_exp_ge_six hh_pos hr hc₁ hu
            (K := p.1) (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
          refine le_trans ?_ (le_trans h0 ?_)
          · rw [show (fun g₁ => (G₁ g₁ : ℂ)) = fun g₁ =>
                if δ ≤ |gaussDirVar w g₁ - (h + p.1)| then (1 : ℂ) else 0 from
              funext fun g₁ => by dsimp [G₁]; split_ifs <;> simp]
          · rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
            exact (hPpsd k₁ p.1).smul (Complex.zero_le_real.mpr (by
              have := Real.exp_le_exp.mpr (neg_le_neg hge); linarith))
        have hb₂ : countProj k₂ w p.2 * gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) * countProj k₂ w p.2 ≤
            ((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • countProj k₂ w p.2 := by
          have h0 := gaussTs_indicator_abs_sub_le_countProj k₂ hw p.2 (u := δ) (by positivity)
          have hge := LAppSignedLAAux.gamma_exp_ge_six hh_pos hr hc₁ hu
            (K := p.2) (by linarith [Nat.cast_nonneg (α := ℝ) p.1])
          refine le_trans ?_ (le_trans h0 ?_)
          · rw [show (fun g₂ => (G₂ g₂ : ℂ)) = fun g₂ =>
                if δ ≤ |gaussDirVar w g₂ - (h + p.2)| then (1 : ℂ) else 0 from
              funext fun g₂ => by dsimp [G₂]; split_ifs <;> simp]
          · rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
            exact (hPpsd k₂ p.2).smul (Complex.zero_le_real.mpr (by
              have := Real.exp_le_exp.mpr (neg_le_neg hge); linarith))
        have hconj : P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p ≤
            (countProj k₁ w p.1 * gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) * countProj k₁ w p.1) ⊗ₖ
              countProj k₂ w p.2 +
            countProj k₁ w p.1 ⊗ₖ
              (countProj k₂ w p.2 * gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) * countProj k₂ w p.2) := by
          have hc := Matrix.le_iff.mp hsplit_le |>.conjTranspose_mul_mul_same (P p)
          rw [hPh p, Matrix.mul_sub, Matrix.sub_mul] at hc
          rw [Matrix.le_iff]
          have hsimp : P p * (gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) ⊗ₖ 1 +
                1 ⊗ₖ gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ))) * P p =
              (countProj k₁ w p.1 * gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) * countProj k₁ w p.1) ⊗ₖ
                countProj k₂ w p.2 +
              countProj k₁ w p.1 ⊗ₖ
                (countProj k₂ w p.2 * gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) * countProj k₂ w p.2) := by
            dsimp [P]
            simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one,
              countProj_mul_countProj k₁ hw p.1 p.1, countProj_mul_countProj k₂ hw p.2 p.2,
              ite_true]
          rwa [← hsimp]
        refine hconj.trans ?_
        have h1 : (countProj k₁ w p.1 * gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) * countProj k₁ w p.1) ⊗ₖ
              countProj k₂ w p.2 ≤
            ((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • P p := by
          rw [Matrix.le_iff]
          have heq : ((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • P p -
              (countProj k₁ w p.1 * gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) * countProj k₁ w p.1) ⊗ₖ
                countProj k₂ w p.2 =
              (((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • countProj k₁ w p.1 -
                countProj k₁ w p.1 * gaussTs k₁ (fun g₁ => (G₁ g₁ : ℂ)) * countProj k₁ w p.1) ⊗ₖ
                countProj k₂ w p.2 := by
            ext i j; simp [P, Matrix.kroneckerMap_apply, sub_mul]; ring
          rw [heq]
          exact (Matrix.le_iff.mp hb₁).kronecker (hPpsd k₂ p.2)
        have h2 : countProj k₁ w p.1 ⊗ₖ
              (countProj k₂ w p.2 * gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) * countProj k₂ w p.2) ≤
            ((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • P p := by
          rw [Matrix.le_iff]
          have heq : ((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • P p -
              countProj k₁ w p.1 ⊗ₖ
                (countProj k₂ w p.2 * gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) * countProj k₂ w p.2) =
              countProj k₁ w p.1 ⊗ₖ
                (((2 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • countProj k₂ w p.2 -
                  countProj k₂ w p.2 * gaussTs k₂ (fun g₂ => (G₂ g₂ : ℂ)) * countProj k₂ w p.2) := by
            ext i j; simp [P, Matrix.kroneckerMap_apply, mul_sub]; ring
          rw [heq]
          exact (hPpsd k₁ p.1).kronecker (Matrix.le_iff.mp hb₂)
        have hadd := add_le_add h1 h2
        rwa [← add_smul, ← Complex.ofReal_add,
          show 2 * Real.exp (-(6 * u * h)) + 2 * Real.exp (-(6 * u * h)) =
            4 * Real.exp (-(6 * u * h)) by ring] at hadd
      rw [hdecomp, ← Finset.sum_filter_add_sum_filter_not S_all bad]
      refine add_le_add (Finset.sum_le_sum hterm_bad) ?_
      calc ∑ p ∈ S_all.filter (fun p => ¬ bad p),
              P p * gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) * P p
          ≤ ∑ p ∈ S_all.filter (fun p => ¬ bad p),
              ((4 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • P p := Finset.sum_le_sum hterm_good
        _ = ((4 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) •
              ∑ p ∈ S_all.filter (fun p => ¬ bad p), P p := (Finset.smul_sum).symm
        _ ≤ ((4 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • ∑ p ∈ S_all, P p := by
            rw [Matrix.le_iff, ← smul_sub]
            have hsub : ∑ p ∈ S_all, P p - ∑ p ∈ S_all.filter (fun p => ¬ bad p), P p =
                ∑ p ∈ S_all.filter bad, P p := by
              rw [← Finset.sum_filter_add_sum_filter_not S_all bad]; abel
            rw [hsub]
            exact (Matrix.posSemidef_sum _ fun p _ =>
              (hPpsd k₁ p.1).kronecker (hPpsd k₂ p.2)).smul (Complex.zero_le_real.mpr (by positivity))
        _ = ((4 * Real.exp (-(6 * u * h)) : ℝ) : ℂ) • 1 := by rw [hPsum]
    have h1 := LAppSignedLAAux.gaussTs2_mono_real hint_lhs
      (LAppSignedLAAux.gaussTs2Integrable_congr
        (LAppSignedLAAux.gaussTs2Integrable_sum _ fun z _ => hint_z z)
        fun g₁ g₂ => (Complex.ofReal_sum _ _).symm)
      hpt_cov
    have hsum_eq : gaussTs2 k₁ k₂ (fun g₁ g₂ => ((∑ z ∈ sphereNet c, f_z z g₁ g₂ : ℝ) : ℂ)) =
        ∑ z ∈ sphereNet c, gaussTs2 k₁ k₂ (fun g₁ g₂ => (f_z z g₁ g₂ : ℂ)) := by
      have heq : (fun g₁ g₂ => ((∑ z ∈ sphereNet c, f_z z g₁ g₂ : ℝ) : ℂ)) =
          fun g₁ g₂ => ∑ z ∈ sphereNet c, (f_z z g₁ g₂ : ℂ) :=
        funext fun _ => funext fun _ => Complex.ofReal_sum _ _
      rw [heq, LAppSignedLAAux.gaussTs2_sum _ fun z _ => hint_z z]
    rw [hsum_eq] at h1
    have hsum_le : ∀ (s : Finset (EuclideanSpace ℂ c))
        (f g : EuclideanSpace ℂ c → Matrix (TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) _ ℂ),
        (∀ z ∈ s, f z ≤ g z) → ∑ z ∈ s, f z ≤ ∑ z ∈ s, g z := fun s f g hle => by
      rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact Matrix.posSemidef_sum s fun z hz => Matrix.le_iff.mp (hle z hz)
    have hcast : (fun g₁ g₂ : c × c → ℂ => if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0) =
        fun g₁ g₂ => (f_lhs g₁ g₂ : ℂ) :=
      funext fun _ => funext fun _ => by dsimp [f_lhs]; split_ifs <;> simp
    rw [hcast]
    refine h1.trans ((hsum_le _ _ _ hper_z).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const]
    refine add_le_add le_rfl ?_
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    refine Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
    have hcard := card_sphereNet_le_exp c
    calc ((sphereNet c).card : ℝ) * (4 * Real.exp (-(6 * u * h)))
        ≤ Real.exp (5 * h) * (4 * Real.exp (-(6 * u * h))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * Real.exp (5 * h - 6 * u * h) := by
          rw [← mul_assoc, mul_comm _ 4, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 4 * Real.exp (-(u * h)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

/-- **`eq_signed`** (`[H22]`, `eq:signed`): for any finite ensemble of states `ξ ω` on
`ℂ^{Z ω} ⊗ Sym^{m₁ ω} ⊗ Sym^{m₂ ω}` indexed by a good event `G`, if for every `u ≥ u₀` and every
net direction `z ∈ sphereNet c` (`w = star z`) the combined bad-count event
`{R < K₁ + K₂ ∨ δ < |K₁ - K₂|}` has weight at most `c₂ e^{-6 u h}` (which holds whenever the
unsigned count exceeds `c₁ u r` with probability `≤ e^{-6 u h}` and signed outcomes are
conditionally centered, by Freedman's inequality), then
`μ({‖D₊ᵀ - D₋ᵀ‖ / h > 144 √(1 + c₁) u √(r / h)}) ≤ (c₂ + 4 μ(univ)) e^{-u h}` for all `u ≥ u₀`. -/
theorem eq_signed {ι : Type*} {Z : ι → Type*} [∀ ω, Fintype (Z ω)] [∀ ω, DecidableEq (Z ω)]
    (G : Finset ι) (m₁ m₂ : ι → ℕ)
    (ξ : ∀ ω, Z ω × TensorPowerProfile (c × c) (m₁ ω) × TensorPowerProfile (c × c) (m₂ ω) → ℂ)
    {r_scale c₁ u₀ c₂ : ℝ} (hr : (Fintype.card c : ℝ) ≤ r_scale) (hc₁ : 0 ≤ c₁)
    (hu₀ : 1 ≤ u₀) (hc₂ : 0 ≤ c₂)
    (hcount : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet c,
      let h : ℝ := (Fintype.card c : ℝ)
      let w : c → ℂ := star (WithLp.ofLp z)
      let R : ℕ := ⌊c₁ * u * r_scale⌋₊
      let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)
      ∑ ω ∈ G,
        ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          countWeight2 (m₁ ω) (m₂ ω) w p.1 p.2 (ξ ω) ≤
        c₂ * Real.exp (-(6 * u * h))) :
    let h : ℝ := (Fintype.card c : ℝ)
    let a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h)
    let μ : Measure ((c × c → ℂ) × (c × c → ℂ)) :=
      ∑ ω ∈ G, gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)
    ∀ u : ℝ, u₀ ≤ u →
      μ.real {g | a * u < ‖gaussDiff g.1 g.2‖} ≤
        (c₂ + 4 * μ.real Set.univ) * Real.exp (-(u * h)) := by
  classical
  dsimp only
  intro u hu
  set h : ℝ := (Fintype.card c : ℝ)
  set a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h)
  set R : ℕ := ⌊c₁ * u * r_scale⌋₊
  set δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)
  set S : Set ((c × c → ℂ) × (c × c → ℂ)) := {g | a * u < ‖gaussDiff g.1 g.2‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_gaussDiff_norm.measurable
  have hFint : ∀ ω, GaussTs2Integrable (m₁ ω) (m₂ ω)
      (fun g₁ g₂ : c × c → ℂ => ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)) := fun ω =>
    gaussTs2Integrable_of_norm_le (m₁ ω) (m₂ ω)
      (Complex.continuous_ofReal.measurable.comp (measurable_const.indicator hS)).aestronglyMeasurable
      (M := 1) fun g₁ g₂ => by
        rw [Complex.norm_real]; by_cases hg : (g₁, g₂) ∈ S <;> simp [Set.indicator, hg]
  have hterm : ∀ ω ∈ G,
      (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real S ≤
        (∑ z ∈ sphereNet c,
          ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
              (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
            countWeight2 (m₁ ω) (m₂ ω) (star (WithLp.ofLp z)) p.1 p.2 (ξ ω)) +
        4 * Real.exp (-(u * h)) * (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ := by
    intro ω _
    have hle := gaussTs2_indicator_norm_diff_le (c := c) (m₁ ω) (m₂ ω) hr hc₁ (hu₀.trans hu)
    dsimp only at hle
    have heq_f : (fun g₁ g₂ : c × c → ℂ =>
        ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)) =
        fun g₁ g₂ => if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0 := by
      funext g₁ g₂; by_cases hg : a * u < ‖gaussDiff g₁ g₂‖ <;> simp [S, Set.indicator, hg]
    rw [← heq_f] at hle
    have hkr : (0 : ℂ) ≤ star (ξ ω) ⬝ᵥ
        (((1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ
          ((∑ z ∈ sphereNet c,
              ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
                  (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                countProj (m₁ ω) (star (WithLp.ofLp z)) p.1 ⊗ₖ
                  countProj (m₂ ω) (star (WithLp.ofLp z)) p.2) +
            ((4 * Real.exp (-(u * h)) : ℝ) : ℂ) • 1 -
            gaussTs2 (m₁ ω) (m₂ ω)
              (fun g₁ g₂ => ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)))) *ᵥ ξ ω) :=
      ((Matrix.PosSemidef.one (n := Z ω)).kronecker (Matrix.le_iff.mp hle)).dotProduct_mulVec_nonneg (ξ ω)
    have hre : 0 ≤ (star (ξ ω) ⬝ᵥ (((1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ _) *ᵥ ξ ω)).re :=
      (Complex.nonneg_iff.mp hkr).1
    have hsub_k : ∀ {A B : Matrix (TensorPowerProfile (c × c) (m₁ ω) × TensorPowerProfile (c × c) (m₂ ω))
        (TensorPowerProfile (c × c) (m₁ ω) × TensorPowerProfile (c × c) (m₂ ω)) ℂ},
        (1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ (A - B) =
          (1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ A - (1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ B := by
      intro A B; ext ⟨z, p⟩ ⟨z', p'⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hsub_k, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hre
    rw [← integral_indicator_one hS,
      show (∫ x, S.indicator (1 : (c × c → ℂ) × (c × c → ℂ) → ℝ) x ∂gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)) =
        ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂gaussNu2 (m₁ ω) (m₂ ω) (ξ ω) from rfl,
      integral_gaussNu2_eq_inner (m₁ ω) (m₂ ω) (ξ ω) (hFint ω)]
    refine hre.trans (le_of_eq ?_)
    rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul, Matrix.one_mulVec, LAppSignedLAAux.re_star_dotProduct_self',
      gaussNu2_real_univ (m₁ ω) (m₂ ω) (ξ ω)]
    congr 1
    have hsum_k : (1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ
        (∑ z ∈ sphereNet c, ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          countProj (m₁ ω) (star (WithLp.ofLp z)) p.1 ⊗ₖ
            countProj (m₂ ω) (star (WithLp.ofLp z)) p.2) =
        ∑ z ∈ sphereNet c, ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          (1 : Matrix (Z ω) (Z ω) ℂ) ⊗ₖ
            (countProj (m₁ ω) (star (WithLp.ofLp z)) p.1 ⊗ₖ
              countProj (m₂ ω) (star (WithLp.ofLp z)) p.2) := by
      ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hsum_k]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun p _ => ?_
    have hw := LAppCountsAAux.star_star_dotProduct_star_eq_one
      (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    have hc := countWeight2_eq_inner (m₁ ω) (m₂ ω) hw p.1 p.2 (ξ ω)
    exact (congrArg Complex.re hc).symm
  have hmeas_sum : ∀ T : Set ((c × c → ℂ) × (c × c → ℂ)),
      (∑ ω ∈ G, gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real T =
        ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real T := fun T => by
    rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    rfl
  rw [hmeas_sum S, hmeas_sum Set.univ]
  calc ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real S
      ≤ ∑ ω ∈ G, ((∑ z ∈ sphereNet c,
          ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
              (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
            countWeight2 (m₁ ω) (m₂ ω) (star (WithLp.ofLp z)) p.1 p.2 (ξ ω)) +
          4 * Real.exp (-(u * h)) * (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ) :=
        Finset.sum_le_sum hterm
    _ = (∑ z ∈ sphereNet c, ∑ ω ∈ G,
          ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
              (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
            countWeight2 (m₁ ω) (m₂ ω) (star (WithLp.ofLp z)) p.1 p.2 (ξ ω)) +
        4 * Real.exp (-(u * h)) * ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    _ ≤ (∑ _z ∈ sphereNet c, c₂ * Real.exp (-(6 * u * h))) +
        4 * Real.exp (-(u * h)) * ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ :=
        add_le_add_left (Finset.sum_le_sum fun z hz => hcount u hu z hz) _
    _ = ((sphereNet c).card : ℝ) * (c₂ * Real.exp (-(6 * u * h))) +
        4 * Real.exp (-(u * h)) * ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (5 * h) * (c₂ * Real.exp (-(6 * u * h))) +
        4 * Real.exp (-(u * h)) * ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ := by
        gcongr; exact card_sphereNet_le_exp c
    _ ≤ c₂ * Real.exp (-(u * h)) +
        4 * Real.exp (-(u * h)) * ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ := by
        refine add_le_add ?_ le_rfl
        have h1 : Real.exp (5 * h) * (c₂ * Real.exp (-(6 * u * h))) =
            c₂ * Real.exp (5 * h - 6 * u * h) := by
          rw [← mul_assoc, mul_comm _ c₂, mul_assoc, ← Real.exp_add]; ring_nf
        rw [h1]
        have hu1 : 1 ≤ u := hu₀.trans hu
        have hh0 : 0 ≤ h := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₂
    _ = (c₂ + 4 * ∑ ω ∈ G, (gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)).real Set.univ) *
          Real.exp (-(u * h)) := by ring

/-- **Integrated squared tail of `eq_signed`** (for `costtwo_L` and `LAppSignedF.costtwo_F`):
integrating `eq_signed` over `u ∈ [u₀, ∞)` yields a tail bound proportional to `(r_scale / h)
exp(-(u₀ h / 2))` with no dependence on `m₁` or `m₂`. -/
theorem eq_signed_sq_tail {ι : Type*} {Z : ι → Type*} [∀ ω, Fintype (Z ω)]
    [∀ ω, DecidableEq (Z ω)]
    (G : Finset ι) (m₁ m₂ : ι → ℕ)
    (ξ : ∀ ω, Z ω × TensorPowerProfile (c × c) (m₁ ω) × TensorPowerProfile (c × c) (m₂ ω) → ℂ)
    {r_scale c₁ u₀ c₂ : ℝ} (hr : (Fintype.card c : ℝ) ≤ r_scale) (hc₁ : 0 ≤ c₁)
    (hu₀ : 1 ≤ u₀) (hc₂ : 0 ≤ c₂)
    (hcount : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet c,
      let h : ℝ := (Fintype.card c : ℝ)
      let w : c → ℂ := star (WithLp.ofLp z)
      let R : ℕ := ⌊c₁ * u * r_scale⌋₊
      let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (h * r_scale)
      ∑ ω ∈ G,
        ∑ p ∈ (Finset.range (m₁ ω + 1) ×ˢ Finset.range (m₂ ω + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          countWeight2 (m₁ ω) (m₂ ω) w p.1 p.2 (ξ ω) ≤
        c₂ * Real.exp (-(6 * u * h))) :
    let h : ℝ := (Fintype.card c : ℝ)
    let a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h)
    let μ : Measure ((c × c → ℂ) × (c × c → ℂ)) :=
      ∑ ω ∈ G, gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)
    ∫ g in {g | a * u₀ < ‖gaussDiff g.1 g.2‖}, ‖gaussDiff g.1 g.2‖ ^ 2 ∂μ ≤
      96 * (c₂ + 4 * μ.real Set.univ) * a ^ 2 * Real.exp (-(u₀ * h / 2)) := by
  dsimp only
  set h : ℝ := (Fintype.card c : ℝ)
  set a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / h)
  set μ : Measure ((c × c → ℂ) × (c × c → ℂ)) := ∑ ω ∈ G, gaussNu2 (m₁ ω) (m₂ ω) (ξ ω)
  set S₀ : Set ((c × c → ℂ) × (c × c → ℂ)) := {g | a * u₀ < ‖gaussDiff g.1 g.2‖}
  rcases isEmpty_or_nonempty c with hc | hc
  · have h0 : ∀ g : (c × c → ℂ) × (c × c → ℂ), gaussDiff g.1 g.2 = 0 :=
      fun _ => by ext i; exact isEmptyElim i
    have hS0 : S₀ = ∅ := by
      ext g; simp only [S₀, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        h0 g, norm_zero]
      positivity
    rw [hS0, setIntegral_empty]
    positivity
  · have hh1 : 1 ≤ h := Nat.one_le_cast.mpr Fintype.card_pos
    have hr_pos : 0 < r_scale := lt_of_lt_of_le (by linarith) hr
    have ha_pos : 0 < a := by positivity
    have hS_meas : ∀ j : ℕ, MeasurableSet {g : (c × c → ℂ) × (c × c → ℂ) |
        a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} :=
      fun _ => measurableSet_lt measurable_const continuous_gaussDiff_norm.measurable
    have hS0_meas : MeasurableSet S₀ := by simpa [S₀] using hS_meas 0
    have hlint : ∫⁻ g in S₀, ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (96 * (c₂ + 4 * μ.real Set.univ) * a ^ 2 * Real.exp (-(u₀ * h / 2))) := by
      calc ∫⁻ g in S₀, ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ∂μ
          ≤ ∫⁻ g in S₀, ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
              {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator 1 g ∂μ := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem hS0_meas fun g hg => ?_)
            have hpt := LAppSignedLAAux.ofReal_sq_le_tsum_indicator ha_pos (by linarith) hg
            refine hpt.trans_eq (tsum_congr fun j => ?_)
            by_cases hj : a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖ <;> simp [Set.indicator, hj]
        _ = ∑' j : ℕ, ∫⁻ g in S₀, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
              {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator 1 g ∂μ :=
            lintegral_tsum fun j =>
              (measurable_const.mul (measurable_const.indicator (hS_meas j))).aemeasurable
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
              μ {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖} := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            have hind_m : Measurable ({g' : (c × c → ℂ) × (c × c → ℂ) |
                a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator
                (1 : (c × c → ℂ) × (c × c → ℂ) → ℝ≥0∞)) :=
              (measurable_const (a := (1 : ℝ≥0∞))).indicator (hS_meas j)
            rw [lintegral_const_mul _ hind_m,
              show ({g' : (c × c → ℂ) × (c × c → ℂ) |
                  a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator
                  (1 : (c × c → ℂ) × (c × c → ℂ) → ℝ≥0∞)) =
                {g' : (c × c → ℂ) × (c × c → ℂ) |
                  a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator (fun _ => 1) from rfl,
              lintegral_indicator_const (hS_meas j), one_mul]
            exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2 *
              ((c₂ + 4 * μ.real Set.univ) * Real.exp (-((u₀ + (j : ℝ)) * h)))) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            have hb := eq_signed G m₁ m₂ ξ hr hc₁ hu₀ hc₂ hcount (u₀ + (j : ℝ))
              (by linarith [Nat.cast_nonneg (α := ℝ) j])
            rw [ENNReal.ofReal_mul (sq_nonneg _)]
            refine mul_le_mul_right ?_ _
            have hne : μ {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖} ≠ ⊤ := by
              haveI : IsFiniteMeasure μ := by
                dsimp [μ]; infer_instance
              exact measure_ne_top μ _
            rw [← ENNReal.ofReal_toReal hne]
            exact ENNReal.ofReal_le_ofReal hb
        _ ≤ ENNReal.ofReal (96 * (c₂ + 4 * μ.real Set.univ) * a ^ 2 * Real.exp (-(u₀ * h / 2))) := by
            have hsum_j := LAppSignedLAAux.tsum_sq_mul_exp_le hu₀ hh1
            have hfac_nn : 0 ≤ (c₂ + 4 * μ.real Set.univ) * a ^ 2 := by positivity
            have hr0 : 0 ≤ Real.exp (-(h / 2)) := (Real.exp_pos _).le
            have hs_bdd : Summable fun j : ℕ =>
                (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h)) := by
              have hr_le : Real.exp (-(h / 2)) ≤ 2 / 3 := by
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)]
                linarith [Real.add_one_le_exp (h / 2)]
              refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
                ((summable_geometric_of_lt_one hr0 (lt_of_le_of_lt hr_le (by norm_num))).mul_left
                  (32 * Real.exp (-(u₀ * h / 2))))
              set t : ℝ := u₀ + (j : ℝ)
              have ht : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
              have hx : 0 ≤ t * h / 2 := by positivity
              have hsq_exp : (t * h / 2) ^ 2 / 2 ≤ Real.exp (t * h / 2) := by
                have := Real.sum_le_exp_of_nonneg hx 3
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
                nlinarith
              have hth : t ≤ t * h := by nlinarith [mul_le_mul_of_nonneg_left hh1 (by linarith : 0 ≤ t)]
              have ht2 : t ^ 2 ≤ (t * h) ^ 2 := by nlinarith
              have h1 : (t + 1) ^ 2 ≤ 32 * Real.exp (t * h / 2) := by nlinarith
              have hpow : Real.exp (t * h / 2) * Real.exp (-(t * h)) =
                  Real.exp (-(u₀ * h / 2)) * Real.exp (-(h / 2)) ^ j := by
                rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
                congr 1; dsimp [t]; ring
              linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t * h))).le]
            have hrew : (fun j : ℕ =>
                ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2 *
                  ((c₂ + 4 * μ.real Set.univ) * Real.exp (-((u₀ + (j : ℝ)) * h))))) =
                fun j : ℕ => ENNReal.ofReal ((c₂ + 4 * μ.real Set.univ) * a ^ 2 *
                  ((u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h)))) := by
              funext _; congr 1; ring
            simp_rw [hrew]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (hs_bdd.mul_left _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [tsum_mul_left]
            calc (c₂ + 4 * μ.real Set.univ) * a ^ 2 *
                    ∑' j : ℕ, (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * h))
                ≤ (c₂ + 4 * μ.real Set.univ) * a ^ 2 * (96 * Real.exp (-(u₀ * h / 2))) :=
                  mul_le_mul_of_nonneg_left hsum_j hfac_nn
              _ = 96 * (c₂ + 4 * μ.real Set.univ) * a ^ 2 * Real.exp (-(u₀ * h / 2)) := by ring
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (continuous_gaussDiff_norm.pow 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

end EqSigned

/-! ### Doubly symmetric extension, register count-pair identities, and operator `eq:signed` -/

section SignedBellSum

/-- Reindex a matrix on `Z × TensorPower c k₁ × TensorPower c k₂` to the two-factor symmetric
extension `Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂`. -/
def symExtComp2 {Z c : Type*} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {k₁ k₂ : ℕ}
    (O : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ) :
    Matrix (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂)
           (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) ℂ :=
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  let O₁ := symExtComp (O.reindex e₁ e₁)
  (symExtComp (O₁.reindex e₂ e₂)).reindex e₃ e₃

/-- Predicate that `O` on `Z × (c)^{⊗k₁} × (c)^{⊗k₂}` is invariant under site permutations of
both factors independently. -/
def DoublySitePermInvariant {Z c : Type*} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {k₁ k₂ : ℕ}
    (O : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ) : Prop :=
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  SitePermInvariant (O.reindex e₁ e₁) ∧
    SitePermInvariant ((symExtComp (O.reindex e₁ e₁)).reindex e₂ e₂)

/-- **Two-factor symmetric extension of a vector** (applies `LAppSymExt.symExt_vector` twice,
so `LAppSignedF` and `signedBellSum_sq_le_of_tails` can apply `eq_signed` directly). -/
theorem exists_symExt2_vector {Z c : Type*} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {k₁ k₂ : ℕ} (ξ : Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂ → ℂ) :
    ∃ ψ : (Z × QIT.TensorPower c k₂) × (Z × TensorPowerProfile (c × c) k₁) →
        Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ,
      ∀ O : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                   (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ,
        DoublySitePermInvariant O →
        star ξ ⬝ᵥ (O *ᵥ ξ) = ∑ a, star (ψ a) ⬝ᵥ (symExtComp2 O *ᵥ ψ a) := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  obtain ⟨ψ₁, hψ₁⟩ := symExt_vector (ξ ∘ e₁.symm)
  have hψ₂_ex : ∀ a₁ : Z × QIT.TensorPower c k₂,
      ∃ f : Z × TensorPowerProfile (c × c) k₁ →
          (Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂ → ℂ,
        ∀ O₂, SitePermInvariant O₂ →
          star (ψ₁ a₁ ∘ e₂.symm) ⬝ᵥ (O₂ *ᵥ (ψ₁ a₁ ∘ e₂.symm)) =
            ∑ a₂, star (f a₂) ⬝ᵥ (symExtComp O₂ *ᵥ f a₂) :=
    fun a₁ => symExt_vector (ψ₁ a₁ ∘ e₂.symm)
  choose ψ₂ hψ₂ using hψ₂_ex
  refine ⟨fun a : (Z × QIT.TensorPower c k₂) × (Z × TensorPowerProfile (c × c) k₁) =>
      ψ₂ a.1 a.2 ∘ e₃.symm, fun O ⟨hO₁, hO₂⟩ => ?_⟩
  rw [show star ξ ⬝ᵥ (O *ᵥ ξ) =
      star (ξ ∘ e₁.symm) ⬝ᵥ ((O.reindex e₁ e₁) *ᵥ (ξ ∘ e₁.symm)) from
      (LAppSignedLAAux.quad_submatrix_equiv' O e₁.symm ξ).symm,
    hψ₁ (O.reindex e₁ e₁) hO₁]
  rw [show (∑ a : (Z × QIT.TensorPower c k₂) × (Z × TensorPowerProfile (c × c) k₁),
      star (ψ₂ a.1 a.2 ∘ e₃.symm) ⬝ᵥ (symExtComp2 O *ᵥ (ψ₂ a.1 a.2 ∘ e₃.symm))) =
      ∑ a₁ : Z × QIT.TensorPower c k₂, ∑ a₂ : Z × TensorPowerProfile (c × c) k₁,
        star (ψ₂ a₁ a₂ ∘ e₃.symm) ⬝ᵥ (symExtComp2 O *ᵥ (ψ₂ a₁ a₂ ∘ e₃.symm)) from
    Fintype.sum_prod_type _]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [show star (ψ₁ a₁) ⬝ᵥ (symExtComp (O.reindex e₁ e₁) *ᵥ ψ₁ a₁) =
      star (ψ₁ a₁ ∘ e₂.symm) ⬝ᵥ
        (((symExtComp (O.reindex e₁ e₁)).reindex e₂ e₂) *ᵥ (ψ₁ a₁ ∘ e₂.symm)) from
      (LAppSignedLAAux.quad_submatrix_equiv' (symExtComp (O.reindex e₁ e₁)) e₂.symm (ψ₁ a₁)).symm,
    hψ₂ a₁ ((symExtComp (O.reindex e₁ e₁)).reindex e₂ e₂) hO₂]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  exact (LAppSignedLAAux.quad_submatrix_equiv' _ e₃.symm (ψ₂ a₁ a₂)).symm

section RegPairs

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)

private theorem regDirWord_union_of_disjoint {S₁ S₂ A : Finset (TC.Addr L)}
    (hdisj : Disjoint S₁ S₂) (w : TC.Dat k → ℂ) :
    regDirWord ℛ (S₁ ∪ S₂) A w =
      regDirWord ℛ S₁ (A ∩ S₁) w * regDirWord ℛ S₂ (A ∩ S₂) w := by
  unfold regDirWord
  rw [Finset.noncommProd_union_of_disjoint hdisj]
  congr 1
  · refine Finset.noncommProd_congr rfl (fun a ha => ?_) _
    simp [Finset.mem_inter, ha]
  · refine Finset.noncommProd_congr rfl (fun a ha => ?_) _
    simp [Finset.mem_inter, ha]

private theorem commute_regDirWord_of_disjoint {S₁ S₂ A₁ A₂ : Finset (TC.Addr L)}
    (hdisj : Disjoint S₁ S₂) (w : TC.Dat k → ℂ) :
    Commute (regDirWord ℛ S₁ A₁ w) (regDirWord ℛ S₂ A₂ w) := by
  unfold regDirWord
  refine Finset.noncommProd_commute _ _ _ _ fun a₁ ha₁ => ?_
  refine (Finset.noncommProd_commute _ _ _ _ fun a₂ ha₂ => ?_).symm
  exact (ℛ.op1_commute (fun he : a₂ = a₁ =>
    Finset.disjoint_left.mp hdisj ha₂ (show a₂ ∈ S₂ by rw [he]; exact ha₁)) _ _).symm

private theorem regDirWord_isHermitian (S A : Finset (TC.Addr L)) (w : TC.Dat k → ℂ) :
    (regDirWord ℛ S A w).IsHermitian := by
  unfold regDirWord
  let f : TC.Addr L → Matrix Ω Ω ℂ := fun a =>
    ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w))
  have hf_h : ∀ a, (f a).IsHermitian := fun a => by
    refine ℛ.op1_isHermitian a ?_
    have hP : (Matrix.vecMulVec w (star w)).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star w).isHermitian
    split_ifs
    · exact hP
    · exact Matrix.isHermitian_one.sub hP
  induction S using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_one]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    show (f a * s.noncommProd f (fun x _ y _ hxy => ℛ.op1_commute hxy _ _))ᴴ =
      f a * s.noncommProd f (fun x _ y _ hxy => ℛ.op1_commute hxy _ _)
    rw [Matrix.conjTranspose_mul, (hf_h a).eq, ih.eq]
    have hcomm : Commute (f a) (s.noncommProd f (fun x _ y _ hxy => ℛ.op1_commute hxy _ _)) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb =>
        (ℛ.op1_commute (fun he : b = a => ha (he ▸ hb)) _ _).symm
    exact hcomm.symm.eq

private theorem regDirWord_mul_self (S A : Finset (TC.Addr L)) {w : TC.Dat k → ℂ}
    (hw : star w ⬝ᵥ w = 1) :
    regDirWord ℛ S A w * regDirWord ℛ S A w = regDirWord ℛ S A w := by
  unfold regDirWord
  let f : TC.Addr L → Matrix Ω Ω ℂ := fun a =>
    ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w))
  have hP2 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
      Matrix.vecMulVec w (star w) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
  have hf2 : ∀ a, f a * f a = f a := fun a => by
    dsimp [f]
    rw [← ℛ.op1_mul]
    congr 1; split_ifs
    · exact hP2
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hP2, sub_self, sub_zero]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hc : Commute (f a) (s.noncommProd f (fun x _ y _ hxy => ℛ.op1_commute hxy _ _)) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb =>
        (ℛ.op1_commute (fun he : b = a => ha (he ▸ hb)) _ _).symm
    set P := s.noncommProd f (fun x _ y _ hxy => ℛ.op1_commute hxy _ _)
    calc (f a * P) * (f a * P)
        = (f a * f a) * (P * P) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hc.symm.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = f a * P := by rw [hf2 a, ih]

/-- Count projections on disjoint register sets commute. -/
theorem regCountProj_commute_of_disjoint {S₁ S₂ : Finset (TC.Addr L)} (hdisj : Disjoint S₁ S₂)
    (w : TC.Dat k → ℂ) (K₁ K₂ : ℕ) :
    Commute (regCountProj ℛ S₁ w K₁) (regCountProj ℛ S₂ w K₂) := by
  unfold regCountProj
  refine Commute.sum_left _ _ _ fun A₁ _ => Commute.sum_right _ _ _ fun A₂ _ => ?_
  exact commute_regDirWord_of_disjoint ℛ hdisj w

/-- For disjoint `S₁, S₂`, the count projection on `S₁ ∪ S₂` splits as a convolution of the
count projections on `S₁` and `S₂`. -/
theorem regCountProj_union_eq_sum {S₁ S₂ : Finset (TC.Addr L)} (hdisj : Disjoint S₁ S₂)
    (w : TC.Dat k → ℂ) (K : ℕ) :
    regCountProj ℛ (S₁ ∪ S₂) w K =
      ∑ p ∈ (Finset.range (S₁.card + 1) ×ˢ Finset.range (S₂.card + 1)).filter
          (fun p => p.1 + p.2 = K),
        regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2 := by
  unfold regCountProj
  have hrhs : ∑ p ∈ (Finset.range (S₁.card + 1) ×ˢ Finset.range (S₂.card + 1)).filter
          (fun p => p.1 + p.2 = K),
        (∑ A₁ ∈ S₁.powersetCard p.1, regDirWord ℛ S₁ A₁ w) *
          (∑ A₂ ∈ S₂.powersetCard p.2, regDirWord ℛ S₂ A₂ w) =
      ∑ p ∈ (Finset.range (S₁.card + 1) ×ˢ Finset.range (S₂.card + 1)).filter
          (fun p => p.1 + p.2 = K),
        ∑ q ∈ S₁.powersetCard p.1 ×ˢ S₂.powersetCard p.2,
          regDirWord ℛ (S₁ ∪ S₂) (q.1 ∪ q.2) w := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun A₁ hA₁ => Finset.sum_congr rfl fun A₂ hA₂ => ?_
    have hs₁ : A₁ ⊆ S₁ := (Finset.mem_powersetCard.mp hA₁).1
    have hs₂ : A₂ ⊆ S₂ := (Finset.mem_powersetCard.mp hA₂).1
    rw [regDirWord_union_of_disjoint ℛ hdisj w]
    have h1 : (A₁ ∪ A₂) ∩ S₁ = A₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨ha₁ | ha₂, haS⟩
        · exact ha₁
        · exact absurd haS (Finset.disjoint_left.mp hdisj.symm (hs₂ ha₂))
      · intro ha₁; exact ⟨Or.inl ha₁, hs₁ ha₁⟩
    have h2 : (A₁ ∪ A₂) ∩ S₂ = A₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨ha₁ | ha₂, haS⟩
        · exact absurd haS (Finset.disjoint_left.mp hdisj (hs₁ ha₁))
        · exact ha₂
      · intro ha₂; exact ⟨Or.inr ha₂, hs₂ ha₂⟩
    rw [h1, h2]
  rw [hrhs, ← Finset.sum_biUnion]
  · refine Finset.sum_nbij' (fun A => (A ∩ S₁, A ∩ S₂)) (fun q => q.1 ∪ q.2)
      ?_ ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
      rw [Finset.mem_biUnion]
      refine ⟨((A ∩ S₁).card, (A ∩ S₂).card), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hdisjA : Disjoint (A ∩ S₁) (A ∩ S₂) := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hu : A ∩ S₁ ∪ A ∩ S₂ = A := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
        exact ⟨⟨Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right),
          Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩,
          by rw [← Finset.card_union_of_disjoint hdisjA, hu, hcard]⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨p, hp, hqp⟩ := hq
      have hpeq := (Finset.mem_filter.mp hp).2
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqp
      obtain ⟨hs₁, hc₁⟩ := Finset.mem_powersetCard.mp h1
      obtain ⟨hs₂, hc₂⟩ := Finset.mem_powersetCard.mp h2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.union_subset_union hs₁ hs₂, by
        rw [Finset.card_union_of_disjoint (hdisj.mono hs₁ hs₂), hc₁, hc₂, hpeq]⟩
    · intro A hA
      have hsub := (Finset.mem_powersetCard.mp hA).1
      dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨_, _, hqp⟩ := hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqp
      have hs₁ := (Finset.mem_powersetCard.mp h1).1
      have hs₂ := (Finset.mem_powersetCard.mp h2).1
      ext a
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨ha₁ | ha₂, haS⟩
          · exact ha₁
          · exact absurd haS (Finset.disjoint_left.mp hdisj.symm (hs₂ ha₂))
        · intro ha₁; exact ⟨Or.inl ha₁, hs₁ ha₁⟩
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨ha₁ | ha₂, haS⟩
          · exact absurd haS (Finset.disjoint_left.mp hdisj (hs₁ ha₁))
          · exact ha₂
        · intro ha₂; exact ⟨Or.inr ha₂, hs₂ ha₂⟩
    · intro A hA
      have hsub := (Finset.mem_powersetCard.mp hA).1
      dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hrp hrq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hrp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hrq
    exact hpq (Prod.ext
      ((Finset.mem_powersetCard.mp hp1).2.symm.trans (Finset.mem_powersetCard.mp hq1).2)
      ((Finset.mem_powersetCard.mp hp2).2.symm.trans (Finset.mem_powersetCard.mp hq2).2))

/-- Splitting the combined bad-count event `{R < K₁ + K₂ ∨ δ < |K₁ - K₂|}` into the total
upper-count tail `{R < K}` on `S₁ ∪ S₂` and the signed-difference tail `{δ < |K₁ - K₂|}`. -/
theorem sum_regCountProj_pair_le {S₁ S₂ : Finset (TC.Addr L)} (hdisj : Disjoint S₁ S₂)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) (R : ℕ) (δ : ℝ) (v : Ω → ℂ) :
    ∑ p ∈ (Finset.range (S₁.card + 1) ×ˢ Finset.range (S₂.card + 1)).filter
        (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
        (star v ⬝ᵥ ((regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2) *ᵥ v)).re ≤
      (∑ K ∈ (Finset.range ((S₁ ∪ S₂).card + 1)).filter (fun K => R < K),
          (star v ⬝ᵥ (regCountProj ℛ (S₁ ∪ S₂) w K *ᵥ v)).re) +
      (∑ p ∈ (Finset.range (S₁.card + 1) ×ˢ Finset.range (S₂.card + 1)).filter
          (fun p => δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          (star v ⬝ᵥ ((regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2) *ᵥ v)).re) := by
  let S := Finset.range (S₁.card + 1) ×ˢ Finset.range (S₂.card + 1)
  let f : ℕ × ℕ → ℝ := fun p =>
    (star v ⬝ᵥ ((regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2) *ᵥ v)).re
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by
    dsimp [f]
    have h1 := regCountProj_isHermitian ℛ S₁ w p.1
    have h2 := regCountProj_isHermitian ℛ S₂ w p.2
    have hsq1 : regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₁ w p.1 = regCountProj ℛ S₁ w p.1 := by
      simpa using regCountProj_mul_regCountProj ℛ S₁ hw p.1 p.1
    have hsq2 : regCountProj ℛ S₂ w p.2 * regCountProj ℛ S₂ w p.2 = regCountProj ℛ S₂ w p.2 := by
      simpa using regCountProj_mul_regCountProj ℛ S₂ hw p.2 p.2
    have hc := regCountProj_commute_of_disjoint ℛ hdisj w p.1 p.2
    have hprod : (regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2)ᴴ *
        (regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2) =
        regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2 := by
      rw [Matrix.conjTranspose_mul, h1.eq, h2.eq]
      calc (regCountProj ℛ S₂ w p.2 * regCountProj ℛ S₁ w p.1) *
            (regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2)
          = regCountProj ℛ S₂ w p.2 * (regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₁ w p.1) *
              regCountProj ℛ S₂ w p.2 := by simp only [Matrix.mul_assoc]
        _ = regCountProj ℛ S₁ w p.1 * (regCountProj ℛ S₂ w p.2 * regCountProj ℛ S₂ w p.2) := by
              rw [hsq1, ← hc.eq, Matrix.mul_assoc]
        _ = regCountProj ℛ S₁ w p.1 * regCountProj ℛ S₂ w p.2 := by rw [hsq2]
    rw [← hprod, ← LAppSignedLAAux.normSq_mulVec_eq']
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ p ∈ S.filter (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|), f p ≤
      ∑ p ∈ S.filter (fun p => R < p.1 + p.2), f p +
        ∑ p ∈ S.filter (fun p => δ < |(p.1 : ℝ) - (p.2 : ℝ)|), f p := by
    rw [Finset.filter_or]
    exact LAppSignedLAAux.sum_union_le' _ _ hf_nn
  refine h1.trans (add_le_add_left (le_of_eq ?_) _)
  have hun : ∑ K ∈ (Finset.range ((S₁ ∪ S₂).card + 1)).filter (fun K => R < K),
        (star v ⬝ᵥ (regCountProj ℛ (S₁ ∪ S₂) w K *ᵥ v)).re =
      ∑ K ∈ (Finset.range ((S₁ ∪ S₂).card + 1)).filter (fun K => R < K),
        ∑ p ∈ S.filter (fun p => p.1 + p.2 = K), f p := by
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [regCountProj_union_eq_sum ℛ hdisj w K, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [hun, ← Finset.sum_biUnion]
  · congr 1
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hR⟩
      exact ⟨p.1 + p.2, ⟨by rw [Finset.card_union_of_disjoint hdisj]; omega, hR⟩, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨K, ⟨_, hR⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, hR⟩
  · intro K _ K' _ hKK'
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact hKK' ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hp').2)

namespace LAppSignedLAAux

/-- Helper: `sitePermEquiv` on the second factor commutes with `symExtComp` on the first. -/
theorem symExtComp_reindex_of_both {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (O : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ)
    (h1 : ∀ (σ₁ : Equiv.Perm (Fin k₁)) z w₁ w₂ z' w₁' w₂',
      O (z, permEquiv k₁ σ₁ w₁, w₂) (z', permEquiv k₁ σ₁ w₁', w₂') = O (z, w₁, w₂) (z', w₁', w₂'))
    (h2 : ∀ (σ₂ : Equiv.Perm (Fin k₂)) z w₁ w₂ z' w₁' w₂',
      O (z, w₁, permEquiv k₂ σ₂ w₂) (z', w₁', permEquiv k₂ σ₂ w₂') = O (z, w₁, w₂) (z', w₁', w₂')) :
    DoublySitePermInvariant O := by
  dsimp only [DoublySitePermInvariant]
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  constructor
  · exact sitePermInvariant_iff.2 fun σ₁ ⟨z, w₂⟩ w₁ ⟨z', w₂'⟩ w₁' =>
      h1 σ₁ z w₁ w₂ z' w₁' w₂'
  · refine sitePermInvariant_iff.2 fun σ₂ ⟨z, p₁⟩ w₂ ⟨z', p₁'⟩ w₂' => ?_
    change symExtComp (O.reindex e₁ e₁) ((z, permEquiv k₂ σ₂ w₂), p₁)
        ((z', permEquiv k₂ σ₂ w₂'), p₁') =
      symExtComp (O.reindex e₁ e₁) ((z, w₂), p₁) ((z', w₂'), p₁')
    rw [symExtComp_apply, symExtComp_apply]
    have hcb : centerBlock (O.reindex e₁ e₁) (z, permEquiv k₂ σ₂ w₂) (z', permEquiv k₂ σ₂ w₂') =
        centerBlock (O.reindex e₁ e₁) (z, w₂) (z', w₂') := by
      ext x₁ x₁'; exact h2 σ₂ z x₁ w₂ z' x₁' w₂'
    rw [hcb]

theorem symExtComp2_mul_of_both {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (A B : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                  (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ)
    (hA : DoublySitePermInvariant A) :
    symExtComp2 (A * B) = symExtComp2 A * symExtComp2 B := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  have hm₁ : (A * B).reindex e₁ e₁ = A.reindex e₁ e₁ * B.reindex e₁ e₁ := by
    simp only [Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv A B e₁.symm e₁.symm e₁.symm).symm
  have hm₂ : (symExtComp (A.reindex e₁ e₁) * symExtComp (B.reindex e₁ e₁)).reindex e₂ e₂ =
      (symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂ *
        (symExtComp (B.reindex e₁ e₁)).reindex e₂ e₂ := by
    simp only [Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm).symm
  change (symExtComp ((symExtComp ((A * B).reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ =
    (symExtComp ((symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ *
    (symExtComp ((symExtComp (B.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃
  rw [hm₁, symExtComp_mul_of_left hA.1, hm₂, symExtComp_mul_of_left hA.2]
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ e₃.symm e₃.symm e₃.symm).symm

theorem symExtComp2_conjTranspose {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (A : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ) :
    symExtComp2 Aᴴ = (symExtComp2 A)ᴴ := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  change (symExtComp ((symExtComp (Aᴴ.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ =
    ((symExtComp ((symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃)ᴴ
  have h1 : Aᴴ.reindex e₁ e₁ = (A.reindex e₁ e₁)ᴴ := by
    ext p q; simp [Matrix.reindex_apply]
  have h2 : (symExtComp (A.reindex e₁ e₁))ᴴ.reindex e₂ e₂ =
      ((symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂)ᴴ := by
    ext p q; simp [Matrix.reindex_apply]
  rw [h1, symExtComp_conjTranspose, h2, symExtComp_conjTranspose]
  ext p q; simp [Matrix.reindex_apply]

/-- Action of `symExtComp` when the operator acts as `1` on a dummy factor `B` inside the center
`(Z × B) × TP c k`. -/
theorem symExtComp_act_first {Z B c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype B] [DecidableEq B] [Fintype c] [DecidableEq c] {k : ℕ}
    (N : Matrix (Z × QIT.TensorPower c k) (Z × QIT.TensorPower c k) ℂ) :
    symExtComp (Matrix.of fun (p q : (Z × B) × QIT.TensorPower c k) =>
        N (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix B B ℂ) p.1.2 q.1.2) =
      Matrix.of fun (p q : (Z × B) × TensorPowerProfile (c × c) k) =>
        symExtComp N (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix B B ℂ) p.1.2 q.1.2 := by
  ext ⟨⟨z, b⟩, p⟩ ⟨⟨z', b'⟩, p'⟩
  simp only [symExtComp_apply, Matrix.of_apply]
  have hblk : centerBlock (Matrix.of fun (p q : (Z × B) × QIT.TensorPower c k) =>
        N (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix B B ℂ) p.1.2 q.1.2) (z, b) (z', b') =
      (1 : Matrix B B ℂ) b b' • centerBlock N z z' := by
    ext w w'
    simp only [centerBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hleg : ∀ (s : ℂ) (M : Matrix (QIT.TensorPower c k) (QIT.TensorPower c k) ℂ),
      symLegComp (s • M) = s • symLegComp M := fun s M => by
    unfold symLegComp
    have hlift : legLift (s • M) = s • legLift M := by
      ext x y; simp [legLift, Matrix.kroneckerMap_apply, mul_assoc]
    rw [hlift, Matrix.mul_smul, Matrix.smul_mul]
  rw [hblk, hleg, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Action of `symExtComp` when the operator acts as `1` on the tensor-power factor `TP c k`. -/
theorem symExtComp_act_center {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k : ℕ} (M : Matrix Z Z ℂ) :
    symExtComp (M ⊗ₖ (1 : Matrix (QIT.TensorPower c k) (QIT.TensorPower c k) ℂ)) =
      M ⊗ₖ (1 : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ) :=
  symExtComp_kronecker_one M

/-- Helper: `symExtComp2` of `O_pos - O_neg` equals `gaussT2 k₁ k₂ gaussDiff`. -/
theorem symExtComp2_bellDiff {c : Type*} [Fintype c] [DecidableEq c] (k₁ k₂ : ℕ) :
    let O_pos : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
        (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      Matrix.of fun p q => bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
        (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2.2 q.2.2
    let O_neg : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
        (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      Matrix.of fun p q => bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
        (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2.1 q.2.1
    symExtComp2 (O_pos - O_neg) = gaussT2 k₁ k₂ (fun g₁ g₂ => gaussDiff g₁ g₂) := by
  dsimp only
  let O_pos : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
      (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
    Matrix.of fun p q => bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
      (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2.2 q.2.2
  let O_neg : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
      (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
    Matrix.of fun p q => bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
      (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2.1 q.2.1
  let e₁ : (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((c × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (c × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  have hsub : symExtComp2 (O_pos - O_neg) = symExtComp2 O_pos - symExtComp2 O_neg := by
    change (symExtComp ((symExtComp ((O_pos - O_neg).reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
    have hs₁ : (O_pos - O_neg).reindex e₁ e₁ = O_pos.reindex e₁ e₁ - O_neg.reindex e₁ e₁ := rfl
    have hs₂ : ∀ M N : Matrix ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁)
        ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) ℂ,
        symExtComp (M - N) = symExtComp M - symExtComp N := fun M N => by
      have hleg_sub : ∀ P Q : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ,
          symLegComp (P - Q) = symLegComp P - symLegComp Q := fun P Q => by
        unfold symLegComp
        have hlift : legLift (P - Q) = legLift P - legLift Q := by
          ext x y; simp [legLift, Matrix.kroneckerMap_apply, sub_mul]
        rw [hlift, Matrix.mul_sub, Matrix.sub_mul]
      ext ⟨z, p⟩ ⟨z', p'⟩
      simp only [symExtComp_apply, Matrix.sub_apply]
      have hcb : centerBlock (M - N) z z' = centerBlock M z z' - centerBlock N z z' := by
        ext w w'; simp [centerBlock]
      rw [hcb, hleg_sub, Matrix.sub_apply]
    have hs₃ : ∀ M N : Matrix ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂)
        ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) ℂ,
        symExtComp (M - N) = symExtComp M - symExtComp N := fun M N => by
      have hleg_sub : ∀ P Q : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ,
          symLegComp (P - Q) = symLegComp P - symLegComp Q := fun P Q => by
        unfold symLegComp
        have hlift : legLift (P - Q) = legLift P - legLift Q := by
          ext x y; simp [legLift, Matrix.kroneckerMap_apply, sub_mul]
        rw [hlift, Matrix.mul_sub, Matrix.sub_mul]
      ext ⟨z, p⟩ ⟨z', p'⟩
      simp only [symExtComp_apply, Matrix.sub_apply]
      have hcb : centerBlock (M - N) z z' = centerBlock M z z' - centerBlock N z z' := by
        ext w w'; simp [centerBlock]
      rw [hcb, hleg_sub, Matrix.sub_apply]
    rw [hs₁, hs₂]; exact congrArg (fun M => M.reindex e₃ e₃) (hs₃ _ _)
  have hpos : symExtComp2 O_pos =
      Matrix.of fun p q =>
        gaussT k₁ (fun g₁ => (gaussY g₁)ᵀ - 1) (p.1, p.2.1) (q.1, q.2.1) *
          (1 : Matrix (TensorPowerProfile (c × c) k₂) (TensorPowerProfile (c × c) k₂) ℂ) p.2.2 q.2.2 := by
    change (symExtComp ((symExtComp (O_pos.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
    have h1 : symExtComp (O_pos.reindex e₁ e₁) =
        Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) =>
          symExtComp (bellSites k₁) (p.1.1, p.2) (q.1.1, q.2) *
            (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.1.2 q.1.2 :=
      symExtComp_act_first (bellSites k₁)
    rw [h1]
    have heq1 : (Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) =>
          symExtComp (bellSites k₁) (p.1.1, p.2) (q.1.1, q.2) *
            (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.1.2 q.1.2).reindex e₂ e₂ =
        (Matrix.of fun (p q : c × TensorPowerProfile (c × c) k₁) =>
          symExtComp (bellSites k₁) p q) ⊗ₖ
          (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) := by
      ext ⟨⟨z, p₁⟩, w₂⟩ ⟨⟨z', p₁'⟩, w₂'⟩; rfl
    rw [heq1, symExtComp_act_center]
    ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.of_apply, survivor_bell_sum, e₃, Equiv.prodAssoc_symm_apply]
  have hneg : symExtComp2 O_neg =
      Matrix.of fun p q =>
        gaussT k₂ (fun g₂ => (gaussY g₂)ᵀ - 1) (p.1, p.2.2) (q.1, q.2.2) *
          (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ) p.2.1 q.2.1 := by
    change (symExtComp ((symExtComp (O_neg.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
    have heq0 : O_neg.reindex e₁ e₁ =
        (Matrix.of fun (p q : c × QIT.TensorPower c k₂) => bellSites k₂ p q) ⊗ₖ
          (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) := by
      ext ⟨⟨z, w₂⟩, w₁⟩ ⟨⟨z', w₂'⟩, w₁'⟩; rfl
    rw [heq0, symExtComp_act_center]
    have heq2 : ((Matrix.of fun (p q : c × QIT.TensorPower c k₂) => bellSites k₂ p q) ⊗ₖ
          (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ)).reindex e₂ e₂ =
        Matrix.of fun (p q : (c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) =>
          bellSites k₂ (p.1.1, p.2) (q.1.1, q.2) *
            (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ) p.1.2 q.1.2 := by
      ext ⟨⟨z, p₁⟩, w₂⟩ ⟨⟨z', p₁'⟩, w₂'⟩; rfl
    rw [heq2, symExtComp_act_first (Z := c) (B := TensorPowerProfile (c × c) k₁) (bellSites k₂)]
    ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, survivor_bell_sum,
      e₃, Equiv.prodAssoc_symm_apply]
  rw [hsub, hpos, hneg]
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, gaussT2, gaussTs2]
  have hY : ∀ g₁ g₂ : c × c → ℂ,
      gaussDiff g₁ g₂ z z' = ((gaussY g₁)ᵀ - 1) z z' - ((gaussY g₂)ᵀ - 1) z z' := fun g₁ g₂ => by
    simp only [gaussDiff, gaussY, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.transpose_apply, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have hint_Y : ∀ (k : ℕ), GaussTsIntegrable k (fun g : c × c → ℂ => ((gaussY g)ᵀ - 1) z z') :=
    fun k => by
      have hcont : Continuous fun g : c × c → ℂ => ((gaussY g)ᵀ - 1) z z' := by
        simp only [Matrix.sub_apply, Matrix.transpose_apply, gaussY_apply, gaussD_apply]
        fun_prop
      refine gaussTsIntegrable_of_norm_le_poly hcont.aestronglyMeasurable
        (C := (Fintype.card c : ℝ)⁻¹ + 1) (m := 1) fun g => ?_
      have h1 : ‖(gaussY g)ᵀ z z'‖ ≤ (Fintype.card c : ℝ)⁻¹ * gaussNormSq g := by
        rw [Matrix.transpose_apply, gaussY_apply, norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          ((norm_entry_le' _ _ _).trans (norm_gaussD_le_gaussNormSq g))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      have h2 : ‖(1 : Matrix c c ℂ) z z'‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> norm_num
      have hgn : 0 ≤ gaussNormSq g := gaussNormSq_nonneg g
      have hc : (0 : ℝ) ≤ (Fintype.card c : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc ‖((gaussY g)ᵀ - 1) z z'‖ ≤ ‖(gaussY g)ᵀ z z'‖ + ‖(1 : Matrix c c ℂ) z z'‖ :=
            norm_sub_le _ _
        _ ≤ (Fintype.card c : ℝ)⁻¹ * gaussNormSq g + 1 := add_le_add h1 h2
        _ ≤ ((Fintype.card c : ℝ)⁻¹ + 1) * (1 + gaussNormSq g) ^ 1 := by
            rw [pow_one]; nlinarith
  have hi1 : Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
      (((gaussY g.1)ᵀ - 1) z z' * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))
      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) :=
    (hint_Y k₁ p₁ p₁').mul_prod (integrable_gaussQ_mul_conj k₂ p₂ p₂')
  have hi2 : Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
      (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (((gaussY g.2)ᵀ - 1) z z' * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))))
      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) :=
    (integrable_gaussQ_mul_conj k₁ p₁ p₁').mul_prod (hint_Y k₂ p₂ p₂')
  have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
      gaussDiff g.1 g.2 z z' * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
      fun g =>
        (((gaussY g.1)ᵀ - 1) z z' * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
          (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) -
        (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
          (((gaussY g.2)ᵀ - 1) z z' * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) :=
    funext fun g => by rw [hY g.1 g.2]; ring
  rw [heq, integral_sub hi1 hi2, integral_prod _ hi1, integral_prod _ hi2]
  simp_rw [integral_const_mul, integral_gaussQ_mul_conj k₂ p₂ p₂', integral_mul_const,
    integral_gaussQ_mul_conj k₁ p₁ p₁', gaussT_apply, Matrix.one_apply]
  ring

/-- Helper: `symExtComp2` of `1 ⊗ (siteCountProj w K₁ ⊗ siteCountProj w K₂)`. -/
theorem symExtComp2_siteCountProj2 {c : Type*} [Fintype c] [DecidableEq c]
    (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ) :
    let O : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
        (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      (1 : Matrix c c ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)
    symExtComp2 O = (1 : Matrix c c ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂) := by
  dsimp only
  let e₁ : (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((c × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (c × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  change (symExtComp ((symExtComp (((1 : Matrix c c ℂ) ⊗ₖ
    (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)).reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
  have h1 : ((1 : Matrix c c ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)).reindex e₁ e₁ =
      ((1 : Matrix (c × QIT.TensorPower c k₂) (c × QIT.TensorPower c k₂) ℂ) ⊗ₖ
        siteCountProj k₁ w K₁) *
      (Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) =>
        (1 : Matrix c c ℂ) p.1.1 q.1.1 * siteCountProj k₂ w K₂ p.1.2 q.1.2 *
          (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2 q.2) := by
    ext ⟨⟨z, w₂⟩, w₁⟩ ⟨⟨z', w₂'⟩, w₁'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      e₁, Equiv.symm_trans_apply, Equiv.prodAssoc_apply, Equiv.symm_symm,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Equiv.refl_symm, Equiv.refl_apply,
      ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hz : z = z' <;> by_cases hw2 : w₂ = w₂' <;> by_cases hw1 : w₁ = w₁' <;>
      simp [hz, hw2, hw1]
  rw [h1, symExtComp_mul_of_left (sitePermInvariant_kronecker_siteCountProj k₁ w K₁),
    symExtComp_kronecker_siteCountProj k₁ w K₁]
  have hmid : symExtComp (Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) =>
      (1 : Matrix c c ℂ) p.1.1 q.1.1 * siteCountProj k₂ w K₂ p.1.2 q.1.2 *
        (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2 q.2) =
      ((1 : Matrix c c ℂ) ⊗ₖ siteCountProj k₂ w K₂) ⊗ₖ
        (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ) :=
    symExtComp_act_center ((1 : Matrix c c ℂ) ⊗ₖ siteCountProj k₂ w K₂)
  rw [hmid]
  have h2 : (((1 : Matrix (c × QIT.TensorPower c k₂) (c × QIT.TensorPower c k₂) ℂ) ⊗ₖ
        countProj k₁ w K₁) *
      (((1 : Matrix c c ℂ) ⊗ₖ siteCountProj k₂ w K₂) ⊗ₖ
        (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ))).reindex e₂ e₂ =
      ((1 : Matrix (c × TensorPowerProfile (c × c) k₁) (c × TensorPowerProfile (c × c) k₁) ℂ) ⊗ₖ
        siteCountProj k₂ w K₂) *
      (Matrix.of fun (p q : (c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) =>
        (1 : Matrix c c ℂ) p.1.1 q.1.1 * countProj k₁ w K₁ p.1.2 q.1.2 *
          (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2 q.2) := by
    ext ⟨⟨z, p₁⟩, w₂⟩ ⟨⟨z', p₁'⟩, w₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      e₂, Equiv.symm_trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Equiv.refl_symm, Equiv.refl_apply,
      ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hz : z = z' <;> by_cases hp1 : p₁ = p₁' <;> by_cases hw2 : w₂ = w₂' <;>
      simp [hz, hp1, hw2] <;> ring
  rw [h2, symExtComp_mul_of_left (sitePermInvariant_kronecker_siteCountProj k₂ w K₂),
    symExtComp_kronecker_siteCountProj k₂ w K₂,
    show (Matrix.of fun (p q : (c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) =>
        (1 : Matrix c c ℂ) p.1.1 q.1.1 * countProj k₁ w K₁ p.1.2 q.1.2 *
          (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2 q.2) =
      ((1 : Matrix c c ℂ) ⊗ₖ countProj k₁ w K₁) ⊗ₖ
        (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) from rfl,
    symExtComp_act_center ((1 : Matrix c c ℂ) ⊗ₖ countProj k₁ w K₁)]
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e₃, Equiv.prodAssoc_symm_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hz : z = z' <;> by_cases hp1 : p₁ = p₁' <;> by_cases hp2 : p₂ = p₂' <;>
    simp [hz, hp1, hp2] <;> ring

/-- Lifting `sitesLens ℛ p` on `1` gives `regPresProj ℛ (Finset.univ.image p)`. -/
theorem sitesLens_op_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p →
      (sitesLens ℛ p).op 1 = regPresProj ℛ (Finset.univ.image p)
  | 0, p, _ => by
      change (LAppCountsAAux.unitLens (Ω := Ω)).op (1 : Matrix PUnit PUnit ℂ) = regPresProj ℛ ∅
      rw [LAppCountsAAux.unitLens_op_one]
      simp [regPresProj]
  | m + 1, p, hp => by
      have hp' : Function.Injective (fun t : Fin m => p t.succ) :=
        fun _ _ h => Fin.succ_injective _ (hp h)
      have h0 : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht; exact Fin.succ_ne_zero t (hp ht)
      have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩; exact Fin.cases (Or.inl rfl) (fun t' => Or.inr ⟨t', rfl⟩) t
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t'.succ, rfl⟩
      rw [sitesLens]
      refine (congrArg _ (show (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) m) _ ℂ) =
          (1 : Matrix (TC.Dat k) _ ℂ) ⊗ₖ (1 : Matrix (QIT.TensorPower (TC.Dat k) m) _ ℂ) from
          Matrix.one_kronecker_one.symm)).trans ?_
      refine (TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hp')
          (indep_sitesLens ℛ _ fun t h => Fin.succ_ne_zero t (hp h.symm)) _ _).trans ?_
      rw [sitesLens_op_one ℛ _ hp', himg, regPresProj, regPresProj,
        Finset.noncommProd_insert_of_notMem _ _ _ _ h0]
      rfl

/-- Lifting `sitesLens ℛ p` on `siteProjWord m w f` gives `regDirWord`. -/
theorem sitesLens_op_siteProjWord {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (w : TC.Dat k → ℂ) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p → ∀ (f : Fin m → Bool),
      (sitesLens ℛ p).op (siteProjWord m w f) =
        regDirWord ℛ (Finset.univ.image p)
          ((Finset.univ.filter fun t : Fin m => f t = true).image p) w
  | 0, p, _, f => by
      have h1 : siteProjWord 0 w f = 1 := by
        ext a b; cases a; cases b
        simp only [siteProjWord, Matrix.of_apply, Fin.prod_univ_zero]
        change (1 : ℂ) = (1 : Matrix PUnit PUnit ℂ) PUnit.unit PUnit.unit
        simp [Matrix.one_apply_eq]
      rw [h1, sitesLens]
      change (LAppCountsAAux.unitLens (Ω := Ω)).op (1 : Matrix PUnit PUnit ℂ) = _
      rw [LAppCountsAAux.unitLens_op_one]
      have hemp : (Finset.univ.image p : Finset (TC.Addr L)) = ∅ := by simp
      rw [hemp]; simp [regDirWord]
  | m + 1, p, hp, f => by
      have hp' : Function.Injective (fun t : Fin m => p t.succ) :=
        fun _ _ h => Fin.succ_injective _ (hp h)
      have h0 : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht; exact Fin.succ_ne_zero t (hp ht)
      have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩; exact Fin.cases (Or.inl rfl) (fun t' => Or.inr ⟨t', rfl⟩) t
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t'.succ, rfl⟩
      have hsplit : siteProjWord (m + 1) w f =
          (if f 0 then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)) ⊗ₖ
            siteProjWord m w (fun t => f t.succ) := by
        ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
        simp only [siteProjWord, Matrix.of_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]
        rfl
      rw [sitesLens, hsplit]
      refine (TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hp')
          (indep_sitesLens ℛ _ fun t h => Fin.succ_ne_zero t (hp h.symm)) _ _).trans ?_
      rw [sitesLens_op_siteProjWord ℛ w _ hp',
        show regDirWord ℛ (Finset.univ.image p)
            ((Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p) w =
          ℛ.op1 (p 0) (if p 0 ∈ (Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p
            then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)) *
          (Finset.univ.image fun t : Fin m => p t.succ).noncommProd
            (fun a => ℛ.op1 a (if a ∈ (Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p
              then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
            (fun x _ y _ hxy => ℛ.op1_commute hxy _ _) by
          rw [regDirWord, himg, Finset.noncommProd_insert_of_notMem _ _ _ _ h0]]
      congr 1
      · congr 1
        have hmem0 : p 0 ∈ (Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p ↔
            f 0 = true := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht, hpt⟩ => by rwa [← hp hpt], fun h => ⟨0, h, rfl⟩⟩
        by_cases hf0 : f 0 = true <;> simp [hf0, hmem0]
      · refine Finset.noncommProd_congr rfl (fun a ha => ?_)
          (fun x _ y _ hxy => ℛ.op1_commute hxy _ _)
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp ha
        have hmem : p t.succ ∈ (Finset.univ.filter fun s : Fin (m + 1) => f s = true).image p ↔
            p t.succ ∈ (Finset.univ.filter fun s : Fin m => f s.succ = true).image
              (fun s => p s.succ) := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hps⟩ => ⟨t, by rwa [hp hps] at hs, rfl⟩,
            fun ⟨s, hs, hps⟩ => ⟨s.succ, hs, hps⟩⟩
        simp only [hmem]

/-- Lifting `sitesLens ℛ p` on `siteCountProj m w K` gives `regCountProj`. -/
theorem sitesLens_op_siteCountProj {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1)
    {m : ℕ} (p : Fin m → TC.Addr L) (hp : Function.Injective p) (K : ℕ) :
    (sitesLens ℛ p).op (siteCountProj m w K) =
      regCountProj ℛ (Finset.univ.image p) w K := by
  rw [siteCountProj_eq_sum_siteProjWord m hw K, TC.Lens.op_sum, regCountProj]
  refine Finset.sum_nbij'
    (fun f => (Finset.univ.filter fun t : Fin m => f t = true).image p)
    (fun A => fun t : Fin m => decide (p t ∈ A)) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.image_subset_image (Finset.subset_univ _), by
      rw [Finset.card_image_of_injective _ hp, hf.2]⟩
  · intro A hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have himg : (Finset.univ.filter fun t : Fin m => decide (p t ∈ A) = true).image p = A := by
      ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro ha; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (hsub ha); exact ⟨t, ha, rfl⟩
    rw [← Finset.card_image_of_injective _ hp, himg, hcard]
  · intro f _; funext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f t = true
    · simp [h, show ∃ s, f s = true ∧ p s = p t from ⟨t, h, rfl⟩]
    · simp only [h, decide_eq_false_iff_not, not_exists, not_and, Bool.false_eq_true, iff_false]
      intro s hs hps; exact h (by rwa [← hp hps])
  · intro A hA
    have hsub := (Finset.mem_powersetCard.mp hA).1
    ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    exact ⟨fun ⟨_, ht, he⟩ => he ▸ ht,
      fun ha => let ⟨t, _, ht⟩ := Finset.mem_image.mp (hsub ha); ⟨t, ht ▸ ha, ht⟩⟩
  · intro f _; exact sitesLens_op_siteProjWord ℛ w p hp f

/-- Lifting `sitesLens ℛ p` on `siteSum m A` gives `∑ t, ℛ.op1 (p t) A`. -/
theorem sitesLens_op_siteSum {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (A : CMatrix (TC.Dat k)) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p →
      (sitesLens ℛ p).op (siteSum m A) = ∑ t : Fin m, ℛ.op1 (p t) A *
        regPresProj ℛ (Finset.univ.image p)
  | 0, p, _ => by
      simp [sitesLens, siteSum]
  | m + 1, p, hp => by
      have hp' : Function.Injective (fun t : Fin m => p t.succ) :=
        fun _ _ h => Fin.succ_injective _ (hp h)
      have hind := indep_sitesLens ℛ (fun t : Fin m => p t.succ)
        fun t h => Fin.succ_ne_zero t (hp h.symm)
      have hs := sitesLens_lawful ℛ (fun t : Fin m => p t.succ) hp'
      have h0 : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht; exact Fin.succ_ne_zero t (hp ht)
      have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩; exact Fin.cases (Or.inl rfl) (fun t' => Or.inr ⟨t', rfl⟩) t
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t'.succ, rfl⟩
      have hsum : siteSum (m + 1) A = A ⊗ₖ 1 + 1 ⊗ₖ siteSum m A := by
        ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
        simp only [siteSum, Matrix.sum_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
          Fin.sum_univ_succ, siteOp_apply]
        congr 1
        · by_cases ha : a' = b'
          · subst ha
            simp [Fin.forall_fin_succ]
          · have hne : ¬ ∀ s : Fin m,
                tensorPowerEquiv m a' s = tensorPowerEquiv m b' s :=
              fun h => ha ((tensorPowerEquiv m).injective (funext h))
            simp [Fin.forall_fin_succ, ha, hne]
        · rw [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hab : a₀ = b₀
          · subst hab; simp [Fin.forall_fin_succ, siteOp_apply]
          · simp [Fin.forall_fin_succ, hab, (Fin.succ_ne_zero t).symm]
      rw [sitesLens, hsum]
      refine (TC.Lens.op_add _ _ _).trans ?_
      change ((ℛ.lens (p 0)).pair (sitesLens ℛ fun t => p t.succ)).op (A ⊗ₖ 1) +
          ((ℛ.lens (p 0)).pair (sitesLens ℛ fun t => p t.succ)).op (1 ⊗ₖ siteSum m A) = _
      rw [TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) hs hind A 1,
        TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) hs hind 1 (siteSum m A),
        sitesLens_op_one ℛ _ hp', sitesLens_op_siteSum ℛ A _ hp',
        Fin.sum_univ_succ,
        show regPresProj ℛ (Finset.univ.image p) =
          ℛ.op1 (p 0) 1 * regPresProj ℛ (Finset.univ.image fun t : Fin m => p t.succ) by
          rw [regPresProj, himg, Finset.noncommProd_insert_of_notMem _ _ _ _ h0]; rfl,
        show (ℛ.lens (p 0)).op A = ℛ.op1 (p 0) A from rfl,
        show (ℛ.lens (p 0)).op 1 = ℛ.op1 (p 0) 1 from rfl, Finset.mul_sum]
      congr 1
      · rw [← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.mul_one]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hcomm : Commute (ℛ.op1 (p 0) 1) (ℛ.op1 (p t.succ) A) :=
          ℛ.op1_commute (fun h => Fin.succ_ne_zero t (hp h.symm)) 1 A
        rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]

/-- Lifting `centerSitesLens ℛ Y p` on `bellSites m` gives `Ssum ℛ Y (image p) * regPresProj`. -/
theorem centerSitesLens_op_bellSites {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {Y : TC.Addr L} {m : ℕ} (p : Fin m → TC.Addr L)
    (hp : Function.Injective p) (hY : ∀ t, Y ≠ p t) :
    (centerSitesLens ℛ Y p).op (bellSites m) =
      Ssum ℛ Y (Finset.univ.image p) * regPresProj ℛ (Finset.univ.image p) := by
  have hind := indep_sitesLens ℛ p hY
  have hs := sitesLens_lawful ℛ p hp
  unfold bellSites
  rw [TC.Lens.op_smul, TC.Lens.op_sum]
  simp_rw [TC.Lens.op_sum, centerSitesLens, TC.Lens.op_pair_kronecker (ℛ.lawful Y) hs hind,
    sitesLens_op_siteSum ℛ _ p hp, Finset.mul_sum, ← Matrix.mul_assoc]
  have hswap : ∑ i : TC.Dat k, ∑ j : TC.Dat k, ∑ t : Fin m,
        ℛ.op1 Y (Matrix.single i j 1) * ℛ.op1 (p t) (Matrix.single i j 1) *
          regPresProj ℛ (Finset.univ.image p) =
      ∑ t : Fin m, (∑ i : TC.Dat k, ∑ j : TC.Dat k,
        ℛ.op1 Y (Matrix.single i j 1) * ℛ.op1 (p t) (Matrix.single i j 1)) *
          regPresProj ℛ (Finset.univ.image p) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, ∑ t, _
        = ∑ j, ∑ t, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ j, ∑ i, _ := Finset.sum_comm
      _ = ∑ t, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [show ∀ M : CMatrix (TC.Dat k), (ℛ.lens Y).op M = ℛ.op1 Y M from fun _ => rfl]
  rw [hswap, ← Finset.sum_mul, ← smul_mul_assoc, Finset.smul_sum,
    show Ssum ℛ Y (Finset.univ.image p) = ∑ t : Fin m, ℛ.bellAt Y (p t) from
      Finset.sum_image fun _ _ _ _ h => hp h]
  congr 1; refine Finset.sum_congr rfl fun t _ => ?_
  rw [TC.Regs.bellAt]
  have hbp : LC.bellProj (TC.Dat k) = (Fintype.card (TC.Dat k) : ℂ)⁻¹ •
      ∑ i : TC.Dat k, ∑ j : TC.Dat k, Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    rw [LC.bellProj_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hx : x₁ = x₂
    · by_cases hy : y₁ = y₂
      · subst hx; subst hy
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single y₁]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg fun h => hy h.2]
        have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            (if a = x₁ ∧ b = y₁ then (1 : ℂ) else 0) *
              (if a = x₂ ∧ b = y₂ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            by_cases h1 : a = x₁ ∧ b = y₁
            · rw [if_pos h1, one_mul, if_neg fun h2 => hy (h1.2.symm.trans h2.2)]
            · rw [if_neg h1, zero_mul]
        rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x₁ ∧ b = y₁ then (1 : ℂ) else 0) *
            (if a = x₂ ∧ b = y₂ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x₁ ∧ b = y₁
          · rw [if_pos h1, one_mul, if_neg fun h2 => hx (h1.1.symm.trans h2.1)]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  rw [hbp]
  change _ = ((ℛ.lens Y).pair (ℛ.lens (p t))).op _
  rw [TC.Lens.op_smul, TC.Lens.op_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [TC.Lens.op_sum]
  refine Finset.sum_congr rfl fun j _ =>
    (TC.Lens.op_pair_kronecker (ℛ.lawful Y) (ℛ.lawful (p t)) (ℛ.indep Y (p t) (hY t)) _ _).symm

/-- Slice a vector `v : Ω → ℂ` along the fibers of a lawful lens `ℓ : TC.Lens Ω V`. -/
def lensFiber {Ω V : Type*} (ℓ : TC.Lens Ω V) (v₀ : V) : Type _ :=
  {z : Ω // ℓ.get z = some v₀}

def lensSlice {Ω V : Type*} (ℓ : TC.Lens Ω V) (v₀ : V) (v : Ω → ℂ) (z : lensFiber ℓ v₀) : V → ℂ :=
  fun x => v (ℓ.set z.1 x)

theorem sum_lensSlice_quad {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (v₀ : V) (O : Matrix V V ℂ) (v : Ω → ℂ) :
    (∑ z ∈ Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀),
      star (fun x => v (ℓ.set z x)) ⬝ᵥ (O *ᵥ fun x => v (ℓ.set z x))) =
      star v ⬝ᵥ (ℓ.op O *ᵥ v) := by
  let fib := Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀)
  let pres := Finset.univ.filter (fun ω : Ω => (ℓ.get ω).isSome = true)
  have hrhs : star v ⬝ᵥ (ℓ.op O *ᵥ v) =
      ∑ ω ∈ pres, ∑ ω' ∈ pres, star (v ω) * (ℓ.op O ω ω' * v ω') := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω => (ℓ.get ω).isSome = true)]
    have hz1 : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ (ℓ.get ω).isSome = true),
        ∑ ω' : Ω, star (v ω) * (ℓ.op O ω ω' * v ω') = 0 :=
      Finset.sum_eq_zero fun ω hω => Finset.sum_eq_zero fun ω' _ => by
        have hn : ℓ.get ω = none := by
          cases hg : ℓ.get ω <;> simp_all
        simp [TC.Lens.op_apply, TC.Lens.link, hn]
    rw [hz1, add_zero]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω' : Ω => (ℓ.get ω').isSome = true)]
    have hz2 : ∑ ω' ∈ Finset.univ.filter (fun ω' : Ω => ¬ (ℓ.get ω').isSome = true),
        star (v ω) * (ℓ.op O ω ω' * v ω') = 0 :=
      Finset.sum_eq_zero fun ω' hω' => by
        have hn : ℓ.get ω' = none := by
          cases hg : ℓ.get ω' <;> simp_all
        simp [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hn]
    rw [hz2, add_zero]
  rw [hrhs]
  have hbij : ∑ ω ∈ pres, ∑ ω' ∈ pres, star (v ω) * (ℓ.op O ω ω' * v ω') =
      ∑ p ∈ fib ×ˢ (Finset.univ : Finset V),
        ∑ q ∈ fib ×ˢ (Finset.univ : Finset V),
          star (v (ℓ.set p.1 p.2)) * (ℓ.op O (ℓ.set p.1 p.2) (ℓ.set q.1 q.2) * v (ℓ.set q.1 q.2)) := by
    refine Finset.sum_nbij' (fun ω => (ℓ.set ω v₀, (ℓ.get ω).getD v₀))
      (fun p => ℓ.set p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro ω hω
      have hne : ∃ x, ℓ.get ω = some x := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      obtain ⟨x, hx⟩ := hne
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [hℓ.get_set, hx]⟩, Finset.mem_univ _⟩
    · intro p hp
      have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hℓ.get_set, hz]⟩
    · intro ω hω
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      simp only [hx, Option.getD_some, hℓ.set_set, hℓ.set_get ω x hx]
    · intro p hp
      have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      ext
      · simp only [hℓ.set_set, hℓ.set_get p.1 v₀ hz]
      · simp [hℓ.get_set, hz]
    · intro ω hω
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      have hset : ℓ.set (ℓ.set ω v₀) ((ℓ.get ω).getD v₀) = ω := by
        simp only [hx, Option.getD_some, hℓ.set_set, hℓ.set_get ω x hx]
      rw [hset]
      refine Finset.sum_nbij' (fun ω' => (ℓ.set ω' v₀, (ℓ.get ω').getD v₀))
        (fun q => ℓ.set q.1 q.2) ?_ ?_ ?_ ?_ ?_
      · intro ω' hω'
        obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω').2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [hℓ.get_set, hx']⟩, Finset.mem_univ _⟩
      · intro q hq
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hℓ.get_set, hz]⟩
      · intro ω' hω'
        obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω').2
        simp only [hx', Option.getD_some, hℓ.set_set, hℓ.set_get ω' x' hx']
      · intro q hq
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        ext
        · simp only [hℓ.set_set, hℓ.set_get q.1 v₀ hz]
        · simp [hℓ.get_set, hz]
      · intro ω' hω'
        obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω').2
        simp only [hx', Option.getD_some, hℓ.set_set, hℓ.set_get ω' x' hx']
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hgz := (Finset.mem_filter.mp hz).2
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun x' _ => ?_
    have hlink : ℓ.link (ℓ.set z x) (ℓ.set z x') = some (x, x') := by
      simp only [TC.Lens.link, hℓ.get_set z x, hℓ.get_set z x', Option.map_some, hℓ.set_set, hgz,
        hℓ.set_get z v₀ hgz, ↓reduceIte]
    rw [TC.Lens.op_apply, hlink, Option.elim_some]
  · intro z' hz' hne
    have hgz' := (Finset.mem_filter.mp hz').2
    refine Finset.sum_eq_zero fun x' _ => ?_
    have hlink : ℓ.link (ℓ.set z x) (ℓ.set z' x') = none := by
      rw [TC.Lens.link, hℓ.get_set z x, hℓ.get_set z' x', hgz, hgz']
      simp only [Option.map_some, Option.bind_some, hℓ.set_set]
      rw [if_neg]
      intro heq
      apply hne
      calc z' = ℓ.set (ℓ.set z' x') v₀ := by rw [hℓ.set_set, hℓ.set_get z' v₀ hgz']
        _ = ℓ.set (ℓ.set z x') v₀ := by rw [← heq]
        _ = z := by rw [hℓ.set_set, hℓ.set_get z v₀ hgz]
    rw [TC.Lens.op_apply, hlink, Option.elim_none, zero_mul, mul_zero]
  · intro h; exact absurd hz h

/-- `Q₁ * Q₂` is a Hermitian idempotent when `S₁, S₂` are disjoint and `w` is unit. -/
theorem regCountProj_pair_isHermitian_idem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {S₁ S₂ : Finset (TC.Addr L)} (hdisj : Disjoint S₁ S₂)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) (K₁ K₂ : ℕ) :
    let Q := regCountProj ℛ S₁ w K₁ * regCountProj ℛ S₂ w K₂
    Q.IsHermitian ∧ Q * Q = Q := by
  dsimp only
  have h1 := regCountProj_isHermitian ℛ S₁ w K₁
  have h2 := regCountProj_isHermitian ℛ S₂ w K₂
  have hsq1 : regCountProj ℛ S₁ w K₁ * regCountProj ℛ S₁ w K₁ = regCountProj ℛ S₁ w K₁ := by
    simpa using regCountProj_mul_regCountProj ℛ S₁ hw K₁ K₁
  have hsq2 : regCountProj ℛ S₂ w K₂ * regCountProj ℛ S₂ w K₂ = regCountProj ℛ S₂ w K₂ := by
    simpa using regCountProj_mul_regCountProj ℛ S₂ hw K₂ K₂
  have hc := regCountProj_commute_of_disjoint ℛ hdisj w K₁ K₂
  exact ⟨by show (regCountProj ℛ S₁ w K₁ * regCountProj ℛ S₂ w K₂)ᴴ = _
            rw [Matrix.conjTranspose_mul, h1.eq, h2.eq, hc.eq],
         by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (regCountProj ℛ S₂ w K₂), ← hc.eq,
              Matrix.mul_assoc, hsq2, ← Matrix.mul_assoc, hsq1]⟩

/-- Helper: `‖ℛ.op1 Y 1‖ ≤ 1`. -/
theorem norm_op1_one_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) : ‖ℛ.op1 Y 1‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hH : (ℛ.op1 Y 1).IsHermitian := ℛ.op1_isHermitian Y Matrix.isHermitian_one
  have hsq : ℛ.op1 Y 1 * ℛ.op1 Y 1 = ℛ.op1 Y 1 := by rw [← ℛ.op1_mul, Matrix.mul_one]
  have hle : ℛ.op1 Y 1 ≤ 1 := by
    rw [Matrix.le_iff, show (1 - ℛ.op1 Y 1) = (1 - ℛ.op1 Y 1)ᴴ * (1 - ℛ.op1 Y 1) by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq, sub_self, sub_zero]]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [TC.sum_norm_sq_mulVec_eq, hH.eq, hsq]
  simpa using TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v

/-- Helper: `ℛ.bellAt Y a = ℛ.bellAt Y a * ℛ.op1 Y 1` for `Y ≠ a`. -/
theorem bellAt_mul_op1_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {Y a : TC.Addr L} (hYa : Y ≠ a) :
    ℛ.bellAt Y a * ℛ.op1 Y 1 = ℛ.bellAt Y a := by
  rw [TC.Regs.bellAt, ℛ.op2_mul_op1_left hYa, Matrix.one_kronecker_one, Matrix.mul_one]

/-- Helper: `regCountProj` commutes with `ℛ.op1 Y 1` when `Y ∉ S`. -/
theorem commute_regCountProj_op1_of_notMem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {S : Finset (TC.Addr L)} {Y : TC.Addr L} (hY : Y ∉ S)
    (w : TC.Dat k → ℂ) (K : ℕ) (M : CMatrix (TC.Dat k)) :
    Commute (regCountProj ℛ S w K) (ℛ.op1 Y M) :=
  regCountProj_commute_op1 ℛ S hY w K M

end LAppSignedLAAux

set_option maxHeartbeats 800000 in
/-- **Abstract squared-norm bound on signed Bell sums from pair count tails** (operator form of
`eq_signed` + `eq_signed_sq_tail`, for `LAppSignedL.costtwo_L` and `LAppSignedF.costtwo_F`):
for a family of vectors `ξ ω` supported on `S_pos ω ∪ S_neg ω` (`ω ∈ G`) and bounded operators
`B ω` (`‖B ω‖ ≤ C_B`) commuting with all single-register operators on `S_pos ω ∪ S_neg ω`,
the factor `C_B²` enters **only** the exponentially small tail term. -/
theorem signedBellSum_sq_le_of_tails {ι : Type*} (Y : TC.Addr L)
    (S_pos S_neg : ι → Finset (TC.Addr L)) (G : Finset ι)
    (hdisj : ∀ ω ∈ G, Disjoint (S_pos ω) (S_neg ω))
    (hY : ∀ ω ∈ G, Y ∉ S_pos ω ∧ Y ∉ S_neg ω)
    (ξ : ι → Ω → ℂ)
    (hsupp : ∀ ω ∈ G, regPresProj ℛ (S_pos ω ∪ S_neg ω) *ᵥ ξ ω = ξ ω)
    (B : ι → Matrix Ω Ω ℂ) {C_B : ℝ} (hCB : 0 ≤ C_B)
    (hB_norm : ∀ ω ∈ G, ‖B ω‖ ≤ C_B)
    (hB_comm : ∀ ω ∈ G, ∀ addr ∈ S_pos ω ∪ S_neg ω, ∀ A : CMatrix (TC.Dat k),
      Commute (B ω) (ℛ.op1 addr A))
    {r_scale c₁ u₀ c₂ : ℝ} (hr : (2 : ℝ) ^ k ≤ r_scale) (hc₁ : 0 ≤ c₁)
    (hu₀ : 1 ≤ u₀) (hc₂ : 0 ≤ c₂)
    (hcount : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet (TC.Dat k),
      let n : ℝ := (2 : ℝ) ^ k
      let w : TC.Dat k → ℂ := star (WithLp.ofLp z)
      let R : ℕ := ⌊c₁ * u * r_scale⌋₊
      let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
      ∑ ω ∈ G,
        ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          (star (ξ ω) ⬝ᵥ
            ((regCountProj ℛ (S_pos ω) w p.1 * regCountProj ℛ (S_neg ω) w p.2) *ᵥ ξ ω)).re ≤
        c₂ * Real.exp (-(6 * u * n))) :
    let n : ℝ := (2 : ℝ) ^ k
    let a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / n)
    ∑ ω ∈ G, ∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ (B ω *ᵥ ξ ω)) x‖ ^ 2 ≤
      (a * u₀) ^ 2 * (∑ ω ∈ G, ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2) +
        96 * (c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 *
          Real.exp (-(u₀ * n / 2)) := by
  classical
  dsimp only
  set n : ℝ := (2 : ℝ) ^ k
  have hcard_dat : (Fintype.card (TC.Dat k) : ℝ) = n := by
    rw [TC.card_dat]; simp [n]
  have hn1 : 1 ≤ n := by
    show (1 : ℝ) ≤ (2 : ℝ) ^ k
    exact one_le_pow₀ (by norm_num)
  have hr_pos : 0 < r_scale := lt_of_lt_of_le (by linarith) hr
  set a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / n)
  have ha_pos : 0 < a := by positivity
  -- Commutation helper: `B ω` commutes with `regPresProj` and `regCountProj` on subsets of `S_pos ω ∪ S_neg ω`.
  have hB_comm_pres : ∀ ω ∈ G, Commute (B ω) (regPresProj ℛ (S_pos ω ∪ S_neg ω)) := fun ω hω => by
    unfold regPresProj
    exact Finset.noncommProd_commute _ _ _ _ fun addr ha => hB_comm ω hω addr ha 1
  have hB_comm_cnt : ∀ ω ∈ G, ∀ S ⊆ S_pos ω ∪ S_neg ω, ∀ w K,
      Commute (B ω) (regCountProj ℛ S w K) := fun ω hω S hS w K => by
    unfold regCountProj
    refine Commute.sum_right _ _ _ fun A _ => ?_
    unfold regDirWord
    exact Finset.noncommProd_commute _ _ _ _ fun addr ha => hB_comm ω hω addr (hS ha) _
  -- Helper: per-`ω` reduction to `gaussNu2` via `exists_symExt2_vector` + `norm_gaussT2_mulVec_sq_le`.
  have hper_ω : ∀ ω ∈ G,
      let k₁ := (S_pos ω).card
      let k₂ := (S_neg ω).card
      let η' := ℛ.op1 Y 1 *ᵥ (B ω *ᵥ ξ ω)
      ∃ (Iω : Finset Ω)
        (ψ : Ω → ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) ×
            (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)) →
          TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
            TensorPowerProfile (TC.Dat k × TC.Dat k) k₂ → ℂ),
        (∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ (B ω *ᵥ ξ ω)) x‖ ^ 2 ≤
          ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂(∑ z ∈ Iω, ∑ α, gaussNu2 k₁ k₂ (ψ z α))) ∧
        ((∑ z ∈ Iω, ∑ α, gaussNu2 k₁ k₂ (ψ z α)).real Set.univ = ∑ x, ‖η' x‖ ^ 2) ∧
        (∀ (w : TC.Dat k → ℂ), star w ⬝ᵥ w = 1 → ∀ K₁ K₂ : ℕ,
          ∑ z ∈ Iω, ∑ α, countWeight2 k₁ k₂ w K₁ K₂ (ψ z α) =
            (star η' ⬝ᵥ
              ((regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) *ᵥ η')).re) := by
    intro ω hω
    set k₁ := (S_pos ω).card
    set k₂ := (S_neg ω).card
    set η' := ℛ.op1 Y 1 *ᵥ (B ω *ᵥ ξ ω)
    let p₁ : Fin k₁ → TC.Addr L := fun t => ((S_pos ω).equivFin.symm t).val
    let p₂ : Fin k₂ → TC.Addr L := fun t => ((S_neg ω).equivFin.symm t).val
    have hp₁ : Function.Injective p₁ := fun _ _ h => (S_pos ω).equivFin.symm.injective (Subtype.ext h)
    have hp₂ : Function.Injective p₂ := fun _ _ h => (S_neg ω).equivFin.symm.injective (Subtype.ext h)
    have himg₁ : Finset.univ.image p₁ = S_pos ω := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p₁]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ ((S_pos ω).equivFin.symm t).property,
        fun hx => ⟨(S_pos ω).equivFin ⟨x, hx⟩, by simp⟩⟩
    have himg₂ : Finset.univ.image p₂ = S_neg ω := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p₂]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ ((S_neg ω).equivFin.symm t).property,
        fun hx => ⟨(S_neg ω).equivFin ⟨x, hx⟩, by simp⟩⟩
    have hYp₁ : ∀ t, Y ≠ p₁ t := fun t h => (hY ω hω).1 (h ▸ ((S_pos ω).equivFin.symm t).property)
    have hYp₂ : ∀ t, Y ≠ p₂ t := fun t h => (hY ω hω).2 (h ▸ ((S_neg ω).equivFin.symm t).property)
    have hind₁₂ : (sitesLens ℛ p₁).Indep (sitesLens ℛ p₂) := by
      have haux : ∀ {m : ℕ} (q : Fin m → TC.Addr L), (∀ t, q t ∉ S_neg ω) →
          (sitesLens ℛ q).Indep (sitesLens ℛ p₂) := by
        intro m; induction m with
        | zero => intro _ _; exact (LAppCountsAAux.indep_unitLens _).symm
        | succ m ih =>
          intro q hq
          have hq0 : (ℛ.lens (q 0)).Indep (sitesLens ℛ p₂) :=
            indep_sitesLens ℛ p₂ fun t h => hq 0 (h ▸ ((S_neg ω).equivFin.symm t).property)
          exact hq0.pair_left (ih (fun t => q t.succ) fun t => hq t.succ)
      exact haux p₁ fun t h => Finset.disjoint_left.mp (hdisj ω hω)
        ((S_pos ω).equivFin.symm t).property h
    let ℓ₁₂ := (sitesLens ℛ p₁).pair (sitesLens ℛ p₂)
    have hℓ₁₂ : ℓ₁₂.Lawful :=
      (sitesLens_lawful ℛ p₁ hp₁).pair (sitesLens_lawful ℛ p₂ hp₂) hind₁₂
    have hY₁₂ : (ℛ.lens Y).Indep ℓ₁₂ :=
      (indep_sitesLens ℛ p₁ hYp₁).pair_right (indep_sitesLens ℛ p₂ hYp₂)
    let ℓ := (ℛ.lens Y).pair ℓ₁₂
    have hℓ : ℓ.Lawful := (ℛ.lawful Y).pair hℓ₁₂ hY₁₂
    let v₀ : TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂ :=
      (default, LAppSignedLAAux.arbTensorPower k₁, LAppSignedLAAux.arbTensorPower k₂)
    let Iω := Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀)
    have hψ_ex : ∀ z : Ω,
        ∃ f : ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) ×
            (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)) →
          TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
            TensorPowerProfile (TC.Dat k × TC.Dat k) k₂ → ℂ,
        ∀ O, DoublySitePermInvariant O →
          star (fun x => η' (ℓ.set z x)) ⬝ᵥ (O *ᵥ fun x => η' (ℓ.set z x)) =
            ∑ α, star (f α) ⬝ᵥ (symExtComp2 O *ᵥ f α) :=
      fun z => exists_symExt2_vector (fun x => η' (ℓ.set z x))
    choose ψ hψ using hψ_ex
    have hη'_pres : regPresProj ℛ (S_pos ω ∪ S_neg ω) *ᵥ η' = η' := by
      dsimp only [η']
      have hcommY : Commute (regPresProj ℛ (S_pos ω ∪ S_neg ω)) (ℛ.op1 Y 1) :=
        regPresProj_commute_op1 ℛ _ (by simp [Finset.mem_union, (hY ω hω).1, (hY ω hω).2]) 1
      rw [Matrix.mulVec_mulVec, hcommY.eq, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (ξ ω) (regPresProj ℛ (S_pos ω ∪ S_neg ω)) (B ω),
        (hB_comm_pres ω hω).symm.eq, ← Matrix.mulVec_mulVec, hsupp ω hω]
    refine ⟨Iω, ψ, ?_, ?_, ?_⟩
    · -- Squared-norm bound via `symExtComp2_bellDiff` + `norm_gaussT2_mulVec_sq_le`
      let O_pos : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂)
          (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ℂ :=
        Matrix.of fun p q => bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
          (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) (QIT.TensorPower (TC.Dat k) k₂) ℂ) p.2.2 q.2.2
      let O_neg : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂)
          (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ℂ :=
        Matrix.of fun p q => bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
          (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) (QIT.TensorPower (TC.Dat k) k₁) ℂ) p.2.1 q.2.1
      let O_Δ := O_pos - O_neg
      have hO_inv : DoublySitePermInvariant O_Δ :=
        LAppSignedLAAux.symExtComp_reindex_of_both O_Δ
          (fun σ₁ y w₁ w₂ y' w₁' w₂' => by
            simp only [O_Δ, O_pos, O_neg, Matrix.sub_apply, Matrix.of_apply]
            have hb1 := (sitePermInvariant_bellSites (c := TC.Dat k) k₁).apply σ₁ y w₁ y' w₁'
            have ho1 : (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) _ ℂ)
                (permEquiv k₁ σ₁ w₁) (permEquiv k₁ σ₁ w₁') =
                (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) _ ℂ) w₁ w₁' := by
              simp [Matrix.one_apply, (permEquiv (a := TC.Dat k) k₁ σ₁).injective.eq_iff]
            rw [hb1, ho1])
          (fun σ₂ y w₁ w₂ y' w₁' w₂' => by
            simp only [O_Δ, O_pos, O_neg, Matrix.sub_apply, Matrix.of_apply]
            have hb2 := (sitePermInvariant_bellSites (c := TC.Dat k) k₂).apply σ₂ y w₂ y' w₂'
            have ho2 : (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) _ ℂ)
                (permEquiv k₂ σ₂ w₂) (permEquiv k₂ σ₂ w₂') =
                (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) _ ℂ) w₂ w₂' := by
              simp [Matrix.one_apply, (permEquiv (a := TC.Dat k) k₂ σ₂).injective.eq_iff]
            rw [hb2, ho2])
      have hO_sq_inv : DoublySitePermInvariant (O_Δᴴ * O_Δ) := by
        let e₁ := ((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm (QIT.TensorPower (TC.Dat k) k₁)
          (QIT.TensorPower (TC.Dat k) k₂))).trans (Equiv.prodAssoc _ _ _).symm
        let e₂ := (Equiv.prodAssoc (TC.Dat k) (QIT.TensorPower (TC.Dat k) k₂)
          (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)).trans
          (((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
        refine ⟨?_, ?_⟩
        · have hm : (O_Δᴴ * O_Δ).reindex e₁ e₁ =
              (O_Δ.reindex e₁ e₁)ᴴ * O_Δ.reindex e₁ e₁ := by
            simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
            exact (Matrix.submatrix_mul_equiv O_Δᴴ O_Δ e₁.symm e₁.symm e₁.symm).symm
          rw [hm]; exact hO_inv.1.conjTranspose.mul hO_inv.1
        · have hm1 : (O_Δᴴ * O_Δ).reindex e₁ e₁ =
              (O_Δ.reindex e₁ e₁)ᴴ * O_Δ.reindex e₁ e₁ := by
            simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
            exact (Matrix.submatrix_mul_equiv O_Δᴴ O_Δ e₁.symm e₁.symm e₁.symm).symm
          rw [hm1, symExtComp_mul_of_left hO_inv.1.conjTranspose, symExtComp_conjTranspose]
          have hm2 : ((symExtComp (O_Δ.reindex e₁ e₁))ᴴ *
              symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂ =
              ((symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂)ᴴ *
                (symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂ := by
            simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
            exact (Matrix.submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm).symm
          rw [hm2]; exact hO_inv.2.conjTranspose.mul hO_inv.2
      have hO_op : ℓ.op O_Δ =
          (Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
        have hY_law := ℛ.lawful Y
        have h1_law := sitesLens_lawful ℛ p₁ hp₁
        have h2_law := sitesLens_lawful ℛ p₂ hp₂
        have hY1 : (ℛ.lens Y).Indep (sitesLens ℛ p₁) := indep_sitesLens ℛ p₁ hYp₁
        have hY2 : (ℛ.lens Y).Indep (sitesLens ℛ p₂) := indep_sitesLens ℛ p₂ hYp₂
        have hpair_comm_op : ∀ (x y : Ω),
            ℓ.op O_pos x y = (((ℛ.lens Y).pair (sitesLens ℛ p₁)).op (bellSites k₁) *
              (sitesLens ℛ p₂).op 1) x y := by
          intro x y
          rw [← TC.Lens.op_pair_kronecker (hY_law.pair h1_law hY1) h2_law (hY2.pair_left hind₁₂)]
          simp only [TC.Lens.op_apply, ℓ, ℓ₁₂, O_pos, Matrix.of_apply, Matrix.kroneckerMap_apply]
          have hlk : (((ℛ.lens Y).pair (sitesLens ℛ p₁)).pair (sitesLens ℛ p₂)).link x y =
              (ℓ.link x y).map fun pq => (((pq.1.1, pq.1.2.1), pq.1.2.2), ((pq.2.1, pq.2.2.1), pq.2.2.2)) := by
            simp only [TC.Lens.link, TC.Lens.pair, ℓ, ℓ₁₂]
            cases hy1 : (ℛ.lens Y).get x <;> cases h11 : (sitesLens ℛ p₁).get x <;>
              cases h21 : (sitesLens ℛ p₂).get x <;>
              cases hy2 : (ℛ.lens Y).get y <;> cases h12 : (sitesLens ℛ p₁).get y <;>
              cases h22 : (sitesLens ℛ p₂).get y <;>
              try simp
            rename_i y1 s1 t1 y2 s2 t2
            have hset_eq : (ℛ.lens Y).set ((sitesLens ℛ p₁).set ((sitesLens ℛ p₂).set x t2) s2) y2 =
                (sitesLens ℛ p₂).set ((ℛ.lens Y).set ((sitesLens ℛ p₁).set x s2) y2) t2 := by
              rw [hind₁₂.set_comm, hY2.set_comm]
            simp only [hY2.get_left_set_right, hind₁₂.get_left_set_right, hy1, h11,
              Option.isSome_some, and_self, ↓reduceIte]
          rw [hlk]
          cases ℓ.link x y <;> simp
        have hpair_comm_op_neg : ∀ (x y : Ω),
            ℓ.op O_neg x y = (((ℛ.lens Y).pair (sitesLens ℛ p₂)).op (bellSites k₂) *
              (sitesLens ℛ p₁).op 1) x y := by
          intro x y
          rw [← TC.Lens.op_pair_kronecker (hY_law.pair h2_law hY2) h1_law (hY1.pair_left hind₁₂.symm)]
          simp only [TC.Lens.op_apply, ℓ, ℓ₁₂, O_neg, Matrix.of_apply, Matrix.kroneckerMap_apply]
          have hlk : (((ℛ.lens Y).pair (sitesLens ℛ p₂)).pair (sitesLens ℛ p₁)).link x y =
              (ℓ.link x y).map fun pq => (((pq.1.1, pq.1.2.2), pq.1.2.1), ((pq.2.1, pq.2.2.2), pq.2.2.1)) := by
            simp only [TC.Lens.link, TC.Lens.pair, ℓ, ℓ₁₂]
            cases hy1 : (ℛ.lens Y).get x <;> cases h11 : (sitesLens ℛ p₁).get x <;>
              cases h21 : (sitesLens ℛ p₂).get x <;>
              cases hy2 : (ℛ.lens Y).get y <;> cases h12 : (sitesLens ℛ p₁).get y <;>
              cases h22 : (sitesLens ℛ p₂).get y <;>
              try simp
            rename_i y1 s1 t1 y2 s2 t2
            have hset_eq : (ℛ.lens Y).set ((sitesLens ℛ p₂).set ((sitesLens ℛ p₁).set x s2) t2) y2 =
                (ℛ.lens Y).set ((sitesLens ℛ p₁).set ((sitesLens ℛ p₂).set x t2) s2) y2 := by
              rw [hind₁₂.set_comm]
            simp only [hY1.get_left_set_right, hind₁₂.get_right_set_left, hy1, h21,
              Option.isSome_some, and_self, ↓reduceIte, hset_eq]
          rw [hlk]
          cases ℓ.link x y <;> simp
        have hp_eq : ℓ.op O_pos = Ssum ℛ Y (S_pos ω) * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
          ext x y; rw [hpair_comm_op x y]
          change (((ℛ.lens Y).pair (sitesLens ℛ p₁)).op (bellSites k₁) * (sitesLens ℛ p₂).op 1) x y = _
          rw [show ((ℛ.lens Y).pair (sitesLens ℛ p₁)) = centerSitesLens ℛ Y p₁ from rfl,
            LAppSignedLAAux.centerSitesLens_op_bellSites ℛ p₁ hp₁ hYp₁,
            LAppSignedLAAux.sitesLens_op_one ℛ p₂ hp₂, himg₁, himg₂,
            Matrix.mul_assoc, show regPresProj ℛ (S_pos ω) * regPresProj ℛ (S_neg ω) =
              regPresProj ℛ (S_pos ω ∪ S_neg ω) by
                unfold regPresProj
                exact (Finset.noncommProd_union_of_disjoint (hdisj ω hω) _ _).symm]
        have hn_eq : ℓ.op O_neg = Ssum ℛ Y (S_neg ω) * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
          ext x y; rw [hpair_comm_op_neg x y]
          change (((ℛ.lens Y).pair (sitesLens ℛ p₂)).op (bellSites k₂) * (sitesLens ℛ p₁).op 1) x y = _
          rw [show ((ℛ.lens Y).pair (sitesLens ℛ p₂)) = centerSitesLens ℛ Y p₂ from rfl,
            LAppSignedLAAux.centerSitesLens_op_bellSites ℛ p₂ hp₂ hYp₂,
            LAppSignedLAAux.sitesLens_op_one ℛ p₁ hp₁, himg₁, himg₂,
            Matrix.mul_assoc, show regPresProj ℛ (S_neg ω) * regPresProj ℛ (S_pos ω) =
              regPresProj ℛ (S_pos ω ∪ S_neg ω) by
                unfold regPresProj
                rw [Finset.union_comm]
                exact (Finset.noncommProd_union_of_disjoint (hdisj ω hω).symm _ _).symm]
        rw [TC.Lens.op_sub, hp_eq, hn_eq, sub_mul]
      have hΔ_eq : (Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ (B ω *ᵥ ξ ω) =
          ℓ.op O_Δ *ᵥ η' := by
        rw [hO_op, ← Matrix.mulVec_mulVec, hη'_pres]
        dsimp only [η']
        rw [Matrix.mulVec_mulVec (B ω *ᵥ ξ ω) (Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) (ℛ.op1 Y 1)]
        congr 1
        rw [Matrix.sub_mul]
        unfold Ssum
        rw [Finset.sum_mul, Finset.sum_mul]
        congr 1
        · exact (Finset.sum_congr rfl fun a ha =>
            LAppSignedLAAux.bellAt_mul_op1_one ℛ (by rintro rfl; exact (hY ω hω).1 ha)).symm
        · exact (Finset.sum_congr rfl fun a ha =>
            LAppSignedLAAux.bellAt_mul_op1_one ℛ (by rintro rfl; exact (hY ω hω).2 ha)).symm
      rw [hΔ_eq, LAppSignedLAAux.normSq_mulVec_eq', TC.Lens.op_conjTranspose hℓ,
        ← TC.Lens.op_mul hℓ, ← LAppSignedLAAux.sum_lensSlice_quad hℓ v₀ (O_Δᴴ * O_Δ) η']
      have hstep : ∑ z ∈ Iω, (star (fun x => η' (ℓ.set z x)) ⬝ᵥ
            ((O_Δᴴ * O_Δ) *ᵥ fun x => η' (ℓ.set z x))).re ≤
          ∑ z ∈ Iω, ∑ α, ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂gaussNu2 k₁ k₂ (ψ z α) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hψ z (O_Δᴴ * O_Δ) hO_sq_inv,
          LAppSignedLAAux.symExtComp2_mul_of_both O_Δᴴ O_Δ (by
            let e₁ := ((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm (QIT.TensorPower (TC.Dat k) k₁)
              (QIT.TensorPower (TC.Dat k) k₂))).trans (Equiv.prodAssoc _ _ _).symm
            let e₂ := (Equiv.prodAssoc (TC.Dat k) (QIT.TensorPower (TC.Dat k) k₂)
              (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)).trans
              (((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
            exact ⟨hO_inv.1.conjTranspose, by
              have hre : O_Δᴴ.reindex e₁ e₁ = (O_Δ.reindex e₁ e₁)ᴴ := by
                ext p q; simp [Matrix.reindex_apply]
              show SitePermInvariant ((symExtComp (O_Δᴴ.reindex e₁ e₁)).reindex e₂ e₂)
              rw [hre, symExtComp_conjTranspose]
              have hre2 : (symExtComp (O_Δ.reindex e₁ e₁))ᴴ.reindex e₂ e₂ =
                  ((symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂)ᴴ := by
                ext p q; simp [Matrix.reindex_apply]
              rw [hre2]; exact hO_inv.2.conjTranspose⟩),
          LAppSignedLAAux.symExtComp2_conjTranspose, LAppSignedLAAux.symExtComp2_bellDiff,
          Complex.re_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        rw [← LAppSignedLAAux.normSq_mulVec_eq']
        refine (norm_gaussT2_mulVec_sq_le (gaussT2Integrable_gaussDiff k₁ k₂)
          (gaussT2Integrable_gaussDiff_sq k₁ k₂) (ψ z α)).trans ?_
        rw [integral_gaussNu2_eq_inner k₁ k₂ (ψ z α)
          (gaussTs2Integrable_norm_gaussDiff_sq k₁ k₂)]
        have hle : gaussT2 k₁ k₂ (fun g₁ g₂ => (gaussDiff g₁ g₂)ᴴ * gaussDiff g₁ g₂) ≤
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
              gaussTs2 k₁ k₂ (fun g₁ g₂ => ((‖gaussDiff g₁ g₂‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← gaussT2_smul_const, Matrix.le_iff,
            ← LAppSignedLAAux.gaussT2_sub
              (LAppSignedLAAux.gaussT2Integrable_smul_const
                (gaussTs2Integrable_norm_gaussDiff_sq k₁ k₂) 1)
              (gaussT2Integrable_gaussDiff_sq k₁ k₂)]
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            (LAppSignedLAAux.gaussT2_isHermitian fun g₁ g₂ =>
              (show (‖gaussDiff g₁ g₂‖ ^ 2 • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)).IsHermitian by
                show ((‖gaussDiff g₁ g₂‖ ^ 2 : ℝ) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ))ᴴ = _
                rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]).sub
                (Matrix.isHermitian_conjTranspose_mul_self _))
            fun ζ => ?_
          rw [LAppSignedLAAux.gaussT2_inner
            (LAppSignedLAAux.gaussT2Integrable_sub
              (LAppSignedLAAux.gaussT2Integrable_smul_const
                (gaussTs2Integrable_norm_gaussDiff_sq k₁ k₂) 1)
              (gaussT2Integrable_gaussDiff_sq k₁ k₂))]
          refine LAppSignedLAAux.integral_nonneg_complex' fun g => ?_
          have hpt : (gaussDiff g.1 g.2)ᴴ * gaussDiff g.1 g.2 ≤
              (‖gaussDiff g.1 g.2‖ ^ 2) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) :=
            (neg_smul_one_le_of_norm_le (Matrix.isHermitian_conjTranspose_mul_self _) (by
              rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq])).2
          have hpt' : ((‖gaussDiff g.1 g.2‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) -
              (gaussDiff g.1 g.2)ᴴ * gaussDiff g.1 g.2 =
              (‖gaussDiff g.1 g.2‖ ^ 2) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) -
                (gaussDiff g.1 g.2)ᴴ * gaussDiff g.1 g.2 := by
            ext i j; simp
          rw [hpt']
          exact (Matrix.le_iff.mp hpt).dotProduct_mulVec_nonneg _
        have hd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (ψ z α)
        have hre := (Complex.nonneg_iff.mp hd).1
        rwa [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hre
      rw [Complex.re_sum]
      refine hstep.trans_eq ?_
      have hint_nu : ∀ z ∈ Iω, ∀ α,
          Integrable (fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
            ‖gaussDiff g.1 g.2‖ ^ 2) (gaussNu2 k₁ k₂ (ψ z α)) := fun z _ α => by
        have hmeas : Measurable fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
            ENNReal.ofReal (∑ y, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ψ z α) y‖ ^ 2) := by
          refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun y _ => ?_)
          have hcont : Continuous fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
              (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ψ z α) y := by
            simp only [Matrix.mulVec, dotProduct, gaussBra2, Matrix.of_apply]
            refine continuous_finsetSum _ fun i _ => ?_
            by_cases hy : y = i.1
            · simp only [hy, ↓reduceIte]
              exact (((Complex.continuous_conj.comp (continuous_gaussQ k₁ i.2.1)).comp continuous_fst).mul
                ((Complex.continuous_conj.comp (continuous_gaussQ k₂ i.2.2)).comp continuous_snd)).mul
                continuous_const
            · simp only [hy, ↓reduceIte, zero_mul]; exact continuous_const
          exact hcont.measurable.norm.pow_const 2
        rw [gaussNu2, integrable_withDensity_iff_integrable_smul' hmeas
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        have hi := LAppSignedLAAux.integrable_gaussT2_integrand
          (LAppSignedLAAux.gaussT2Integrable_smul_const
            (gaussTs2Integrable_norm_gaussDiff_sq (c := TC.Dat k) k₁ k₂)
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ))
          (ψ z α) (ψ z α)
        refine (LAppSignedLAAux.integrable_complex_re' hi).congr (ae_of_all _ fun g => ?_)
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.re_ofReal_mul,
          LAppSignedLAAux.re_star_dotProduct_self', mul_comm]
      rw [integral_finsetSum_measure (fun z hz => integrable_finsetSum_measure.mpr fun α _ => hint_nu z hz α)]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [integral_finsetSum_measure (fun α _ => hint_nu z hz α)]
    · -- Total mass of `∑ z ∈ Iω, ∑ α, gaussNu2 k₁ k₂ (ψ z α)` equals `∑ x, ‖η' x‖²`
      rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      simp_rw [Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      change ∑ z ∈ Iω, ∑ α, (gaussNu2 k₁ k₂ (ψ z α)).real Set.univ = ∑ x, ‖η' x‖ ^ 2
      simp_rw [gaussNu2_real_univ]
      have h1_inv : DoublySitePermInvariant
          (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) := by
        let e₁ : (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ≃
            ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × QIT.TensorPower (TC.Dat k) k₁) :=
          ((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
        let e₂ : ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) ≃
            ((TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) × QIT.TensorPower (TC.Dat k) k₂) :=
          (Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
        have hre₁ : (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ).reindex e₁ e₁ = 1 := by
          ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
        have hre₂ : (1 : Matrix ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) _ ℂ).reindex e₂ e₂ = 1 := by
          ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
        exact ⟨by show SitePermInvariant ((1 : Matrix _ _ ℂ).reindex e₁ e₁)
                  rw [hre₁]; exact SitePermInvariant.one,
               by show SitePermInvariant ((symExtComp ((1 : Matrix _ _ ℂ).reindex e₁ e₁)).reindex e₂ e₂)
                  rw [hre₁, symExtComp_one, hre₂]; exact SitePermInvariant.one⟩
      have h1_sym : symExtComp2
          (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) = 1 := by
        unfold symExtComp2; simp [symExtComp_one]
      have hc : ((∑ z ∈ Iω, ∑ α, ∑ i, ‖ψ z α i‖ ^ 2 : ℝ) : ℂ) =
          star η' ⬝ᵥ (ℓ.op 1 *ᵥ η') := by
        rw [← LAppSignedLAAux.sum_lensSlice_quad hℓ v₀ 1 η', Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hψ z 1 h1_inv, h1_sym, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Matrix.one_mulVec, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Complex.ofReal_pow, ← Complex.conj_mul', Pi.star_apply, LAppSignedLAAux.star_eq_conj']
      have hre := congrArg Complex.re hc
      rw [Complex.ofReal_re] at hre
      rw [hre]
      have hℓ1 : ℓ.op 1 = ℛ.op1 Y 1 * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
        rw [show (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) =
            1 ⊗ₖ (1 ⊗ₖ 1) by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one],
          TC.Lens.op_pair_kronecker (ℛ.lawful Y) hℓ₁₂ hY₁₂,
          TC.Lens.op_pair_kronecker (sitesLens_lawful ℛ p₁ hp₁) (sitesLens_lawful ℛ p₂ hp₂) hind₁₂,
          LAppSignedLAAux.sitesLens_op_one ℛ p₁ hp₁,
          LAppSignedLAAux.sitesLens_op_one ℛ p₂ hp₂, himg₁, himg₂]
        unfold regPresProj
        rw [← Finset.noncommProd_union_of_disjoint (hdisj ω hω)]
        rfl
      have hfix : ℓ.op 1 *ᵥ η' = η' := by
        rw [hℓ1, ← Matrix.mulVec_mulVec, hη'_pres]
        dsimp only [η']
        rw [Matrix.mulVec_mulVec, ← ℛ.op1_mul, Matrix.mul_one]
      rw [hfix, LAppSignedLAAux.re_star_dotProduct_self']
    · -- Count weights match `(star η' ⬝ᵥ ((regCountProj S_pos w K₁ * regCountProj S_neg w K₂) *ᵥ η')).re`
      intro w hw K₁ K₂
      let O_K : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ :=
        (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)
      have hO_K_inv : DoublySitePermInvariant O_K := by
        refine LAppSignedLAAux.symExtComp_reindex_of_both O_K ?_ ?_
        · intro σ₁ y w₁ w₂ y' w₁' w₂'
          have hs := (sitePermInvariant_kronecker_siteCountProj (Z := TC.Dat k) k₁ w K₁).apply
            σ₁ y w₁ y' w₁'
          simp only [O_K, Matrix.kroneckerMap_apply, Matrix.one_apply] at hs ⊢
          by_cases hy : y = y' <;> simp [hy] at hs ⊢
          exact Or.inl hs
        · intro σ₂ y w₁ w₂ y' w₁' w₂'
          have hs := (sitePermInvariant_kronecker_siteCountProj (Z := TC.Dat k) k₂ w K₂).apply
            σ₂ y w₂ y' w₂'
          simp only [O_K, Matrix.kroneckerMap_apply, Matrix.one_apply] at hs ⊢
          by_cases hy : y = y' <;> simp [hy] at hs ⊢
          exact Or.inl hs
      have hc : ((∑ z ∈ Iω, ∑ α, countWeight2 k₁ k₂ w K₁ K₂ (ψ z α) : ℝ) : ℂ) =
          star η' ⬝ᵥ (ℓ.op O_K *ᵥ η') := by
        rw [← LAppSignedLAAux.sum_lensSlice_quad hℓ v₀ O_K η', Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hψ z O_K hO_K_inv, LAppSignedLAAux.symExtComp2_siteCountProj2, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun α _ =>
          countWeight2_eq_inner k₁ k₂ hw K₁ K₂ (ψ z α)
      have hre := congrArg Complex.re hc
      rw [Complex.ofReal_re] at hre
      rw [hre]
      have hO_K_op : ℓ.op O_K =
          ℛ.op1 Y 1 * (regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) := by
        dsimp only [O_K, ℓ, ℓ₁₂]
        rw [TC.Lens.op_pair_kronecker (ℛ.lawful Y) hℓ₁₂ hY₁₂,
          TC.Lens.op_pair_kronecker (sitesLens_lawful ℛ p₁ hp₁) (sitesLens_lawful ℛ p₂ hp₂) hind₁₂,
          LAppSignedLAAux.sitesLens_op_siteCountProj ℛ hw p₁ hp₁ K₁,
          LAppSignedLAAux.sitesLens_op_siteCountProj ℛ hw p₂ hp₂ K₂, himg₁, himg₂]
        rfl
      rw [hO_K_op, ← Matrix.mulVec_mulVec]
      have hcommY : ℛ.op1 Y 1 *ᵥ
          ((regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) *ᵥ η') =
          (regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) *ᵥ η' := by
        have hc1 := LAppSignedLAAux.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).1 w K₁ 1
        have hc2 := LAppSignedLAAux.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).2 w K₂ 1
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hc1.symm.eq, Matrix.mul_assoc, hc2.symm.eq,
          ← Matrix.mul_assoc]
        dsimp only [η']
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [hcommY]
  -- Extract the data for each `ω ∈ G`.
  choose Iω ψ hψ_sq hψ_mass hψ_cw using hper_ω
  -- Bound `∫ ‖gaussDiff‖² ∂μ_ω` by splitting on `a * u₀` and using the discrete layer-cake sum.
  let μω (ω : Ω → ℂ) : Measure ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) := 0
  have hS_meas : ∀ j : ℕ, MeasurableSet {g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) |
      a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} :=
    fun _ => measurableSet_lt measurable_const continuous_gaussDiff_norm.measurable
  have htail_ω : ∀ (ω : ι) (hω : ω ∈ G) (j : ℕ),
      let u := u₀ + (j : ℝ)
      let R := ⌊c₁ * u * r_scale⌋₊
      let δ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
      let μ := ∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α)
      μ.real {g | a * u < ‖gaussDiff g.1 g.2‖} ≤
        C_B ^ 2 *
          ((∑ z ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              (star (ξ ω) ⬝ᵥ
                ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
          4 * Real.exp (-(u * n)) * ∑ x, ‖ξ ω x‖ ^ 2) := by
    intro ω hω j
    dsimp only
    set u := u₀ + (j : ℝ)
    have hu1 : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) j]
    set R := ⌊c₁ * u * r_scale⌋₊
    set δ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
    set k₁ := (S_pos ω).card
    set k₂ := (S_neg ω).card
    set η' := ℛ.op1 Y 1 *ᵥ (B ω *ᵥ ξ ω)
    set S := {g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) |
      a * u < ‖gaussDiff g.1 g.2‖}
    have hS : MeasurableSet S := hS_meas j
    have hmeas_sum : (∑ z ∈ Iω ω hω, ∑ α, gaussNu2 k₁ k₂ (ψ ω hω z α)).real S =
        ∑ z ∈ Iω ω hω, ∑ α, (gaussNu2 k₁ k₂ (ψ ω hω z α)).real S := by
      rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      rfl
    have hFint : GaussTs2Integrable k₁ k₂
        (fun g₁ g₂ : TC.Dat k × TC.Dat k → ℂ => ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)) :=
      gaussTs2Integrable_of_norm_le k₁ k₂
        (Complex.continuous_ofReal.measurable.comp (measurable_const.indicator hS)).aestronglyMeasurable
        (M := 1) fun g₁ g₂ => by
          rw [Complex.norm_real]; by_cases hg : (g₁, g₂) ∈ S <;> simp [Set.indicator, hg]
    have hle_op := gaussTs2_indicator_norm_diff_le (c := TC.Dat k) k₁ k₂
      (r_scale := r_scale) (by rwa [hcard_dat]) hc₁ hu1
    dsimp only at hle_op
    rw [hcard_dat] at hle_op
    have heq_f : (fun g₁ g₂ : TC.Dat k × TC.Dat k → ℂ =>
        ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)) =
        fun g₁ g₂ => if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0 := by
      funext g₁ g₂; by_cases hg : a * u < ‖gaussDiff g₁ g₂‖ <;> simp [S, Set.indicator, hg]
    rw [← heq_f] at hle_op
    rw [hmeas_sum]
    have hbound_pt : ∀ z ∈ Iω ω hω, ∀ α,
        (gaussNu2 k₁ k₂ (ψ ω hω z α)).real S ≤
          (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)) +
          4 * Real.exp (-(u * n)) * (gaussNu2 k₁ k₂ (ψ ω hω z α)).real Set.univ := by
      intro z _ α
      have hkr := ((Matrix.PosSemidef.one (n := TC.Dat k)).kronecker
        (Matrix.le_iff.mp hle_op)).dotProduct_mulVec_nonneg (ψ ω hω z α)
      have hre := (Complex.nonneg_iff.mp hkr).1
      have hsub_k : ∀ {A B : CMatrix (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
          TensorPowerProfile (TC.Dat k × TC.Dat k) k₂)},
          (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ (A - B) =
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ A - (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ B := by
        intro A B; ext i j; simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [hsub_k, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
        sub_nonneg] at hre
      rw [← integral_indicator_one hS,
        show (∫ x, S.indicator (1 : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) → ℝ) x
            ∂gaussNu2 k₁ k₂ (ψ ω hω z α)) =
          ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂gaussNu2 k₁ k₂ (ψ ω hω z α) from rfl,
        integral_gaussNu2_eq_inner k₁ k₂ (ψ ω hω z α) hFint]
      refine hre.trans (le_of_eq ?_)
      rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.re_ofReal_mul, Matrix.one_mulVec,
        LAppSignedLAAux.re_star_dotProduct_self',
        gaussNu2_real_univ k₁ k₂ (ψ ω hω z α)]
      congr 1
      have hsum_k : (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
          (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              countProj k₁ (star (WithLp.ofLp z')) p.1 ⊗ₖ
                countProj k₂ (star (WithLp.ofLp z')) p.2) =
          ∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
                (countProj k₁ (star (WithLp.ofLp z')) p.1 ⊗ₖ
                  countProj k₂ (star (WithLp.ofLp z')) p.2) := by
        ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hsum_k]
      simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun z' hz' => Finset.sum_congr rfl fun p _ => ?_
      have hw' := LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz'))
      exact (congrArg Complex.re (countWeight2_eq_inner k₁ k₂ hw' p.1 p.2 (ψ ω hω z α))).symm
    calc ∑ z ∈ Iω ω hω, ∑ α, (gaussNu2 k₁ k₂ (ψ ω hω z α)).real S
        ≤ ∑ z ∈ Iω ω hω, ∑ α,
            ((∑ z' ∈ sphereNet (TC.Dat k),
              ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                  (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)) +
            4 * Real.exp (-(u * n)) * (gaussNu2 k₁ k₂ (ψ ω hω z α)).real Set.univ) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun α _ => hbound_pt z hz α
      _ = (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              ∑ z ∈ Iω ω hω, ∑ α,
                countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)) +
          4 * Real.exp (-(u * n)) *
            (∑ z ∈ Iω ω hω, ∑ α, gaussNu2 k₁ k₂ (ψ ω hω z α)).real Set.univ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · calc ∑ z ∈ Iω ω hω, ∑ α, ∑ z' ∈ sphereNet (TC.Dat k),
                  ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                      (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                    countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)
                = ∑ z ∈ Iω ω hω, ∑ z' ∈ sphereNet (TC.Dat k), ∑ α,
                  ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                      (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                    countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ z' ∈ sphereNet (TC.Dat k), ∑ z ∈ Iω ω hω, ∑ α,
                  ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                      (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                    countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α) :=
                  Finset.sum_comm
              _ = ∑ z' ∈ sphereNet (TC.Dat k), ∑ z ∈ Iω ω hω,
                  ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                      (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|), ∑ α,
                    countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
              ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
            simp_rw [Measure.coe_finsetSum, Finset.sum_apply,
              ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
            rfl
      _ = (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              (star η' ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
                regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2) *ᵥ η')).re) +
          4 * Real.exp (-(u * n)) * ∑ x, ‖η' x‖ ^ 2 := by
          rw [hψ_mass ω hω]
          congr 1; refine Finset.sum_congr rfl fun z' hz' => Finset.sum_congr rfl fun p _ => ?_
          have hw' := LAppCountsAAux.star_star_dotProduct_star_eq_one
            (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz'))
          exact hψ_cw ω hω _ hw' p.1 p.2
      _ ≤ (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              C_B ^ 2 * (star (ξ ω) ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
                regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2) *ᵥ ξ ω)).re) +
          4 * Real.exp (-(u * n)) * (C_B ^ 2 * ∑ x, ‖ξ ω x‖ ^ 2) := by
          refine add_le_add (Finset.sum_le_sum fun z' hz' => Finset.sum_le_sum fun p _ => ?_) ?_
          · have hw' := LAppCountsAAux.star_star_dotProduct_star_eq_one
              (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz'))
            set Q := regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
              regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2
            obtain ⟨hQH, hQ2⟩ := LAppSignedLAAux.regCountProj_pair_isHermitian_idem ℛ
              (hdisj ω hω) hw' p.1 p.2
            have hQ_eq : ∀ v : Ω → ℂ, (star v ⬝ᵥ (Q *ᵥ v)).re = ∑ x, ‖(Q *ᵥ v) x‖ ^ 2 := fun v => by
              rw [LAppSignedLAAux.normSq_mulVec_eq', hQH.eq, hQ2]
            have hcommB : Commute (B ω) Q :=
              (hB_comm_cnt ω hω (S_pos ω) Finset.subset_union_left _ p.1).mul_right
                (hB_comm_cnt ω hω (S_neg ω) Finset.subset_union_right _ p.2)
            have hcommY : Commute (ℛ.op1 Y 1) Q :=
              ((LAppSignedLAAux.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).1 _ p.1 1).symm).mul_right
                ((LAppSignedLAAux.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).2 _ p.2 1).symm)
            rw [hQ_eq η', hQ_eq (ξ ω)]
            have hQv : Q *ᵥ η' = ℛ.op1 Y 1 *ᵥ (B ω *ᵥ (Q *ᵥ ξ ω)) := by
              dsimp only [η']
              rw [Matrix.mulVec_mulVec (B ω *ᵥ ξ ω) Q (ℛ.op1 Y 1), hcommY.symm.eq,
                ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (ξ ω) Q (B ω), hcommB.symm.eq,
                ← Matrix.mulVec_mulVec]
            rw [hQv]
            calc ∑ x, ‖(ℛ.op1 Y 1 *ᵥ (B ω *ᵥ (Q *ᵥ ξ ω))) x‖ ^ 2
                ≤ ‖ℛ.op1 Y 1‖ ^ 2 * ∑ x, ‖(B ω *ᵥ (Q *ᵥ ξ ω)) x‖ ^ 2 :=
                  TC.sum_norm_sq_mulVec_le _ _
              _ ≤ 1 ^ 2 * ∑ x, ‖(B ω *ᵥ (Q *ᵥ ξ ω)) x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (norm_nonneg _) (LAppSignedLAAux.norm_op1_one_le ℛ Y) 2)
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              _ = ∑ x, ‖(B ω *ᵥ (Q *ᵥ ξ ω)) x‖ ^ 2 := by ring
              _ ≤ ‖B ω‖ ^ 2 * ∑ x, ‖(Q *ᵥ ξ ω) x‖ ^ 2 := TC.sum_norm_sq_mulVec_le _ _
              _ ≤ C_B ^ 2 * ∑ x, ‖(Q *ᵥ ξ ω) x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB_norm ω hω) 2)
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ x, ‖η' x‖ ^ 2
                ≤ ‖ℛ.op1 Y 1‖ ^ 2 * ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2 := TC.sum_norm_sq_mulVec_le _ _
              _ ≤ 1 ^ 2 * ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (norm_nonneg _) (LAppSignedLAAux.norm_op1_one_le ℛ Y) 2)
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              _ = ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2 := by ring
              _ ≤ ‖B ω‖ ^ 2 * ∑ x, ‖ξ ω x‖ ^ 2 := TC.sum_norm_sq_mulVec_le _ _
              _ ≤ C_B ^ 2 * ∑ x, ‖ξ ω x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB_norm ω hω) 2)
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by simp_rw [← Finset.mul_sum]; ring
  -- Now sum over `ω ∈ G` and integrate via `lintegral_tsum`!
  set S₀ : Set ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    {g | a * u₀ < ‖gaussDiff g.1 g.2‖}
  have hS₀ : MeasurableSet S₀ := by simpa [S₀] using hS_meas 0
  have hsplit_ω : ∀ (ω : ι) (hω : ω ∈ G),
      ∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ (B ω *ᵥ ξ ω)) x‖ ^ 2 ≤
        (a * u₀) ^ 2 * ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2 +
          (∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
            (∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α))
              {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal := by
    intro ω hω
    set μ := ∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α)
    have hfin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hle1 := hψ_sq ω hω
    have hlint : ∫⁻ g, ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ∂μ ≤
        ENNReal.ofReal ((a * u₀) ^ 2 * μ.real Set.univ) +
          ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
            μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} := by
      calc ∫⁻ g, ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ∂μ
          ≤ ∫⁻ g, (ENNReal.ofReal ((a * u₀) ^ 2) +
              ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
                {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator (fun _ => 1) g) ∂μ := by
            refine lintegral_mono fun g => ?_
            by_cases hg : a * u₀ < ‖gaussDiff g.1 g.2‖
            · refine le_trans ?_ le_add_self
              refine (LAppSignedLAAux.ofReal_sq_le_tsum_indicator ha_pos (by linarith) hg).trans_eq ?_
              exact tsum_congr fun j => by
                by_cases hj : a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖ <;> simp [Set.indicator, hj]
            · push Not at hg
              exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hg 2)).trans
                le_self_add
        _ = ENNReal.ofReal ((a * u₀) ^ 2) * μ Set.univ +
              ∑' j : ℕ, ∫⁻ g, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
                {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator (fun _ => 1) g ∂μ := by
            rw [lintegral_add_left measurable_const, lintegral_const,
              lintegral_tsum fun j =>
                (measurable_const.mul ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS_meas j))).aemeasurable]
        _ ≤ ENNReal.ofReal ((a * u₀) ^ 2 * μ.real Set.univ) +
              ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
                μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} := by
            refine add_le_add ?_ (ENNReal.tsum_le_tsum fun j => ?_)
            · rw [ENNReal.ofReal_mul (sq_nonneg _), measureReal_def,
                ENNReal.ofReal_toReal (measure_ne_top μ _)]
            · rw [lintegral_const_mul _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS_meas j)),
                lintegral_indicator_const (hS_meas j), one_mul]
    have htsum_ne_top : ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
        μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' j : ℕ, C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) *
          ((a * (u₀ + (j : ℝ) + 1)) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n))))) ENNReal.ofReal_ne_top ?_
      have hb_j : ∀ j : ℕ, μ.real {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} ≤
          C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) * Real.exp (-((u₀ + (j : ℝ)) * n)) := fun j => by
        refine (htail_ω ω hω j).trans ?_
        have hu1 : 1 ≤ u₀ + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hbad_le : ∑ z ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                (fun p => ⌊c₁ * (u₀ + (j : ℝ)) * r_scale⌋₊ < p.1 + p.2 ∨
                  24 * Real.sqrt (1 + c₁) * (u₀ + (j : ℝ)) * Real.sqrt (n * r_scale) <
                    |(p.1 : ℝ) - (p.2 : ℝ)|),
              (star (ξ ω) ⬝ᵥ
                ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re ≤
            c₂ * Real.exp (-((u₀ + (j : ℝ)) * n)) := by
          have h1 : ∀ z ∈ sphereNet (TC.Dat k),
              ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                  (fun p => ⌊c₁ * (u₀ + (j : ℝ)) * r_scale⌋₊ < p.1 + p.2 ∨
                    24 * Real.sqrt (1 + c₁) * (u₀ + (j : ℝ)) * Real.sqrt (n * r_scale) <
                      |(p.1 : ℝ) - (p.2 : ℝ)|),
                (star (ξ ω) ⬝ᵥ
                  ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                    regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re ≤
              c₂ * Real.exp (-(6 * (u₀ + (j : ℝ)) * n)) := fun z hz => by
            have htot := hcount (u₀ + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j]) z hz
            refine (Finset.single_le_sum (fun ω' hω' => Finset.sum_nonneg fun p _ => ?_) hω).trans htot
            have hw := LAppCountsAAux.star_star_dotProduct_star_eq_one
              (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
            obtain ⟨hQH, hQ2⟩ := LAppSignedLAAux.regCountProj_pair_isHermitian_idem ℛ
              (hdisj ω' hω') hw p.1 p.2
            rw [← show ∑ x, ‖((regCountProj ℛ (S_pos ω') (star (WithLp.ofLp z)) p.1 *
                    regCountProj ℛ (S_neg ω') (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω') x‖ ^ 2 =
                (star (ξ ω') ⬝ᵥ ((regCountProj ℛ (S_pos ω') (star (WithLp.ofLp z)) p.1 *
                    regCountProj ℛ (S_neg ω') (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω')).re by
              rw [LAppSignedLAAux.normSq_mulVec_eq', hQH.eq, hQ2]]
            exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          calc _ ≤ ((sphereNet (TC.Dat k)).card : ℝ) *
                  (c₂ * Real.exp (-(6 * (u₀ + (j : ℝ)) * n))) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum h1
            _ ≤ Real.exp (5 * n) * (c₂ * Real.exp (-(6 * (u₀ + (j : ℝ)) * n))) :=
                mul_le_mul_of_nonneg_right (by simpa only [hcard_dat] using card_sphereNet_le_exp (TC.Dat k))
                  (by positivity)
            _ = c₂ * Real.exp (5 * n - 6 * (u₀ + (j : ℝ)) * n) := by
                rw [mul_comm c₂, ← mul_assoc, ← Real.exp_add]; ring_nf
            _ ≤ c₂ * Real.exp (-((u₀ + (j : ℝ)) * n)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₂
        nlinarith [sq_nonneg C_B]
      have hs_j : Summable fun j : ℕ =>
          (a * (u₀ + (j : ℝ) + 1)) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n)) := by
        have hr_le : Real.exp (-(n / 2)) ≤ 2 / 3 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)]
          linarith [Real.add_one_le_exp (n / 2)]
        have hgeom := (summable_geometric_of_lt_one (Real.exp_pos (-(n / 2))).le
          (lt_of_le_of_lt hr_le (by norm_num))).mul_left (32 * a ^ 2 * Real.exp (-(u₀ * n / 2)))
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hgeom
        set t : ℝ := u₀ + (j : ℝ)
        have ht : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hsq_exp : (t * n / 2) ^ 2 / 2 ≤ Real.exp (t * n / 2) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ t * n / 2 by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          nlinarith
        have htn : t ≤ t * n := by nlinarith
        have ht2 : t ^ 2 ≤ (t * n) ^ 2 := by nlinarith
        have h1 : (t + 1) ^ 2 ≤ 32 * Real.exp (t * n / 2) := by nlinarith
        have hpow : Real.exp (t * n / 2) * Real.exp (-(t * n)) =
            Real.exp (-(u₀ * n / 2)) * Real.exp (-(n / 2)) ^ j := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [t]; ring
        calc (a * (t + 1)) ^ 2 * Real.exp (-(t * n))
            = a ^ 2 * ((t + 1) ^ 2 * Real.exp (-(t * n))) := by ring
          _ ≤ a ^ 2 * (32 * Real.exp (t * n / 2) * Real.exp (-(t * n))) := by gcongr
          _ = 32 * a ^ 2 * Real.exp (-(u₀ * n / 2)) * Real.exp (-(n / 2)) ^ j := by
              rw [mul_assoc 32, hpow]; ring
      calc ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
              μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}
          ≤ ∑' j : ℕ, ENNReal.ofReal (C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) *
              ((a * (u₀ + (j : ℝ) + 1)) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n)))) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal <| by
              calc (a * (u₀ + (j : ℝ) + 1)) ^ 2 * (μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal
                  ≤ (a * (u₀ + (j : ℝ) + 1)) ^ 2 *
                      (C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) * Real.exp (-((u₀ + (j : ℝ)) * n))) :=
                    mul_le_mul_of_nonneg_left (hb_j j) (sq_nonneg _)
                _ = _ := by ring
        _ = ENNReal.ofReal (∑' j : ℕ, C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) *
              ((a * (u₀ + (j : ℝ) + 1)) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n)))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs_j.mul_left _)).symm
    have hreal : ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂μ ≤
        (a * u₀) ^ 2 * μ.real Set.univ +
          (∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
            μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        (continuous_gaussDiff_norm.pow 2).aestronglyMeasurable]
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, htsum_ne_top⟩) hlint
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top htsum_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at htr
    refine hle1.trans (hreal.trans (add_le_add_left ?_ _))
    rw [hψ_mass ω hω]
    exact mul_le_mul_of_nonneg_left
      ((TC.sum_norm_sq_mulVec_le _ _).trans (by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (LAppSignedLAAux.norm_op1_one_le ℛ Y) 2
        nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖(B ω *ᵥ ξ ω) x‖]))
      (sq_nonneg _)
  -- Now sum `hsplit_ω` over `ω ∈ G`, exchange `∑ ω ∈ G` with `∑' j`, and plug in `hcount`.
  have htsum_ne_top_ω : ∀ (ω : ι) (hω : ω ∈ G),
      ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
        (∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α))
          {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} ≠ ⊤ := fun ω hω => by
    set μ := ∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α)
    have hfin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' j : ℕ, C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) *
        ((a * (u₀ + (j : ℝ) + 1)) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n))))) ENNReal.ofReal_ne_top ?_
    have hb_j : ∀ j : ℕ, μ.real {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} ≤
        C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) * Real.exp (-((u₀ + (j : ℝ)) * n)) := fun j => by
      refine (htail_ω ω hω j).trans ?_
      have hbad_le : ∑ z ∈ sphereNet (TC.Dat k),
          ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
              (fun p => ⌊c₁ * (u₀ + (j : ℝ)) * r_scale⌋₊ < p.1 + p.2 ∨
                24 * Real.sqrt (1 + c₁) * (u₀ + (j : ℝ)) * Real.sqrt (n * r_scale) <
                  |(p.1 : ℝ) - (p.2 : ℝ)|),
            (star (ξ ω) ⬝ᵥ
              ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re ≤
          c₂ * Real.exp (-((u₀ + (j : ℝ)) * n)) := by
        have h1 : ∀ z ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                (fun p => ⌊c₁ * (u₀ + (j : ℝ)) * r_scale⌋₊ < p.1 + p.2 ∨
                  24 * Real.sqrt (1 + c₁) * (u₀ + (j : ℝ)) * Real.sqrt (n * r_scale) <
                    |(p.1 : ℝ) - (p.2 : ℝ)|),
              (star (ξ ω) ⬝ᵥ
                ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re ≤
            c₂ * Real.exp (-(6 * (u₀ + (j : ℝ)) * n)) := fun z hz => by
          have htot := hcount (u₀ + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j]) z hz
          refine (Finset.single_le_sum (fun ω' hω' => Finset.sum_nonneg fun p _ => ?_) hω).trans htot
          have hw := LAppCountsAAux.star_star_dotProduct_star_eq_one
            (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
          obtain ⟨hQH, hQ2⟩ := LAppSignedLAAux.regCountProj_pair_isHermitian_idem ℛ
            (hdisj ω' hω') hw p.1 p.2
          rw [← show ∑ x, ‖((regCountProj ℛ (S_pos ω') (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω') (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω') x‖ ^ 2 =
              (star (ξ ω') ⬝ᵥ ((regCountProj ℛ (S_pos ω') (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω') (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω')).re by
            rw [LAppSignedLAAux.normSq_mulVec_eq', hQH.eq, hQ2]]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ ((sphereNet (TC.Dat k)).card : ℝ) *
                (c₂ * Real.exp (-(6 * (u₀ + (j : ℝ)) * n))) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_le_sum h1
          _ ≤ Real.exp (5 * n) * (c₂ * Real.exp (-(6 * (u₀ + (j : ℝ)) * n))) :=
              mul_le_mul_of_nonneg_right
                (by simpa only [hcard_dat] using card_sphereNet_le_exp (TC.Dat k)) (by positivity)
          _ = c₂ * Real.exp (5 * n - 6 * (u₀ + (j : ℝ)) * n) := by
              rw [mul_comm c₂, ← mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ c₂ * Real.exp (-((u₀ + (j : ℝ)) * n)) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) hc₂
      nlinarith [sq_nonneg C_B]
    have hs_j : Summable fun j : ℕ =>
        (a * (u₀ + (j : ℝ) + 1)) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n)) := by
      have hr_le : Real.exp (-(n / 2)) ≤ 2 / 3 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)]
        linarith [Real.add_one_le_exp (n / 2)]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
        ((summable_geometric_of_lt_one (Real.exp_pos (-(n / 2))).le
          (lt_of_le_of_lt hr_le (by norm_num))).mul_left (32 * a ^ 2 * Real.exp (-(u₀ * n / 2))))
      set t : ℝ := u₀ + (j : ℝ)
      have ht : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hsq_exp : (t * n / 2) ^ 2 / 2 ≤ Real.exp (t * n / 2) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ t * n / 2 by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
        nlinarith
      have ht2 : t ^ 2 ≤ (t * n) ^ 2 := by
        have htn : t ≤ t * n := by nlinarith
        nlinarith
      have h1 : (t + 1) ^ 2 ≤ 32 * Real.exp (t * n / 2) := by nlinarith
      have hpow : Real.exp (t * n / 2) * Real.exp (-(t * n)) =
          Real.exp (-(u₀ * n / 2)) * Real.exp (-(n / 2)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [t]; ring
      calc (a * (t + 1)) ^ 2 * Real.exp (-(t * n))
          = a ^ 2 * ((t + 1) ^ 2 * Real.exp (-(t * n))) := by ring
        _ ≤ a ^ 2 * (32 * Real.exp (t * n / 2) * Real.exp (-(t * n))) := by gcongr
        _ = 32 * a ^ 2 * Real.exp (-(u₀ * n / 2)) * Real.exp (-(n / 2)) ^ j := by
            rw [mul_assoc 32, hpow]; ring
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs_j.mul_left _)]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (a * (u₀ + (j : ℝ) + 1)) ^ 2 * (μ {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal
        ≤ (a * (u₀ + (j : ℝ) + 1)) ^ 2 *
            (C_B ^ 2 * (c₂ + 4 * ∑ x, ‖ξ ω x‖ ^ 2) * Real.exp (-((u₀ + (j : ℝ)) * n))) :=
          mul_le_mul_of_nonneg_left (hb_j j) (sq_nonneg _)
      _ = _ := by ring
  let μω (ω : ι) : Measure ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    if hω : ω ∈ G then ∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α) else 0
  have htsum_swap : ∀ (s : Finset ι) (f : ι → ℕ → ℝ≥0∞),
      ∑ ω ∈ s, ∑' j : ℕ, f ω j = ∑' j : ℕ, ∑ ω ∈ s, f ω j := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [ih, ENNReal.tsum_add]
  calc ∑ ω ∈ G, ∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ (B ω *ᵥ ξ ω)) x‖ ^ 2
      ≤ ∑ ω ∈ G, ((a * u₀) ^ 2 * ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2 +
          (∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
            μω ω {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal) :=
        Finset.sum_le_sum fun ω hω => by
          simpa only [μω, dif_pos hω] using hsplit_ω ω hω
    _ = (a * u₀) ^ 2 * (∑ ω ∈ G, ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2) +
          (∑ ω ∈ G, ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
            μω ω {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          ENNReal.toReal_sum fun ω hω => by simpa only [μω, dif_pos hω] using htsum_ne_top_ω ω hω]
    _ = (a * u₀) ^ 2 * (∑ ω ∈ G, ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2) +
          (∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
            ∑ ω ∈ G, μω ω {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}).toReal := by
        congr 2
        rw [htsum_swap]
        refine tsum_congr fun j => (Finset.mul_sum ..).symm
    _ ≤ (a * u₀) ^ 2 * (∑ ω ∈ G, ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2) +
          96 * (c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 *
            Real.exp (-(u₀ * n / 2)) := by
        refine add_le_add le_rfl ?_
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        have hstep_j : ∀ j : ℕ,
            ∑ ω ∈ G, μω ω {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} ≤
            ENNReal.ofReal ((c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 *
              Real.exp (-((u₀ + (j : ℝ)) * n))) := fun j => by
          have hfin_ω : ∀ ω ∈ G, μω ω {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} ≠ ⊤ := fun ω hω => by
            dsimp only [μω]; rw [dif_pos hω]
            haveI : IsFiniteMeasure (∑ z ∈ Iω ω hω, ∑ α,
                gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α)) := inferInstance
            exact measure_ne_top _ _
          rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr hfin_ω),
            ENNReal.toReal_sum hfin_ω]
          refine ENNReal.ofReal_le_ofReal ?_
          set u := u₀ + (j : ℝ)
          calc ∑ ω ∈ G, (μω ω).real {g | a * u < ‖gaussDiff g.1 g.2‖}
              ≤ ∑ ω ∈ G, C_B ^ 2 *
                  ((∑ z ∈ sphereNet (TC.Dat k),
                    ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                        (fun p => ⌊c₁ * u * r_scale⌋₊ < p.1 + p.2 ∨
                          24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale) <
                            |(p.1 : ℝ) - (p.2 : ℝ)|),
                      (star (ξ ω) ⬝ᵥ
                        ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
                  4 * Real.exp (-(u * n)) * ∑ x, ‖ξ ω x‖ ^ 2) :=
                Finset.sum_le_sum fun ω hω => by
                  simpa only [μω, dif_pos hω] using htail_ω ω hω j
            _ = C_B ^ 2 * ((∑ z ∈ sphereNet (TC.Dat k), ∑ ω ∈ G,
                  ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                      (fun p => ⌊c₁ * u * r_scale⌋₊ < p.1 + p.2 ∨
                        24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale) <
                          |(p.1 : ℝ) - (p.2 : ℝ)|),
                    (star (ξ ω) ⬝ᵥ
                      ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                        regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
                  4 * Real.exp (-(u * n)) * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
            _ ≤ C_B ^ 2 * (((sphereNet (TC.Dat k)).card : ℝ) * (c₂ * Real.exp (-(6 * u * n))) +
                  4 * Real.exp (-(u * n)) * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) := by
                refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (sq_nonneg C_B)
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun z hz =>
                  hcount u (by linarith [Nat.cast_nonneg (α := ℝ) j]) z hz
            _ ≤ (c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * Real.exp (-(u * n)) := by
                have hnet : ((sphereNet (TC.Dat k)).card : ℝ) * (c₂ * Real.exp (-(6 * u * n))) ≤
                    c₂ * Real.exp (-(u * n)) := by
                  calc ((sphereNet (TC.Dat k)).card : ℝ) * (c₂ * Real.exp (-(6 * u * n)))
                      ≤ Real.exp (5 * n) * (c₂ * Real.exp (-(6 * u * n))) :=
                        mul_le_mul_of_nonneg_right
                          (by simpa only [hcard_dat] using card_sphereNet_le_exp (TC.Dat k))
                          (by positivity)
                    _ = c₂ * Real.exp (5 * n - 6 * u * n) := by
                        rw [mul_comm c₂, ← mul_assoc, ← Real.exp_add]; ring_nf
                    _ ≤ c₂ * Real.exp (-(u * n)) :=
                        mul_le_mul_of_nonneg_left
                          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) hc₂
                nlinarith [sq_nonneg C_B]
        have hs_j : Summable fun j : ℕ =>
            (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n)) := by
          have hr_le : Real.exp (-(n / 2)) ≤ 2 / 3 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)]
            linarith [Real.add_one_le_exp (n / 2)]
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
            ((summable_geometric_of_lt_one (Real.exp_pos (-(n / 2))).le
              (lt_of_le_of_lt hr_le (by norm_num))).mul_left (32 * Real.exp (-(u₀ * n / 2))))
          set t : ℝ := u₀ + (j : ℝ)
          have ht : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have hsq_exp : (t * n / 2) ^ 2 / 2 ≤ Real.exp (t * n / 2) := by
            have := Real.sum_le_exp_of_nonneg (show 0 ≤ t * n / 2 by positivity) 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
            nlinarith
          have htn : t ≤ t * n := by nlinarith
          have ht2 : t ^ 2 ≤ (t * n) ^ 2 := by nlinarith
          have h1 : (t + 1) ^ 2 ≤ 32 * Real.exp (t * n / 2) := by nlinarith
          have hpow : Real.exp (t * n / 2) * Real.exp (-(t * n)) =
              Real.exp (-(u₀ * n / 2)) * Real.exp (-(n / 2)) ^ j := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [t]; ring
          calc (t + 1) ^ 2 * Real.exp (-(t * n))
              ≤ 32 * Real.exp (t * n / 2) * Real.exp (-(t * n)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 32 * Real.exp (-(u₀ * n / 2)) * Real.exp (-(n / 2)) ^ j := by
                rw [mul_assoc, hpow]; ring
        calc ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) *
                ∑ ω ∈ G, μω ω {g | a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖}
            ≤ ∑' j : ℕ, ENNReal.ofReal ((c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 *
                ((u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n)))) := by
              refine ENNReal.tsum_le_tsum fun j => ?_
              refine (mul_le_mul_right (hstep_j j) _).trans_eq ?_
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
          _ = ENNReal.ofReal ((c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 *
                ∑' j : ℕ, (u₀ + (j : ℝ) + 1) ^ 2 * Real.exp (-((u₀ + (j : ℝ)) * n))) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs_j.mul_left _),
                tsum_mul_left]
          _ ≤ ENNReal.ofReal (96 * (c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 *
                Real.exp (-(u₀ * n / 2))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h := mul_le_mul_of_nonneg_left (LAppSignedLAAux.tsum_sq_mul_exp_le hu₀ hn1)
                (show 0 ≤ (c₂ + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 by positivity)
              linarith

/-- Convenience wrapper for `signedBellSum_sq_le_of_tails` separating the unsigned count tail
`R < K` and the signed-difference tail `δ < |K₁ - K₂|` via `sum_regCountProj_pair_le`. -/
theorem regSignedBellSum_sq_le_of_count_and_diff {ι : Type*} (Y : TC.Addr L)
    (S_pos S_neg : ι → Finset (TC.Addr L)) (G : Finset ι)
    (hdisj : ∀ ω ∈ G, Disjoint (S_pos ω) (S_neg ω))
    (hY : ∀ ω ∈ G, Y ∉ S_pos ω ∧ Y ∉ S_neg ω)
    (ξ : ι → Ω → ℂ)
    (hsupp : ∀ ω ∈ G, regPresProj ℛ (S_pos ω ∪ S_neg ω) *ᵥ ξ ω = ξ ω)
    (B : ι → Matrix Ω Ω ℂ) {C_B : ℝ} (hCB : 0 ≤ C_B)
    (hB_norm : ∀ ω ∈ G, ‖B ω‖ ≤ C_B)
    (hB_comm : ∀ ω ∈ G, ∀ addr ∈ S_pos ω ∪ S_neg ω, ∀ A : CMatrix (TC.Dat k),
      Commute (B ω) (ℛ.op1 addr A))
    {r_scale c₁ u₀ c_cnt c_diff : ℝ} (hr : (2 : ℝ) ^ k ≤ r_scale) (hc₁ : 0 ≤ c₁)
    (hu₀ : 1 ≤ u₀) (hccnt : 0 ≤ c_cnt) (hcdiff : 0 ≤ c_diff)
    (hcnt : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet (TC.Dat k),
      let n : ℝ := (2 : ℝ) ^ k
      let w : TC.Dat k → ℂ := star (WithLp.ofLp z)
      let R : ℕ := ⌊c₁ * u * r_scale⌋₊
      ∑ ω ∈ G,
        ∑ K ∈ (Finset.range ((S_pos ω ∪ S_neg ω).card + 1)).filter (fun K => R < K),
          (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S_pos ω ∪ S_neg ω) w K *ᵥ ξ ω)).re ≤
        c_cnt * Real.exp (-(6 * u * n)))
    (hdiff : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet (TC.Dat k),
      let n : ℝ := (2 : ℝ) ^ k
      let w : TC.Dat k → ℂ := star (WithLp.ofLp z)
      let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
      ∑ ω ∈ G,
        ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
            (fun p => δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          (star (ξ ω) ⬝ᵥ
            ((regCountProj ℛ (S_pos ω) w p.1 * regCountProj ℛ (S_neg ω) w p.2) *ᵥ ξ ω)).re ≤
        c_diff * Real.exp (-(6 * u * n))) :
    let n : ℝ := (2 : ℝ) ^ k
    let a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / n)
    ∑ ω ∈ G, ∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ (B ω *ᵥ ξ ω)) x‖ ^ 2 ≤
      (a * u₀) ^ 2 * (∑ ω ∈ G, ∑ x, ‖(B ω *ᵥ ξ ω) x‖ ^ 2) +
        96 * (c_cnt + c_diff + 4 * ∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) * C_B ^ 2 * a ^ 2 *
          Real.exp (-(u₀ * n / 2)) := by
  refine signedBellSum_sq_le_of_tails ℛ Y S_pos S_neg G hdisj hY ξ hsupp B hCB hB_norm hB_comm
    hr hc₁ hu₀ (add_nonneg hccnt hcdiff) fun u hu z hz => ?_
  dsimp only
  have hw : star (star (WithLp.ofLp z)) ⬝ᵥ star (WithLp.ofLp z) = 1 :=
    LAppCountsAAux.star_star_dotProduct_star_eq_one
      (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
  calc ∑ ω ∈ G,
        ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
            (fun p => ⌊c₁ * u * r_scale⌋₊ < p.1 + p.2 ∨
              24 * Real.sqrt (1 + c₁) * u * Real.sqrt ((2 : ℝ) ^ k * r_scale) <
                |(p.1 : ℝ) - (p.2 : ℝ)|),
          (star (ξ ω) ⬝ᵥ
            ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re
      ≤ ∑ ω ∈ G,
          ((∑ K ∈ (Finset.range ((S_pos ω ∪ S_neg ω).card + 1)).filter
              (fun K => ⌊c₁ * u * r_scale⌋₊ < K),
              (star (ξ ω) ⬝ᵥ
                (regCountProj ℛ (S_pos ω ∪ S_neg ω) (star (WithLp.ofLp z)) K *ᵥ ξ ω)).re) +
           (∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
              (fun p => 24 * Real.sqrt (1 + c₁) * u * Real.sqrt ((2 : ℝ) ^ k * r_scale) <
                |(p.1 : ℝ) - (p.2 : ℝ)|),
              (star (ξ ω) ⬝ᵥ
                ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                    regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re)) :=
        Finset.sum_le_sum fun ω hω => sum_regCountProj_pair_le ℛ (hdisj ω hω) hw _ _ (ξ ω)
    _ = _ := Finset.sum_add_distrib
    _ ≤ c_cnt * Real.exp (-(6 * u * (2 : ℝ) ^ k)) +
          c_diff * Real.exp (-(6 * u * (2 : ℝ) ^ k)) :=
        add_le_add (hcnt u hu z hz) (hdiff u hu z hz)
    _ = (c_cnt + c_diff) * Real.exp (-(6 * u * (2 : ℝ) ^ k)) := by ring

end RegPairs

end SignedBellSum

end

end Indefinite.LApp
