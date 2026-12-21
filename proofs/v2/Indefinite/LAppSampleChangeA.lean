import Indefinite.LAppDesign
import Indefinite.LAppLoewner

/-!
# Perturbation of trace-normalized sample weights, part A (`LAppSampleChangeA`)

First, self-contained part of `LAppSampleChange`, split at the boundary between the single-register
`n × n` matrix perturbation of `R_X = (C⁻¹ + a X)⁻¹ / av(...)` around `R_* = C / av C` and the
two-register Bell-projector / sample-record layer (`LAppSampleChange` imports and re-exports this
file; consumers import `LAppSampleChange` only).

**Paper.**  Appendix E (`sections/sampling.tex`), `app:remaining`, proof of `eq:samplechange`:
given `C = C_s^v` omitting trial `t` with `I + a S_s^{v,(-t)} ⪰ (3/4) I`, set `R_* = C / av C`,
`X = X_ḡ = (n+1)|ḡ⟩⟨ḡ| - I`, and let `R_X` normalize `(C⁻¹ + a X)⁻¹` to normalized trace one.
Restoring any outcome `g` cannot cause a reset (`I + a S_s^{v,(-t)} + a X ⪰ I/2`).  For
`Δ = R_X - R_*`, the resolvent identity gives
`Δ = -a (n+1) R_X |ḡ⟩⟨ḡ| C + O(a)`, hence `‖Δ‖ = O(a n)` (`= O(1/b)` when `a n = λ/b`).

**Plan.**  Tier C outline Part 5.8 (row `LAppSampleChange`: deps `LAppRecord`,
`LAppDesign`, `LAppLoewner`); lower-bound appendix outline Part 1.D and 2.D, claim `[H28]` steps
(1)–(2), and §5.4 entry `LAppSampleChange`.

## Contents

* `sampleNorm C = ((avg C).re : ℂ)⁻¹ • C`: trace-normalized weight `R = C / av C` (definitionally
  equal to `LAppCalibrationA.normWeight` on `TC.Dat k = LC.Bits k`, without name clash);
  `sampleNorm_isHermitian`, `sampleNorm_eq_avg_inv`, `avg_sampleNorm`.
* `perturbedMat a M g = M + (a : ℂ) • shadow (star g)`: the inverse weight `C⁻¹ + a X_ḡ` after
  restoring outcome `g` at a `B`-slot; `perturbedMat_isHermitian` and `half_le_perturbedMat`
  (no reset: `(3/4) I ⪯ M` and `0 ≤ a ≤ 1/4` give `(1/2) I ⪯ M + a X_ḡ`).
* Operator-norm bounds (`norm_sampleNorm_inv_le`, `norm_sampleNorm_perturbed_le`): under
  `(3/4) I ⪯ M` and `(avg M).re ≤ μ`, `‖R_*‖ ≤ (4/3) μ` and `‖R_X‖ ≤ (8/3) μ`.
* Resolvent decomposition of `Δ = R_X - R_*` ([H28](2)): `sampleDeltaMain`, `sampleDeltaRem`,
  `sampleNorm_sub_eq`, `norm_avg_le_norm`, `norm_sampleDeltaRem_le` (`‖Δ_rem‖ ≤ 19 μ² a`) and
  `norm_sampleDelta_le` (`‖Δ‖ ≤ 29 μ² a n`).
* `sum_norm_sq_sum_conjTranspose_mulVec_le`: Cauchy–Schwarz for a sub-complete Kraus family
  `∑_k K_kᴴ K_k ⪯ 1`, `‖∑_k K_kᴴ u_k‖₂² ≤ ∑_k ‖u_k‖₂²` (used in `LAppSampleChange` for both
  terms of `eq:samplechange`).

## Conventions

* Matrices live on any finite type `ι` with `[Fintype ι] [DecidableEq ι]`, and `[Nonempty ι]`
  whenever dividing by `card ι` or using `avg` lower bounds.  Every statement holds for `card ι = 1`
  (`k = 0`) and for `a = 0`.
* `‖·‖` on matrices is the L2 operator norm (`Matrix.Norms.L2Operator`); squared Euclidean norms
  of plain vectors `v : ι → ℂ` are sums `∑ x, ‖v x‖ ^ 2`.
* Parameterizing by `M = C⁻¹ = I + a S_s^{v,(-t)}` with `(3/4) • 1 ≤ M` avoids double inverses
  (`C = M⁻¹`, `C_X = (perturbedMat a M g)⁻¹`) and automatically yields `M.PosDef`, `3/4 ≤ μ`, and
  `0 < μ`.

## Proof routes

* `norm_sampleNorm_inv_le`: `hMpd := posDef_of_scalar_le (by norm_num) hM`; `3/4 ≤ (avg M).re ≤ μ`
  by `re_avg_mono hM` and `avg_smul_one`, so `0 < μ`; `inv_le_re_avg_inv hMpd havg` gives
  `μ⁻¹ ≤ (avg M⁻¹).re`, hence `((avg M⁻¹).re)⁻¹ ≤ μ`; `norm_inv_le_of_scalar_le` gives
  `‖M⁻¹‖ ≤ 4/3`; multiply in `norm_smul`.
* `norm_sampleNorm_perturbed_le`: `half_le_perturbedMat ha0 ha hM g` gives `M_g.PosDef` and
  `‖M_g⁻¹‖ ≤ 2`; `trace_shadow` on `star g` gives `(avg (shadow (star g))).re = (card ι)⁻¹ ≤ 1`,
  so `(avg M_g).re ≤ μ + a ≤ μ + 1/4 ≤ (4/3) μ` (since `3/4 ≤ μ`); `inv_le_re_avg_inv` gives
  `((avg M_g⁻¹).re)⁻¹ ≤ (4/3) μ`; multiply by `‖M_g⁻¹‖ ≤ 2`.
* `sampleNorm_sub_eq`: both `M` and `M_g := perturbedMat a M g` are `PosDef`, hence invertible
  (`Matrix.PosDef.isUnit`, `Matrix.isUnit_iff_isUnit_det`) with nonzero `avg` (`re_avg_pos`,
  `ofReal_re_avg`).  From `M_g * M_g⁻¹ = 1`, `M⁻¹ * M = 1` and `M_g - M = (a : ℂ) • shadow (star g)`
  derive `M_g⁻¹ - M⁻¹ = -((a : ℂ) • (M_g⁻¹ * shadow (star g) * M⁻¹))`; rewrite `sampleNorm` via
  `sampleNorm_eq_avg_inv`, split `(avg M_g⁻¹)⁻¹ • M_g⁻¹ - (avg M⁻¹)⁻¹ • M⁻¹`, and expand
  `shadow (star g) = ((card ι : ℂ) + 1) • vecMulVec (star g) g - 1` (`star_star`).
* `norm_avg_le_norm`: `‖A.trace‖ ≤ ∑ i, ‖A i i‖ ≤ card ι * ‖A‖`, using
  `‖A i i‖ ≤ ‖A *ᵥ Pi.single i 1‖₂ ≤ ‖A‖` (`TC.sum_norm_sq_mulVec_le`); divide by `card ι`.
* `norm_sampleDeltaRem_le`: from `M⁻¹ - M_g⁻¹ = (a : ℂ) • (M_g⁻¹ * shadow (star g) * M⁻¹)`,
  expand `shadow (star g)` and use `Matrix.trace_mul_comm` and `Matrix.mul_vecMulVec` /
  `Matrix.trace_vecMulVec` to write
  `avg (M_g⁻¹ * shadow (star g) * M⁻¹) = ((n+1)/n) * (star (star g) ⬝ᵥ ((M⁻¹ * M_g⁻¹) *ᵥ star g)) - avg (M_g⁻¹ * M⁻¹)`.
  Bound `‖star v ⬝ᵥ (B *ᵥ v)‖ ≤ ‖B‖` (Cauchy–Schwarz + `TC.sum_norm_sq_mulVec_le`),
  `‖avg (M_g⁻¹ * M⁻¹)‖ ≤ ‖M_g⁻¹ * M⁻¹‖` (`norm_avg_le_norm`), `‖M⁻¹‖ ≤ 4/3`, `‖M_g⁻¹‖ ≤ 2`, and
  `(n+1)/n ≤ 2`, giving `‖avg M⁻¹ - avg M_g⁻¹‖ ≤ 8 a`; combine with
  `((avg M_g⁻¹).re)⁻¹ ≤ (4/3) μ`, `‖sampleNorm M⁻¹‖ ≤ (4/3) μ`, `‖sampleNorm M_g⁻¹‖ ≤ (8/3) μ`,
  and `3/4 ≤ μ` (`(32/9) μ + (128/9) μ² ≤ (512/27) μ² ≤ 19 μ²`).
* `norm_sampleDelta_le`: `sampleNorm_sub_eq`, triangle inequality, `norm_sampleDeltaRem_le`,
  `‖vecMulVec (star g) g‖ ≤ 1` (`TC.norm_le_one_of_isProj`), `n + 1 ≤ 2 n`, `1 ≤ n`, `3/4 ≤ μ`
  (`(64/9) μ (a n) + 19 μ² a ≤ (769/27) μ² (a n) ≤ 29 μ² (a n)`).
* `sum_norm_sq_sum_conjTranspose_mulVec_le`: set `w := ∑ k, (K k)ᴴ *ᵥ u k`; write
  `∑ x, ‖w x‖² = (star w ⬝ᵥ w).re = (∑ k, star (K k *ᵥ w) ⬝ᵥ u k).re`, apply Cauchy–Schwarz per
  `k` and `Real.sum_mul_le_sqrt_mul_sqrt` over `k`, and bound
  `∑ k, ∑ x, ‖(K k *ᵥ w) x‖² = (star w ⬝ᵥ ((∑ k, (K k)ᴴ * K k) *ᵥ w)).re ≤ ∑ x, ‖w x‖²`
  (`TC.sum_norm_sq_mulVec_eq`, `TC.re_dotProduct_mulVec_le_of_le`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Trace-normalized weights and perturbed inverse weights -/

section Norm

variable {ι : Type*} [Fintype ι]

/-- Normalization of a weight matrix to normalized trace one: `R(C) = (av C)⁻¹ • C` (using
`(av C).re` so Hermiticity is preserved unconditionally; definitionally equal to
`LAppCalibrationA.normWeight` on `TC.Dat k = LC.Bits k`). -/
def sampleNorm (C : CMatrix ι) : CMatrix ι :=
  ((avg C).re : ℂ)⁻¹ • C

theorem sampleNorm_isHermitian {C : CMatrix ι} (hC : C.IsHermitian) :
    (sampleNorm C).IsHermitian := by
  show (((avg C).re : ℂ)⁻¹ • C)ᴴ = ((avg C).re : ℂ)⁻¹ • C
  rw [Matrix.conjTranspose_smul, hC.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem sampleNorm_eq_avg_inv {C : CMatrix ι} (hC : C.IsHermitian) :
    sampleNorm C = (avg C)⁻¹ • C := by
  rw [sampleNorm, ofReal_re_avg hC]

theorem avg_sampleNorm [Nonempty ι] {C : CMatrix ι} (hC : C.PosDef) :
    avg (sampleNorm C) = 1 := by
  rw [sampleNorm_eq_avg_inv hC.isHermitian, avg_smul]
  have hpos : 0 < (avg C).re := re_avg_pos hC
  have hne : avg C ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact inv_mul_cancel₀ hne

end Norm

section Perturb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse weight `C⁻¹ + a X_ḡ` after restoring a sampled `B`-slot outcome `g`
(`X_ḡ = shadow (star g) = (n+1)|ḡ⟩⟨ḡ| - I`) to `M = C⁻¹ = I + a S_s^{v,(-t)}`. -/
def perturbedMat (a : ℝ) (M : CMatrix ι) (g : ι → ℂ) : CMatrix ι :=
  M + (a : ℂ) • shadow (star g)

theorem perturbedMat_isHermitian {a : ℝ} {M : CMatrix ι} (hM : M.IsHermitian) (g : ι → ℂ) :
    (perturbedMat a M g).IsHermitian :=
  hM.add ((shadow_isHermitian (star g)).smul (show IsSelfAdjoint (a : ℂ) by simp [IsSelfAdjoint]))

/-- **No reset under restoring one outcome** (`sampling.tex`, `app:remaining`, [H28](1)):
if `(3/4) I ⪯ M` and `0 ≤ a ≤ 1/4`, then `(1/2) I ⪯ M + a X_ḡ` for every vector `g`
(since `X_ḡ ⪰ -I`). -/
theorem half_le_perturbedMat {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) {M : CMatrix ι}
    (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (g : ι → ℂ) :
    ((2⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) ≤ perturbedMat a M g := by
  have hX : (0 : CMatrix ι) ≤ (a : ℂ) • (shadow (star g) + 1) := by
    have h0 : (shadow (star g) + 1).PosSemidef := by
      have h := Matrix.le_iff.1 (neg_one_le_shadow (star g))
      rwa [sub_neg_eq_add] at h
    exact (h0.smul (Complex.zero_le_real.2 ha0)).nonneg
  have hM0 : (0 : CMatrix ι) ≤ M - ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) := sub_nonneg.2 hM
  have hc0 : (0 : CMatrix ι) ≤ (((1 / 4 - a : ℝ) : ℂ)) • (1 : CMatrix ι) :=
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))).nonneg
  have hsum : (0 : CMatrix ι) ≤
      (M - ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι)) + (a : ℂ) • (shadow (star g) + 1) +
        (((1 / 4 - a : ℝ) : ℂ)) • (1 : CMatrix ι) :=
    add_nonneg (add_nonneg hM0 hX) hc0
  have heq : (M - ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι)) + (a : ℂ) • (shadow (star g) + 1) +
      (((1 / 4 - a : ℝ) : ℂ)) • (1 : CMatrix ι) =
      perturbedMat a M g - ((2⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) := by
    rw [perturbedMat, smul_add]
    push_cast
    module
  rw [heq, sub_nonneg] at hsum
  exact hsum

/-- Operator-norm bound on `R_* = C / av C`: under `(3/4) I ⪯ M` and `av M ≤ μ`,
`‖R_*‖ ≤ (4/3) μ`. -/
theorem norm_sampleNorm_inv_le [Nonempty ι] {M : CMatrix ι} {μ : ℝ}
    (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ) :
    ‖sampleNorm M⁻¹‖ ≤ (4 / 3 : ℝ) * μ := by
  have hMpd : M.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
  have h34 : (3 / 4 : ℝ) ≤ (avg M).re := by
    have h := re_avg_mono hM
    rwa [avg_smul_one, Complex.ofReal_re] at h
  have hμ : 0 < μ := by linarith
  have hinv_avg : μ⁻¹ ≤ (avg M⁻¹).re := inv_le_re_avg_inv hMpd havg
  have hpos : 0 < (avg M⁻¹).re := lt_of_lt_of_le (inv_pos.2 hμ) hinv_avg
  have hscalar : ((avg M⁻¹).re)⁻¹ ≤ μ := (inv_le_comm₀ hpos hμ).2 hinv_avg
  have hnorm : ‖M⁻¹‖ ≤ 4 / 3 := by
    have h := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
    norm_num at h
    exact h
  rw [sampleNorm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc ((avg M⁻¹).re)⁻¹ * ‖M⁻¹‖ ≤ μ * (4 / 3) :=
        mul_le_mul hscalar hnorm (norm_nonneg _) hμ.le
    _ = (4 / 3 : ℝ) * μ := by ring

/-- Operator-norm bound on `R_X = C_X / av C_X`: under `(3/4) I ⪯ M`, `av M ≤ μ`, and
`0 ≤ a ≤ 1/4`, `‖R_X‖ ≤ (8/3) μ` for every unit vector `g`. -/
theorem norm_sampleNorm_perturbed_le [Nonempty ι] {a μ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ)
    {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    ‖sampleNorm (perturbedMat a M g)⁻¹‖ ≤ (8 / 3 : ℝ) * μ := by
  have hMg : ((2⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) ≤ perturbedMat a M g :=
    half_le_perturbedMat ha0 ha hM g
  have hMgpd : (perturbedMat a M g).PosDef :=
    posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) hMg
  have h34 : (3 / 4 : ℝ) ≤ μ := by
    have h := re_avg_mono hM
    rw [avg_smul_one, Complex.ofReal_re] at h
    linarith
  have hμ : 0 < μ := by linarith
  have hg_star : star (star g) ⬝ᵥ star g = 1 := by
    rw [star_star, dotProduct_comm]
    exact hg
  have havg_shadow : (avg (shadow (star g))).re ≤ 1 := by
    rw [avg, trace_shadow hg_star, Complex.div_natCast_re, Complex.one_re]
    have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    exact div_le_one_of_le₀ hn (by positivity)
  have havg_Mg : (avg (perturbedMat a M g)).re ≤ (4 / 3 : ℝ) * μ := by
    rw [perturbedMat, avg_add, avg_smul, Complex.add_re, Complex.re_ofReal_mul]
    nlinarith
  have hinv_avg : ((4 / 3 : ℝ) * μ)⁻¹ ≤ (avg (perturbedMat a M g)⁻¹).re :=
    inv_le_re_avg_inv hMgpd havg_Mg
  have hpos : 0 < (avg (perturbedMat a M g)⁻¹).re :=
    lt_of_lt_of_le (inv_pos.2 (by positivity)) hinv_avg
  have hscalar : ((avg (perturbedMat a M g)⁻¹).re)⁻¹ ≤ (4 / 3 : ℝ) * μ :=
    (inv_le_comm₀ hpos (by positivity)).2 hinv_avg
  have hnorm : ‖(perturbedMat a M g)⁻¹‖ ≤ 2 := by
    have h := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) hMg
    norm_num at h
    exact h
  rw [sampleNorm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc ((avg (perturbedMat a M g)⁻¹).re)⁻¹ * ‖(perturbedMat a M g)⁻¹‖
      ≤ (4 / 3 : ℝ) * μ * 2 := mul_le_mul hscalar hnorm (norm_nonneg _) (by positivity)
    _ = (8 / 3 : ℝ) * μ := by ring

/-! ### Resolvent decomposition of `Δ = R_X - R_*` ([H28](2)) -/

/-- The leading rank-one term `-a (n + 1) R_X |ḡ⟩⟨ḡ| C` of `Δ = R_X - R_*` ([H28](2)). -/
def sampleDeltaMain (a : ℝ) (M : CMatrix ι) (g : ι → ℂ) : CMatrix ι :=
  -((a * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ) •
    (sampleNorm (perturbedMat a M g)⁻¹ * vecMulVec (star g) g * M⁻¹)

/-- The `O(a)` remainder of `Δ = R_X - R_*` ([H28](2)):
`a R_X C + ((av C - av C_X) / av C_X) R_*`. -/
def sampleDeltaRem (a : ℝ) (M : CMatrix ι) (g : ι → ℂ) : CMatrix ι :=
  (a : ℂ) • (sampleNorm (perturbedMat a M g)⁻¹ * M⁻¹) +
    ((avg M⁻¹ - avg (perturbedMat a M g)⁻¹) / avg (perturbedMat a M g)⁻¹) • sampleNorm M⁻¹

omit [DecidableEq ι] in
private theorem avg_ne_zero_of_posDef [Nonempty ι] {A : CMatrix ι} (hA : A.PosDef) :
    avg A ≠ 0 := by
  have hpos : 0 < (avg A).re := re_avg_pos hA
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem inv_sub_inv_perturbedMat [Nonempty ι] {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (g : ι → ℂ) :
    (perturbedMat a M g)⁻¹ - M⁻¹ =
      -((a : ℂ) • ((perturbedMat a M g)⁻¹ * shadow (star g) * M⁻¹)) := by
  have hMpd : M.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
  have hMgpd : (perturbedMat a M g).PosDef :=
    posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (half_le_perturbedMat ha0 ha hM g)
  have hMd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hMpd.isUnit
  have hMgd : IsUnit (perturbedMat a M g).det :=
    (Matrix.isUnit_iff_isUnit_det (perturbedMat a M g)).1 hMgpd.isUnit
  calc (perturbedMat a M g)⁻¹ - M⁻¹
      = (perturbedMat a M g)⁻¹ * (M * M⁻¹) - ((perturbedMat a M g)⁻¹ * perturbedMat a M g) * M⁻¹ := by
          rw [Matrix.mul_nonsing_inv M hMd, Matrix.nonsing_inv_mul _ hMgd, Matrix.mul_one,
            Matrix.one_mul]
    _ = (perturbedMat a M g)⁻¹ * (M - perturbedMat a M g) * M⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = -((a : ℂ) • ((perturbedMat a M g)⁻¹ * shadow (star g) * M⁻¹)) := by
          have hsub : M - perturbedMat a M g = -((a : ℂ) • shadow (star g)) := by
            rw [perturbedMat]; abel
          rw [hsub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Resolvent decomposition of `Δ = R_X - R_*`** ([H28](2)):
`R_X - R_* = -a (n + 1) R_X |ḡ⟩⟨ḡ| C + Δ_rem`. -/
theorem sampleNorm_sub_eq [Nonempty ι] {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (g : ι → ℂ) :
    sampleNorm (perturbedMat a M g)⁻¹ - sampleNorm M⁻¹ =
      sampleDeltaMain a M g + sampleDeltaRem a M g := by
  set Mg := perturbedMat a M g
  have hMpd : M.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
  have hMgpd : Mg.PosDef :=
    posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (half_le_perturbedMat ha0 ha hM g)
  have hMne : avg M⁻¹ ≠ 0 := avg_ne_zero_of_posDef hMpd.inv
  have hMgne : avg Mg⁻¹ ≠ 0 := avg_ne_zero_of_posDef hMgpd.inv
  have hres := inv_sub_inv_perturbedMat ha0 ha hM g
  have hcoeff : (avg Mg⁻¹)⁻¹ - (avg M⁻¹)⁻¹ = ((avg M⁻¹ - avg Mg⁻¹) / avg Mg⁻¹) * (avg M⁻¹)⁻¹ := by
    field_simp
  have hmain : (avg Mg⁻¹)⁻¹ • (Mg⁻¹ - M⁻¹) =
      sampleDeltaMain a M g + (a : ℂ) • (sampleNorm Mg⁻¹ * M⁻¹) := by
    rw [hres, smul_neg, smul_comm, sampleNorm_eq_avg_inv hMgpd.inv.isHermitian, sampleDeltaMain]
    rw [show shadow (star g) = ((Fintype.card ι : ℂ) + 1) • vecMulVec (star g) g - 1 by
      rw [shadow, star_star]]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_sub, smul_smul, neg_sub]
    push_cast
    rw [sub_eq_add_neg, add_comm]
    congr 1
    rw [sampleNorm_eq_avg_inv hMgpd.inv.isHermitian, ← neg_smul]
    simp only [Matrix.smul_mul, smul_smul]
    congr 1
    dsimp only [Mg]
    ring
  calc sampleNorm Mg⁻¹ - sampleNorm M⁻¹
      = (avg Mg⁻¹)⁻¹ • Mg⁻¹ - (avg M⁻¹)⁻¹ • M⁻¹ := by
          rw [sampleNorm_eq_avg_inv hMgpd.inv.isHermitian, sampleNorm_eq_avg_inv hMpd.inv.isHermitian]
    _ = (avg Mg⁻¹)⁻¹ • (Mg⁻¹ - M⁻¹) + ((avg Mg⁻¹)⁻¹ - (avg M⁻¹)⁻¹) • M⁻¹ := by
          rw [smul_sub, sub_smul]; abel
    _ = sampleDeltaMain a M g + (a : ℂ) • (sampleNorm Mg⁻¹ * M⁻¹) +
          ((avg M⁻¹ - avg Mg⁻¹) / avg Mg⁻¹) • sampleNorm M⁻¹ := by
          rw [hmain, hcoeff, mul_smul, ← sampleNorm_eq_avg_inv hMpd.inv.isHermitian]
    _ = sampleDeltaMain a M g + sampleDeltaRem a M g := by
          rw [sampleDeltaRem, add_assoc]

/-- The normalized trace is bounded in modulus by the operator norm: `|av A| ≤ ‖A‖`. -/
theorem norm_avg_le_norm [Nonempty ι] (A : CMatrix ι) : ‖avg A‖ ≤ ‖A‖ := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hdiag : ∀ i : ι, ‖A i i‖ ≤ ‖A‖ := fun i => by
    have hmul := TC.sum_norm_sq_mulVec_le A (Pi.single i (1 : ℂ))
    have hunit : ∑ j : ι, ‖(Pi.single i (1 : ℂ) : ι → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcol : (A *ᵥ Pi.single i (1 : ℂ)) i = A i i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hle : ‖A i i‖ ^ 2 ≤ ∑ j : ι, ‖(A *ᵥ Pi.single i (1 : ℂ)) j‖ ^ 2 := by
      rw [← hcol]
      exact Finset.single_le_sum (f := fun j => ‖(A *ᵥ Pi.single i (1 : ℂ)) j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hunit, mul_one] at hmul
    nlinarith [hle, hmul, norm_nonneg (A i i), norm_nonneg A]
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  calc ‖A.trace‖ = ‖∑ i : ι, A i i‖ := rfl
    _ ≤ ∑ i : ι, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => hdiag i
    _ = ‖A‖ * (Fintype.card ι : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem norm_quad_le_norm (B : CMatrix ι) {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ‖star v ⬝ᵥ (B *ᵥ v)‖ ≤ ‖B‖ := by
  have hv_sq : ∑ i : ι, ‖v i‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hv
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h
    convert h using 2 with i
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : ‖star v ⬝ᵥ (B *ᵥ v)‖ ≤ ∑ i : ι, ‖v i‖ * ‖(B *ᵥ v) i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
  have hcs : (∑ i : ι, ‖v i‖ * ‖(B *ᵥ v) i‖) ^ 2 ≤
      (∑ i : ι, ‖v i‖ ^ 2) * ∑ i : ι, ‖(B *ᵥ v) i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hmul := TC.sum_norm_sq_mulVec_le B v
  rw [hv_sq, one_mul] at hcs
  rw [hv_sq, mul_one] at hmul
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, hcs, hmul,
    norm_nonneg (star v ⬝ᵥ (B *ᵥ v)), norm_nonneg B]

/-- **Bound on the `O(a)` remainder of `Δ`** ([H28](2)): `‖Δ_rem‖ ≤ 19 μ² a`. -/
theorem norm_sampleDeltaRem_le [Nonempty ι] {a μ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ)
    {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    ‖sampleDeltaRem a M g‖ ≤ 19 * μ ^ 2 * a := by
  set Mg := perturbedMat a M g
  have hMpd : M.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
  have hMg : ((2⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) ≤ Mg := half_le_perturbedMat ha0 ha hM g
  have hMgpd : Mg.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) hMg
  have h34 : (3 / 4 : ℝ) ≤ μ := by
    have h := re_avg_mono hM
    rw [avg_smul_one, Complex.ofReal_re] at h
    linarith
  have hμ : 0 < μ := by linarith
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hnorm_C : ‖M⁻¹‖ ≤ 4 / 3 := by
    have h := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
    norm_num at h; exact h
  have hnorm_CX : ‖Mg⁻¹‖ ≤ 2 := by
    have h := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) hMg
    norm_num at h; exact h
  have hnorm_Rstar : ‖sampleNorm M⁻¹‖ ≤ (4 / 3 : ℝ) * μ := norm_sampleNorm_inv_le hM havg
  have hnorm_RX : ‖sampleNorm Mg⁻¹‖ ≤ (8 / 3 : ℝ) * μ :=
    norm_sampleNorm_perturbed_le ha0 ha hM havg hg
  have havg_Mg_inv_norm : ‖(avg Mg⁻¹)⁻¹‖ ≤ (4 / 3 : ℝ) * μ := by
    have havg_shadow : (avg (shadow (star g))).re ≤ 1 := by
      have hg_star : star (star g) ⬝ᵥ star g = 1 := by rw [star_star, dotProduct_comm]; exact hg
      rw [avg, trace_shadow hg_star, Complex.div_natCast_re, Complex.one_re]
      exact div_le_one_of_le₀ hn_ge1 hn_pos.le
    have havg_Mg : (avg Mg).re ≤ (4 / 3 : ℝ) * μ := by
      rw [show Mg = M + (a : ℂ) • shadow (star g) from rfl, avg_add, avg_smul, Complex.add_re,
        Complex.re_ofReal_mul]
      nlinarith
    have hinv_avg : ((4 / 3 : ℝ) * μ)⁻¹ ≤ (avg Mg⁻¹).re := inv_le_re_avg_inv hMgpd havg_Mg
    have hpos : 0 < (avg Mg⁻¹).re := lt_of_lt_of_le (inv_pos.2 (by positivity)) hinv_avg
    rw [← ofReal_re_avg hMgpd.inv.isHermitian, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact (inv_le_comm₀ hpos (by positivity)).2 hinv_avg
  have hdiff_avg : ‖avg M⁻¹ - avg Mg⁻¹‖ ≤ 8 * a := by
    have hres := inv_sub_inv_perturbedMat ha0 ha hM g
    have hsub : M⁻¹ - Mg⁻¹ = (a : ℂ) • (Mg⁻¹ * shadow (star g) * M⁻¹) := by
      calc M⁻¹ - Mg⁻¹ = -(Mg⁻¹ - M⁻¹) := by abel
        _ = (a : ℂ) • (Mg⁻¹ * shadow (star g) * M⁻¹) := by rw [hres, neg_neg]
    have htr : avg (Mg⁻¹ * shadow (star g) * M⁻¹) =
        (((Fintype.card ι : ℂ) + 1) / (Fintype.card ι : ℂ)) *
          (star (star g) ⬝ᵥ ((M⁻¹ * Mg⁻¹) *ᵥ star g)) - avg (Mg⁻¹ * M⁻¹) := by
      rw [show shadow (star g) = ((Fintype.card ι : ℂ) + 1) • vecMulVec (star g) g - 1 by
        rw [shadow, star_star]]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        avg_sub, avg_smul]
      congr 1
      rw [avg, Matrix.trace_mul_cycle, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
        dotProduct_comm, star_star, mul_div_assoc', mul_div_right_comm]
    have hg_star : star (star g) ⬝ᵥ star g = 1 := by rw [star_star, dotProduct_comm]; exact hg
    have hq_le : ‖star (star g) ⬝ᵥ ((M⁻¹ * Mg⁻¹) *ᵥ star g)‖ ≤ 8 / 3 := by
      calc ‖star (star g) ⬝ᵥ ((M⁻¹ * Mg⁻¹) *ᵥ star g)‖
          ≤ ‖M⁻¹ * Mg⁻¹‖ := norm_quad_le_norm _ hg_star
        _ ≤ ‖M⁻¹‖ * ‖Mg⁻¹‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (4 / 3 : ℝ) * 2 := mul_le_mul hnorm_C hnorm_CX (norm_nonneg _) (by norm_num)
        _ = 8 / 3 := by norm_num
    have havg2_le : ‖avg (Mg⁻¹ * M⁻¹)‖ ≤ 8 / 3 := by
      calc ‖avg (Mg⁻¹ * M⁻¹)‖ ≤ ‖Mg⁻¹ * M⁻¹‖ := norm_avg_le_norm _
        _ ≤ ‖Mg⁻¹‖ * ‖M⁻¹‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 2 * (4 / 3 : ℝ) := mul_le_mul hnorm_CX hnorm_C (norm_nonneg _) (by norm_num)
        _ = 8 / 3 := by norm_num
    have hfrac : ‖((Fintype.card ι : ℂ) + 1) / (Fintype.card ι : ℂ)‖ ≤ 2 := by
      have : ((Fintype.card ι : ℂ) + 1) / (Fintype.card ι : ℂ) =
          ((((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ hn_pos]
      linarith
    rw [← avg_sub, hsub, avg_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, htr]
    calc a * ‖(((Fintype.card ι : ℂ) + 1) / (Fintype.card ι : ℂ)) *
            (star (star g) ⬝ᵥ ((M⁻¹ * Mg⁻¹) *ᵥ star g)) - avg (Mg⁻¹ * M⁻¹)‖
        ≤ a * (‖((Fintype.card ι : ℂ) + 1) / (Fintype.card ι : ℂ)‖ *
            ‖star (star g) ⬝ᵥ ((M⁻¹ * Mg⁻¹) *ᵥ star g)‖ + ‖avg (Mg⁻¹ * M⁻¹)‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_mul])) ha0
      _ ≤ a * (2 * (8 / 3) + 8 / 3) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hfrac hq_le (norm_nonneg _) (by norm_num)) havg2_le) ha0
      _ = 8 * a := by ring
  have hterm1 : ‖(a : ℂ) • (sampleNorm Mg⁻¹ * M⁻¹)‖ ≤ (32 / 9 : ℝ) * μ * a := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0]
    calc a * ‖sampleNorm Mg⁻¹ * M⁻¹‖
        ≤ a * (‖sampleNorm Mg⁻¹‖ * ‖M⁻¹‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) ha0
      _ ≤ a * ((8 / 3 : ℝ) * μ * (4 / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_RX hnorm_C (norm_nonneg _) (by positivity)) ha0
      _ = (32 / 9 : ℝ) * μ * a := by ring
  have hterm2 : ‖((avg M⁻¹ - avg Mg⁻¹) / avg Mg⁻¹) • sampleNorm M⁻¹‖ ≤ (128 / 9 : ℝ) * μ ^ 2 * a := by
    rw [norm_smul, div_eq_mul_inv, norm_mul]
    calc ‖avg M⁻¹ - avg Mg⁻¹‖ * ‖(avg Mg⁻¹)⁻¹‖ * ‖sampleNorm M⁻¹‖
        ≤ (8 * a) * ((4 / 3 : ℝ) * μ) * ((4 / 3 : ℝ) * μ) :=
          mul_le_mul (mul_le_mul hdiff_avg havg_Mg_inv_norm (norm_nonneg _) (by positivity))
            hnorm_Rstar (norm_nonneg _) (by positivity)
      _ = (128 / 9 : ℝ) * μ ^ 2 * a := by ring
  rw [sampleDeltaRem]
  calc ‖(a : ℂ) • (sampleNorm Mg⁻¹ * M⁻¹) +
          ((avg M⁻¹ - avg Mg⁻¹) / avg Mg⁻¹) • sampleNorm M⁻¹‖
      ≤ ‖(a : ℂ) • (sampleNorm Mg⁻¹ * M⁻¹)‖ +
          ‖((avg M⁻¹ - avg Mg⁻¹) / avg Mg⁻¹) • sampleNorm M⁻¹‖ := norm_add_le _ _
    _ ≤ (32 / 9 : ℝ) * μ * a + (128 / 9 : ℝ) * μ ^ 2 * a := add_le_add hterm1 hterm2
    _ ≤ 19 * μ ^ 2 * a := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 h34), sq_nonneg μ]

/-- **Operator-norm bound on `Δ = R_X - R_*`** ([H28](2)):
`‖Δ‖ ≤ 29 μ² (a n)` (`= O(1/b)` when `a n = λ/b`). -/
theorem norm_sampleDelta_le [Nonempty ι] {a μ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ)
    {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    ‖sampleNorm (perturbedMat a M g)⁻¹ - sampleNorm M⁻¹‖ ≤
      29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) := by
  have h34 : (3 / 4 : ℝ) ≤ μ := by
    have h := re_avg_mono hM
    rw [avg_smul_one, Complex.ofReal_re] at h
    linarith
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hg_star : star (star g) ⬝ᵥ star g = 1 := by rw [star_star, dotProduct_comm]; exact hg
  have hP_norm : ‖vecMulVec (star g) g‖ ≤ 1 := by
    have h1 : (vecMulVec (star g) g)ᴴ = vecMulVec (star g) g := by
      rw [Matrix.conjTranspose_vecMulVec, star_star]
    have h2 : vecMulVec (star g) g * vecMulVec (star g) g = vecMulVec (star g) g := by
      rw [Matrix.vecMulVec_mul_vecMulVec, show g ⬝ᵥ star g = 1 by rw [dotProduct_comm]; exact hg,
        one_smul]
    exact TC.norm_le_one_of_isProj h1 h2
  have hnorm_RX : ‖sampleNorm (perturbedMat a M g)⁻¹‖ ≤ (8 / 3 : ℝ) * μ :=
    norm_sampleNorm_perturbed_le ha0 ha hM havg hg
  have hnorm_C : ‖M⁻¹‖ ≤ 4 / 3 := by
    have h := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
    norm_num at h; exact h
  have hmain : ‖sampleDeltaMain a M g‖ ≤ (64 / 9 : ℝ) * μ * (a * (Fintype.card ι : ℝ)) := by
    rw [sampleDeltaMain, neg_smul, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hprod : ‖sampleNorm (perturbedMat a M g)⁻¹ * vecMulVec (star g) g * M⁻¹‖ ≤
        (8 / 3 : ℝ) * μ * 1 * (4 / 3) :=
      calc ‖sampleNorm (perturbedMat a M g)⁻¹ * vecMulVec (star g) g * M⁻¹‖
          ≤ ‖sampleNorm (perturbedMat a M g)⁻¹ * vecMulVec (star g) g‖ * ‖M⁻¹‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖sampleNorm (perturbedMat a M g)⁻¹‖ * ‖vecMulVec (star g) g‖) * ‖M⁻¹‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((8 / 3 : ℝ) * μ * 1) * (4 / 3) :=
            mul_le_mul (mul_le_mul hnorm_RX hP_norm (norm_nonneg _) (by linarith))
              hnorm_C (norm_nonneg _) (by linarith)
    calc a * ((Fintype.card ι : ℝ) + 1) *
            ‖sampleNorm (perturbedMat a M g)⁻¹ * vecMulVec (star g) g * M⁻¹‖
        ≤ a * (2 * (Fintype.card ι : ℝ)) * ((8 / 3 : ℝ) * μ * 1 * (4 / 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ha0) hprod (norm_nonneg _)
            (by positivity)
      _ = (64 / 9 : ℝ) * μ * (a * (Fintype.card ι : ℝ)) := by ring
  have hrem := norm_sampleDeltaRem_le ha0 ha hM havg hg
  rw [sampleNorm_sub_eq ha0 ha hM g]
  calc ‖sampleDeltaMain a M g + sampleDeltaRem a M g‖
      ≤ ‖sampleDeltaMain a M g‖ + ‖sampleDeltaRem a M g‖ := norm_add_le _ _
    _ ≤ (64 / 9 : ℝ) * μ * (a * (Fintype.card ι : ℝ)) + 19 * μ ^ 2 * a := add_le_add hmain hrem
    _ ≤ 29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) := by
        have hrem' : 19 * μ ^ 2 * a ≤ 19 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) := by
          have : a ≤ a * (Fintype.card ι : ℝ) := le_mul_of_one_le_right ha0 hn_ge1
          nlinarith [sq_nonneg μ]
        have hμ2 : μ ≤ (4 / 3 : ℝ) * μ ^ 2 := by nlinarith
        nlinarith [mul_nonneg ha0 (show (0 : ℝ) ≤ Fintype.card ι by positivity), hrem', hμ2]

end Perturb

/-! ### Cauchy–Schwarz for a sub-complete Kraus family -/

/-- **Cauchy–Schwarz for a sub-complete Kraus family**: if `∑_k K_kᴴ K_k ⪯ 1`, then
`‖∑_k K_kᴴ u_k‖₂² ≤ ∑_k ‖u_k‖₂²`.  Used in `LAppSampleChange` for both terms of
`eq:samplechange` ([H28](4)). -/
theorem sum_norm_sq_sum_conjTranspose_mulVec_le {κ ι' : Type*} [Fintype κ] [Fintype ι']
    [DecidableEq ι'] {K : κ → CMatrix ι'} (hK : ∑ k, (K k)ᴴ * K k ≤ 1) (u : κ → ι' → ℂ) :
    ∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u k) x‖ ^ 2 ≤ ∑ k, ∑ x, ‖u k x‖ ^ 2 := by
  set w : ι' → ℂ := ∑ k, (K k)ᴴ *ᵥ u k
  set S : ℝ := ∑ x, ‖w x‖ ^ 2
  set T : ℝ := ∑ k, ∑ x, ‖u k x‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hre_self : (star w ⬝ᵥ w).re = S := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, S]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hinner : ∀ k : κ, ‖star (K k *ᵥ w) ⬝ᵥ u k‖ ≤
      Real.sqrt (∑ x, ‖(K k *ᵥ w) x‖ ^ 2) * Real.sqrt (∑ x, ‖u k x‖ ^ 2) := fun k => by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    calc ‖star (K k *ᵥ w) ⬝ᵥ u k‖ ^ 2
        ≤ (∑ x, ‖(K k *ᵥ w) x‖ * ‖u k x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => by
              rw [norm_mul, Pi.star_apply, norm_star]))) 2
      _ ≤ (∑ x, ‖(K k *ᵥ w) x‖ ^ 2) * ∑ x, ‖u k x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsumK : ∑ k, ∑ x, ‖(K k *ᵥ w) x‖ ^ 2 ≤ S := by
    simp_rw [TC.sum_norm_sq_mulVec_eq]
    rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
    have hK' : ∑ k, (K k)ᴴ * K k ≤ ((1 : ℝ) : ℂ) • (1 : CMatrix ι') := by simpa using hK
    simpa [S] using TC.re_dotProduct_mulVec_le_of_le hK' w
  have hS_le : S ≤ Real.sqrt S * Real.sqrt T := by
    calc S = (star w ⬝ᵥ w).re := hre_self.symm
      _ = (∑ k, star (K k *ᵥ w) ⬝ᵥ u k).re := by
          congr 1
          conv_lhs => rw [show w = ∑ k, (K k)ᴴ *ᵥ u k from rfl]
          rw [dotProduct_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      _ ≤ ‖∑ k, star (K k *ᵥ w) ⬝ᵥ u k‖ := Complex.re_le_norm _
      _ ≤ ∑ k, ‖star (K k *ᵥ w) ⬝ᵥ u k‖ := norm_sum_le _ _
      _ ≤ ∑ k, Real.sqrt (∑ x, ‖(K k *ᵥ w) x‖ ^ 2) * Real.sqrt (∑ x, ‖u k x‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => hinner k
      _ ≤ Real.sqrt (∑ k, Real.sqrt (∑ x, ‖(K k *ᵥ w) x‖ ^ 2) ^ 2) *
            Real.sqrt (∑ k, Real.sqrt (∑ x, ‖u k x‖ ^ 2) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ k, ∑ x, ‖(K k *ᵥ w) x‖ ^ 2) * Real.sqrt T := by
          simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; rfl
      _ ≤ Real.sqrt S * Real.sqrt T :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsumK) (Real.sqrt_nonneg _)
  rcases hS0.lt_or_eq with hpos | hzero
  · have hsq : S ^ 2 ≤ S * T := by
      calc S ^ 2 ≤ (Real.sqrt S * Real.sqrt T) ^ 2 := pow_le_pow_left₀ hS0 hS_le 2
        _ = S * T := by rw [mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hT0]
    nlinarith
  · linarith

end

end Indefinite.LApp
