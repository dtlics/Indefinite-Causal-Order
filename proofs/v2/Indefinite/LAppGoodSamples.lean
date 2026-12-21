import Indefinite.LAppGoodSamplesA
import Indefinite.LAppFreedman
import Indefinite.LAppNet

/-!
# Good samples for Lemma 10: Freedman and `1/4`-net tail bounds (`LAppGoodSamples`, `[H9]`)

Probabilistic half of `[H9]`: conditional moments of the shadow estimates (`condMeanMat`,
`condMeanMat_posSemidef`, `condExp_maskedEst_vec`, `condExp_maskedEst_sq_le`), the directional
Freedman inequality `eq:freedman` for arbitrary predictable vector processes
(`freedman_maskedEst_vec`, `freedman_est_vec`), the `1/4`-net lower bound on centered partial sums
(`maskedSi_bad_le`), and the bad-sample tail bounds `bad_mass_le` and `bad_mass_le_exp` for the
good-sample event `Good`.  The event definition `Good`, the split `SiVPart` of the shared `v`
list, and all deterministic consequences (`on_good`, `on_good_high`, `Ci_le_four_thirds_on_good`,
`abs_ci_sub_one_le_on_good`, `one_add_Si_update_none_ge_on_good`) live in
`Indefinite.LAppGoodSamplesA`, imported and re-exported here; consumers import
`Indefinite.LAppGoodSamples` only.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:counts` ("From counts to Bell
tests", lines 99–120):
* "For a fixed unit vector `z`, the scalar `z† X_i z` (zero unless sampled) has magnitude at most
  `n`, conditional mean half the corresponding subnormalized probability in direction `z`, and
  conditional second moment `O(1)` ... Conjugate the direction for the `B` part of the common `v`
  list.  Up to constants the same bounds hold for bounded vectors chosen from the past."
* "Freedman's inequality bounds the tail of the centered partial sums at `K T₀`, `K ≥ 1`, by
  `2 exp[-c K² T₀² / (m + n K T₀)] ≤ 2 e^{-c' K b}`" (`eq:freedman`).
* "Use a `1/4`-net of size `9^{2n}` on the centered matrices, then add back the positive
  conditional means.  Take `K` a large constant.  Since `b ≥ n`, except on negligible mass every
  `S_i` and each part of the shared list are bounded below by `-K T₀ I` at every position, after
  increasing `K` by a constant factor."

**Plan.**  Tier C outline Part 5.8 (row `LAppGoodSamples`: imports `LAppCalibration`,
`LAppFreedman`, `LAppNet`, `LAppDesign`; consumer `LAppTelescoping`), X3, X5, X10;
lower-bound appendix outline claim `[H9]` (Part 1.D and Part 2.D steps (1)–(5)) and §5.4 entry
`LAppGoodSamples` (`Good`, `bad_mass_le`, `on_good`).

## Names (plan → Lean)

| plan | here / `LAppGoodSamplesA` |
|---|---|
| `Good K` | `Good des pat T₀ K` (`LAppGoodSamplesA`) |
| `on_good` | `on_good`, `on_good_high` (`LAppGoodSamplesA`) |
| `bad_mass_le` | `bad_mass_le`, `bad_mass_le_exp`, `bad_mass_le_countLE`, `bad_mass_le_exp_countLE` |
| `eq:freedman` for predictable vectors (`[H9]` (2), `[H11]` (3)) | `freedman_maskedEst_vec`, `freedman_est_vec` |
| parts of the shared `v` list (`[H14]`) | `SiVPart`, `Si_v_eq_add_SiVPart` (`LAppGoodSamplesA`) |

## Conventions

* As in `LAppFreedman`, probabilities of record events are written `law.law.toOuterMeasure S`
  (no `[MeasurableSpace]` instance needed; `PMF.toMeasure_apply_eq_toOuterMeasure` converts to
  `toMeasure` when a measurable space with measurable singletons is present).
* Because `LAppFreedman.freedman_centered` is already a *maximal* inequality over `j : Fin P.L`,
  no union bound over slot positions is needed, so `bad_mass_le` has factor `10` (five lists ×
  two sides) rather than `4 m`!  For `K ≥ 40` and `2^k ≤ b`, `bad_mass_le_exp` absorbs the
  `1/4`-net (`|𝒩| ≤ e^{5n}` from `LAppNet.card_sphereNet_le_exp`) into `10 exp(-(1/16) K b)`.
* All results hold for arbitrary isometric boxes `VA, VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ`
  and any unit input `ψ` (not restricted to `boxA2`/`boxB2`), so modified circuits in
  `LAppCoherent` (`[H15]`) can apply them directly.
* Every statement is checked at edge cases `k = 0`, `P.L = 0`, `M = 0`, `t = 0`.

## Consumers

* `LAppTelescoping` (`[H10]`): `Good`, `Ci_eq_inv_on_good`, `Ci_le_four_thirds_on_good`,
  `on_good`, `on_good_high` (from `LAppGoodSamplesA`), plus `LAppDesign.shadow_mul_self` and
  `LAppRecord.Si_succ`.
* `LAppCountsDir` (`[H11]`): `Good`, `bad_mass_le`, `bad_mass_le_exp`, `condExp_maskedEst_vec`,
  `freedman_est_vec` (applied to the predictable vector process `y_i = C_i z`, `M = 2`).
* `LAppUncorrected` (`[H14]`): `SiVPart`, `Si_v_eq_add_SiVPart`, `Good.SiVPart_ge`,
  `freedman_maskedEst_vec`.
* `LAppMarkScore` (`[H17]`): `Good`, `bad_mass_le_exp`, `on_good_high`, `abs_ci_sub_one_le_on_good`.
* `LAppDerivG` (`[H28]`–`[H29]`): `one_add_Si_update_none_ge_on_good_high`.

## Proof routes

* `condMeanMat_posSemidef`: if `mask i = false` it is `0`; otherwise `Π := envPairState …` is
  `PosSemidef` (`envPairState_posSemidef`), so `QIT.partialTraceA Π` (`QIT.partialTraceA_posSemidef`)
  and `QIT.partialTraceB Π` (same `submatrix` sum as `partialTraceA_posSemidef`) are `PosSemidef`,
  and the transpose of a `PosSemidef` matrix is `PosSemidef` (`Design.quad_star` +
  `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`).  Scale by the nonnegative scalar
  `(2 * prefixMass i r)⁻¹` (`Records.prefixMass_nonneg`).
* `condExp_maskedEst_vec`: if `mask i = false` both sides are `0`.  Otherwise, if
  `prefixMass i r = 0` both sides are `0` (`Records.condExp_of_prefixMass_eq_zero`, `inv_zero`).
  When `prefixMass i r ≠ 0`, expand `condExp` by `Records.condExp_eq_sum_update` (adaptedness from
  `hy` and `Records.dependsUpTo_apply`), pull `y (Function.update r i x) = y r` out via `hy`,
  and apply `recordLaw_mean_estU` (when `isV = false`) or `recordLaw_mean_estV` (when `isV = true`)
  paired with `star (y r) ⬝ᵥ (· *ᵥ y r)`.
* `condExp_maskedEst_sq_le`: if `mask i = false` or `prefixMass i r = 0` both sides are immediate.
  Otherwise expand by `Records.condExp_eq_sum_update`, drop `none` (`estU`/`estV` is `0`), group
  `some (ku, kv)` by `ku` (when `isV = false`, using `recordLaw_sum_u`) or `kv` (when `isV = true`,
  using `recordLaw_sum_v`), rewrite `(des.povm k₀ * ρ).trace.re` via `Design.trace_povm_mul`
  (real since `ρ.PosSemidef`), apply `Design.shadow_second` (to `y r`, or to `star (y r)` via
  `shadow_star` and `Design.quad_star` when `isV = true ∧ P.pattern i = true`), and bound
  `ρ.trace.re = Π.trace.re ≤ ∑ ω, ‖slotOp *ᵥ w‖² ≤ ∑ ω, ‖w‖² = prefixMass i r` via
  `QIT.partialTraceA_trace`/`partialTraceB_trace`, `trace_envPairState_le`,
  `norm_slotOp_mulVec_le` and `recordLaw_prefixMass`.
* `freedman_maskedEst_vec`: apply `Records.freedman_centered` (`LAppFreedman`) to
  `f i r := (star (y i r) ⬝ᵥ (maskedEst … i (r i) *ᵥ y i r)).re`, with `M_f = 2^k * M^2`
  (`abs_re_quad_maskedEst_le`, `hy_norm`) and variance proxy
  `V i r := if mask i then (3 / 2) * M ^ 4 else 0` (`condExp_maskedEst_sq_le`); the sum
  `∑ i ∈ Iic j, V i r ≤ (3 / 2) * maskCount * M ^ 4 ≤ σ2` holds unconditionally, so the variance
  constraint drops out by `MeasureTheory.measure_mono`.
* `maskedSi_bad_le`: if `¬ (-(2 * t) • 1 ≤ maskedSi … s r)` then `1 ≤ s` and `0 < P.L` (since
  `0 ≤ 2 * t` and `maskedSi … 0 r = 0`).  Put `j : Fin P.L := ⟨min s P.L - 1, _⟩`, so
  `maskedSi … s r = ∑ i ∈ Iic j, maskedEst … i (r i)`, and let `Q := ∑ i ∈ Iic j, condMeanMat … i r`
  (`Q.PosSemidef` by `Matrix.posSemidef_sum` and `condMeanMat_posSemidef`).  By contrapositive of
  `LAppNet.neg_le_of_net_sub` (converting `(-(2 * t)) • 1` via `RCLike.real_smul_eq_coe_smul`),
  some `z ∈ sphereNet (TC.Dat k)` has `t < |reQuad (maskedSi … s r - Q) z|`.  Expand `reQuad` by
  linearity and `condExp_maskedEst_vec` (with constant `y i _ := WithLp.ofLp z`, squared norm `1`
  by `norm_of_mem_sphereNet`).  Take a union bound over `z ∈ sphereNet (TC.Dat k)`
  (`MeasureTheory.measure_biUnion_finset_le`) and apply `freedman_maskedEst_vec` (`M = 1`).
* `bad_mass_le_freedman`: rewrite `(Good …)ᶜ` as the union of the five single-list bad events
  (`uA`, `uB`, `v`, `vA`, `vB`) using `Si_eq_maskedSi`, `SiVPart_eq_maskedSi` and `2 * (K T₀ / 2) = K T₀`,
  apply `MeasureTheory.measure_union_le` four times and `maskedSi_bad_le` five times (each mask has
  `card ≤ P.L`, so `(3/2) * card ≤ σ2`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppGoodSamplesAux

/-- `Re ((n : ℂ) * (w : ℂ) * q) = n * w * q.re`. -/
theorem re_nat_mul_ofReal_mul (n : ℕ) (w : ℝ) (q : ℂ) :
    ((n : ℂ) * (w : ℂ) * q).re = (n : ℝ) * w * q.re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `Re (star y ⬝ᵥ y) = ∑ a, ‖y a‖²`. -/
theorem re_star_dotProduct_self {ι : Type*} [Fintype ι] (y : ι → ℂ) :
    (star y ⬝ᵥ y).re = ∑ a, ‖y a‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Elementary exponent bound for `eq:freedman` at `t = K (b n) / 2` and `σ² = 3 b N` (`K ≥ 1`):
`-(t² / (2 (σ² + 2 n t / 3))) ≤ -(3 / 80) K b`. -/
theorem freedman_exp_good_le {k : ℕ} {b K : ℝ} (hb : 0 < b) (hK : 1 ≤ K) :
    -((K * (b * (2 : ℝ) ^ k) / 2) ^ 2) /
        (2 * (3 * (b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * (b * (2 : ℝ) ^ k) / 2) / 3)) ≤
      -(3 / 80 : ℝ) * K * b := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hD : 0 < 2 * (3 * (b * (4 : ℝ) ^ k) +
      2 * (2 : ℝ) ^ k * (K * (b * (2 : ℝ) ^ k) / 2) / 3) := by positivity
  rw [div_le_iff₀ hD, h4]
  have hsq : 0 ≤ (b * (2 : ℝ) ^ k) ^ 2 := sq_nonneg _
  have hK1 : 0 ≤ K * (K - 1) := mul_nonneg (by linarith) (by linarith)
  have hmul : 0 ≤ K * (K - 1) * (b * (2 : ℝ) ^ k) ^ 2 := mul_nonneg hK1 hsq
  have hid : (-(3 / 80 : ℝ) * K * b) *
      (2 * (3 * (b * ((2 : ℝ) ^ k) ^ 2) + 2 * (2 : ℝ) ^ k * (K * (b * (2 : ℝ) ^ k) / 2) / 3)) -
      -((K * (b * (2 : ℝ) ^ k) / 2) ^ 2) =
      (9 / 40 : ℝ) * (K * (K - 1) * (b * (2 : ℝ) ^ k) ^ 2) := by ring
  linarith

/-- Sharper exponent bound for `K ≥ 9`: `-(t² / (2 (σ² + 2 n t / 3))) ≤ -(3 / 16) K b`. -/
theorem freedman_exp_good_le_nine {k : ℕ} {b K : ℝ} (hb : 0 < b) (hK : 9 ≤ K) :
    -((K * (b * (2 : ℝ) ^ k) / 2) ^ 2) /
        (2 * (3 * (b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * (b * (2 : ℝ) ^ k) / 2) / 3)) ≤
      -(3 / 16 : ℝ) * K * b := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hD : 0 < 2 * (3 * (b * (4 : ℝ) ^ k) +
      2 * (2 : ℝ) ^ k * (K * (b * (2 : ℝ) ^ k) / 2) / 3) := by positivity
  rw [div_le_iff₀ hD, h4]
  have hsq : 0 ≤ (b * (2 : ℝ) ^ k) ^ 2 := sq_nonneg _
  have hK9 : 0 ≤ K * (K - 9) := mul_nonneg (by linarith) (by linarith)
  have hmul : 0 ≤ K * (K - 9) * (b * (2 : ℝ) ^ k) ^ 2 := mul_nonneg hK9 hsq
  have hid : (-(3 / 16 : ℝ) * K * b) *
      (2 * (3 * (b * ((2 : ℝ) ^ k) ^ 2) + 2 * (2 : ℝ) ^ k * (K * (b * (2 : ℝ) ^ k) / 2) / 3)) -
      -((K * (b * (2 : ℝ) ^ k) / 2) ^ 2) =
      (1 / 8 : ℝ) * (K * (K - 9) * (b * (2 : ℝ) ^ k) ^ 2) := by ring
  linarith

end LAppGoodSamplesAux

/-! ### Masked estimate lists (unifying `uA`, `uB`, `v`, and the `A`/`B` parts of `v`) -/

section Masked

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- The shadow estimate contributed by slot `j` to a masked `u` (`isV = false`) or `v`
(`isV = true`) list: `estU` or `estV` when `mask j = true`, and `0` otherwise. -/
def maskedEst (isV : Bool) (mask : Fin L → Bool) (j : Fin L) (x : SampleRec des) :
    CMatrix (TC.Dat k) :=
  if mask j then (if isV then estV des (pat j) x else estU des x) else 0

/-- Partial sum of a masked list strictly before time `t`. -/
def maskedSi (isV : Bool) (mask : Fin L → Bool) (t : ℕ) (r : SampleSeq L des) :
    CMatrix (TC.Dat k) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), maskedEst des pat isV mask j (r j)

@[simp] theorem maskedEst_none (isV : Bool) (mask : Fin L → Bool) (j : Fin L) :
    maskedEst des pat isV mask j none = 0 := by
  unfold maskedEst
  cases isV <;> split_ifs <;> simp [estU, estV]

theorem maskedEst_isHermitian (isV : Bool) (mask : Fin L → Bool) (j : Fin L) (x : SampleRec des) :
    (maskedEst des pat isV mask j x).IsHermitian := by
  unfold maskedEst
  split_ifs
  · exact estV_isHermitian des (pat j) x
  · exact estU_isHermitian des x
  · exact Matrix.isHermitian_zero

theorem maskedSi_zero (isV : Bool) (mask : Fin L → Bool) (r : SampleSeq L des) :
    maskedSi des pat isV mask 0 r = 0 := by
  simp [maskedSi]

theorem maskedSi_isHermitian (isV : Bool) (mask : Fin L → Bool) (t : ℕ) (r : SampleSeq L des) :
    (maskedSi des pat isV mask t r).IsHermitian := by
  show (maskedSi des pat isV mask t r)ᴴ = maskedSi des pat isV mask t r
  rw [maskedSi, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (maskedEst_isHermitian des pat isV mask j (r j)).eq

/-- Every `SampleList` estimate is a `maskedEst`. -/
theorem est_eq_maskedEst (ℓ : SampleList) (j : Fin L) (x : SampleRec des) :
    est des pat ℓ j x = maskedEst des pat (decide (ℓ = .v)) (inList pat ℓ) j x := by
  cases ℓ <;> cases h : pat j <;> simp [est, maskedEst, inList, h]

/-- Every `SampleList` partial sum is a `maskedSi`. -/
theorem Si_eq_maskedSi (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    Si des pat ℓ t r = maskedSi des pat (decide (ℓ = .v)) (inList pat ℓ) t r := by
  unfold Si maskedSi
  exact Finset.sum_congr rfl fun j _ => est_eq_maskedEst des pat ℓ j (r j)

/-- Each part of the shared `v` list is a `maskedSi`. -/
theorem SiVPart_eq_maskedSi (b : Bool) (t : ℕ) (r : SampleSeq L des) :
    SiVPart des pat b t r = maskedSi des pat true (fun j => decide (pat j = b)) t r := by
  unfold SiVPart maskedSi
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold estVPart maskedEst
  by_cases h : pat j = b
  · simp [h]
  · simp [h]

/-- **Pointwise bound** (`[H8]` (5), `[H9]` (1)): `|y† X_j y| ≤ n ‖y‖²` for every masked
shadow estimate. -/
theorem abs_re_quad_maskedEst_le (isV : Bool) (mask : Fin L → Bool) (j : Fin L)
    (x : SampleRec des) (y : TC.Dat k → ℂ) :
    |(star y ⬝ᵥ (maskedEst des pat isV mask j x *ᵥ y)).re| ≤
      (2 : ℝ) ^ k * ∑ a, ‖y a‖ ^ 2 := by
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by
    rw [LC.card_bits, Nat.cast_pow, Nat.cast_ofNat]
  unfold maskedEst
  split_ifs with hm hv
  · cases x with
    | none =>
      simp only [estV, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, abs_zero]
      positivity
    | some p =>
      cases hpat : pat j
      · simpa [estV, hpat, hcard, LAppGoodSamplesAux.re_star_dotProduct_self] using
          abs_shadow_le (des.g_unit p.2) y
      · simpa [estV, hpat, hcard, LAppGoodSamplesAux.re_star_dotProduct_self, Design.conj_g] using
          abs_shadow_le (des.conj.g_unit p.2) y
  · cases x with
    | none =>
      simp only [estU, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, abs_zero]
      positivity
    | some p =>
      simpa [estU, hcard, LAppGoodSamplesAux.re_star_dotProduct_self] using
        abs_shadow_le (des.g_unit p.1) y
  · simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, abs_zero]
    positivity

end Masked

/-! ### Conditional moments, directional Freedman (`eq:freedman`) and `bad_mass_le` (`[H9]`) -/

section Probabilistic

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
  (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)

/-- **The conditional mean matrix** of `maskedEst des P.pattern isV mask i (r i)` given the
records strictly before slot `i` (`0` when `mask i = false` or the past has probability `0`).
It is positive semidefinite (`condMeanMat_posSemidef`) and gives the conditional expectation of
`y† X_i y` for every predictable vector `y` (`condExp_maskedEst_vec`). -/
def condMeanMat (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (TC.Dat k) :=
  if mask i then
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)
    let M := if isV then
      (if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair)
    else QIT.partialTraceB pair
    (((2 * (recordLaw P des VA VB hA hB ψ hψ).prefixMass i r)⁻¹ : ℝ) : ℂ) • M
  else 0

/-- The conditional mean matrix is positive semidefinite at every slot and every record
sequence. -/
theorem condMeanMat_posSemidef (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
    (r : SampleSeq P.L des) :
    (condMeanMat P des VA VB hA hB ψ hψ isV mask i r).PosSemidef := by
  unfold condMeanMat
  split_ifs with hm hv hpat
  · have hQ : (QIT.partialTraceA (envPairState P i
        (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))).PosSemidef :=
      QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)
    have hQt : (QIT.partialTraceA (envPairState P i
        (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)))ᵀ.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ.isHermitian.transpose fun y => ?_
      rw [← Design.quad_star y (QIT.partialTraceA (envPairState P i
        (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)))]
      exact hQ.dotProduct_mulVec_nonneg (star y)
    exact hQt.smul (Complex.zero_le_real.2
      (inv_nonneg.2 (mul_nonneg (by norm_num) (Records.prefixMass_nonneg _ _ _))))
  · exact (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)).smul
      (Complex.zero_le_real.2
        (inv_nonneg.2 (mul_nonneg (by norm_num) (Records.prefixMass_nonneg _ _ _))))
  · exact (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)).smul
      (Complex.zero_le_real.2
        (inv_nonneg.2 (mul_nonneg (by norm_num) (Records.prefixMass_nonneg _ _ _))))
  · exact Matrix.PosSemidef.zero

/-- **Conditional mean of `y† X_i y`** (`[H9]` (1), `[H11]` (2)): for any predictable vector `y`
(depending only on the records strictly before slot `i`),
`E[y† X_i y | before i] = y† (condMeanMat i r) y`. -/
theorem condExp_maskedEst_vec (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
    (y : SampleSeq P.L des → TC.Dat k → ℂ)
    (hy : Records.DependsBefore (Rec := fun _ : Fin P.L => SampleRec des) i y)
    (r : SampleSeq P.L des) :
    (recordLaw P des VA VB hA hB ψ hψ).condExp i
        (fun r' => (star (y r') ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y r')).re) r =
      (star (y r) ⬝ᵥ (condMeanMat P des VA VB hA hB ψ hψ isV mask i r *ᵥ y r)).re := by
  let law := recordLaw P des VA VB hA hB ψ hψ
  by_cases hm : mask i = true
  · by_cases hpm : law.prefixMass i r = 0
    · rw [law.condExp_of_prefixMass_eq_zero hpm]
      change 0 = (star (y r) ⬝ᵥ (condMeanMat P des VA VB hA hB ψ hψ isV mask i r *ᵥ y r)).re
      change (recordLaw P des VA VB hA hB ψ hψ).prefixMass i r = 0 at hpm
      simp [condMeanMat, hm, hpm]
    · have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
          (fun r' => (star (y r') ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y r')).re) :=
        fun r₁ r₂ h => by
          dsimp only
          rw [hy.dependsUpTo r₁ r₂ h, h i le_rfl]
      rw [law.condExp_eq_sum_update hf_adapt r]
      have hy_upd : ∀ x : SampleRec des, y (Function.update r i x) = y r :=
        fun x => hy _ r fun j hj => Function.update_of_ne (ne_of_lt hj) x r
      have hsum_eq :
          ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
            (star (y (Function.update r i x)) ⬝ᵥ
              (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ
                y (Function.update r i x))).re =
          (star (y r) ⬝ᵥ ((∑ x : SampleRec des,
            (law.prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) •
              maskedEst des P.pattern isV mask i x) *ᵥ y r)).re := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hy_upd x, Function.update_self, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
      rw [hsum_eq]
      cases isV
      · have hmean := recordLaw_mean_estU P des VA VB hA hB ψ hψ i r
        have hmasked : ∀ x, maskedEst des P.pattern false mask i x = estU des x := by
          intro x; simp [maskedEst, hm]
        simp_rw [hmasked]
        rw [hmean]
        simp only [condMeanMat, hm, if_true, Bool.false_eq_true, if_false,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have h2i : ((2⁻¹ : ℂ) * (star (y r) ⬝ᵥ
            (QIT.partialTraceB (envPairState P i
              (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)) *ᵥ y r))).re =
            (2 : ℝ)⁻¹ * (star (y r) ⬝ᵥ
              (QIT.partialTraceB (envPairState P i
                (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)) *ᵥ y r)).re := by
          rw [show (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        rw [h2i, Complex.re_ofReal_mul, mul_inv]
        ring
      · have hmean := recordLaw_mean_estV P des VA VB hA hB ψ hψ i r
        have hmasked : ∀ x, maskedEst des P.pattern true mask i x = estV des (P.pattern i) x := by
          intro x; simp [maskedEst, hm]
        simp_rw [hmasked]
        rw [hmean]
        simp only [condMeanMat, hm, if_true, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have h2i : ∀ M : CMatrix (TC.Dat k),
            ((2⁻¹ : ℂ) * (star (y r) ⬝ᵥ (M *ᵥ y r))).re =
              (2 : ℝ)⁻¹ * (star (y r) ⬝ᵥ (M *ᵥ y r)).re := fun M => by
          rw [show (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        rw [h2i, Complex.re_ofReal_mul, mul_inv]
        ring
  · have hzero : ∀ r' : SampleSeq P.L des,
        (star (y r') ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y r')).re = 0 := by
      intro r'; simp [maskedEst, hm]
    simp only [hzero, condMeanMat, hm]
    rw [law.condExp_eq_sum_update (Records.dependsUpTo_const i 0) r]
    simp

/-- **Conditional second moment of `y† X_i y`** (`[H8]` (4), `[H9]` (1), `[H11]` (3)): for any
predictable vector `y` with squared Euclidean norm `≤ M²`,
`E[(y† X_i y)² | before i] ≤ 3 M⁴ / 2` on masked slots and `0` off them. -/
theorem condExp_maskedEst_sq_le (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
    (y : SampleSeq P.L des → TC.Dat k → ℂ)
    (hy : Records.DependsBefore (Rec := fun _ : Fin P.L => SampleRec des) i y)
    {M : ℝ} (hy_norm : ∀ r', ∑ a, ‖y r' a‖ ^ 2 ≤ M ^ 2) (r : SampleSeq P.L des) :
    (recordLaw P des VA VB hA hB ψ hψ).condExp i
        (fun r' => (star (y r') ⬝ᵥ
          (maskedEst des P.pattern isV mask i (r' i) *ᵥ y r')).re ^ 2) r ≤
      if mask i then (3 / 2 : ℝ) * M ^ 4 else 0 := by
  let law := recordLaw P des VA VB hA hB ψ hψ
  by_cases hm : mask i = true
  · rw [if_pos hm]
    by_cases hpm : law.prefixMass i r = 0
    · rw [law.condExp_of_prefixMass_eq_zero hpm]
      positivity
    · have hpm_pos : 0 < law.prefixMass i r :=
        lt_of_le_of_ne (law.prefixMass_nonneg i r) (Ne.symm hpm)
      have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
          (fun r' => (star (y r') ⬝ᵥ
            (maskedEst des P.pattern isV mask i (r' i) *ᵥ y r')).re ^ 2) :=
        fun r₁ r₂ h => by
          dsimp only
          rw [hy.dependsUpTo r₁ r₂ h, h i le_rfl]
      rw [law.condExp_eq_sum_update hf_adapt r]
      have hy_upd : ∀ x : SampleRec des, y (Function.update r i x) = y r :=
        fun x => hy _ r fun j hj => Function.update_of_ne (ne_of_lt hj) x r
      let w : TC.Dat k → ℂ := y r
      let pair : CMatrix (TC.Dat k × TC.Dat k) :=
        envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)
      have hpair_psd : pair.PosSemidef := envPairState_posSemidef P i _
      have hw_norm_sq : (star w ⬝ᵥ w).re ≤ M ^ 2 := by
        rw [LAppGoodSamplesAux.re_star_dotProduct_self]
        exact hy_norm r
      have hw_nn : 0 ≤ (star w ⬝ᵥ w).re := by
        rw [LAppGoodSamplesAux.re_star_dotProduct_self]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpair_tr : pair.trace.re ≤ law.prefixMass i r := by
        calc pair.trace.re
            ≤ ∑ ω, ‖(LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i) ω‖ ^ 2 :=
              trace_envPairState_le P i _
          _ ≤ ∑ ω, ‖recHistory P des VA VB ψ r i ω‖ ^ 2 :=
              norm_slotOp_mulVec_le P VA VB hA hB i _
          _ = law.prefixMass i r := (recordLaw_prefixMass P des VA VB hA hB ψ hψ i r).symm
      have hpair_tr_nn : 0 ≤ pair.trace.re :=
        (Complex.nonneg_iff.1 hpair_psd.trace_nonneg).1
      have hsum_le :
          ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
            (star (y (Function.update r i x)) ⬝ᵥ
              (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ
                y (Function.update r i x))).re ^ 2 ≤
          2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * pair.trace.re) := by
        have hstep1 :
            ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              (star (y (Function.update r i x)) ⬝ᵥ
                (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ
                  y (Function.update r i x))).re ^ 2 =
            ∑ ku : Fin des.K, ∑ kv : Fin des.K,
              law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                (star w ⬝ᵥ (maskedEst des P.pattern isV mask i (some (ku, kv)) *ᵥ w)).re ^ 2 := by
          have hrw : ∀ x : SampleRec des,
              law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
                (star (y (Function.update r i x)) ⬝ᵥ
                  (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ
                    y (Function.update r i x))).re ^ 2 =
              law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
                (star w ⬝ᵥ (maskedEst des P.pattern isV mask i x *ᵥ w)).re ^ 2 := fun x => by
            rw [hy_upd x, Function.update_self]
          simp_rw [hrw]
          rw [Fintype.sum_option, maskedEst_none, Matrix.zero_mulVec, dotProduct_zero,
            Complex.zero_re, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
            Fintype.sum_prod_type]
        rw [hstep1]
        cases isV
        · let ρ : CMatrix (TC.Dat k) := QIT.partialTraceB pair
          have hρ : ρ.PosSemidef := QIT.partialTraceB_posSemidef hpair_psd
          have htr_eq : ρ.trace.re = pair.trace.re := by rw [QIT.partialTraceB_trace]
          calc ∑ ku : Fin des.K, ∑ kv : Fin des.K,
                law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                  (star w ⬝ᵥ (maskedEst des P.pattern false mask i (some (ku, kv)) *ᵥ w)).re ^ 2
              = ∑ ku : Fin des.K,
                  (∑ kv : Fin des.K,
                    law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv)))) *
                  (star w ⬝ᵥ (shadow (des.g ku) *ᵥ w)).re ^ 2 := by
                refine Finset.sum_congr rfl fun ku _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun kv _ => ?_
                simp [maskedEst, hm, estU]
            _ = 2⁻¹ * ∑ ku : Fin des.K,
                  ((Fintype.card (TC.Dat k) : ℝ) * des.w ku *
                    (star (des.g ku) ⬝ᵥ (ρ *ᵥ des.g ku)).re) *
                  (star w ⬝ᵥ (shadow (des.g ku) *ᵥ w)).re ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ku _ => ?_
                rw [recordLaw_sum_u P des VA VB hA hB ψ hψ i r ku, des.trace_povm_mul,
                  LAppGoodSamplesAux.re_nat_mul_ofReal_mul]
                ring
            _ ≤ 2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * ρ.trace.re) :=
                mul_le_mul_of_nonneg_left (des.shadow_second hρ w) (by norm_num)
            _ = 2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * pair.trace.re) := by rw [htr_eq]
        · let ρ : CMatrix (TC.Dat k) := QIT.partialTraceA pair
          have hρ : ρ.PosSemidef := QIT.partialTraceA_posSemidef hpair_psd
          have htr_eq : ρ.trace.re = pair.trace.re := by rw [QIT.partialTraceA_trace]
          rw [Finset.sum_comm]
          cases hpat : P.pattern i
          · calc ∑ kv : Fin des.K, ∑ ku : Fin des.K,
                  law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                    (star w ⬝ᵥ (maskedEst des P.pattern true mask i (some (ku, kv)) *ᵥ w)).re ^ 2
                = ∑ kv : Fin des.K,
                    (∑ ku : Fin des.K,
                      law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv)))) *
                    (star w ⬝ᵥ (shadow (des.g kv) *ᵥ w)).re ^ 2 := by
                  refine Finset.sum_congr rfl fun kv _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ku _ => ?_
                  simp [maskedEst, hm, estV, hpat]
              _ = 2⁻¹ * ∑ kv : Fin des.K,
                    ((Fintype.card (TC.Dat k) : ℝ) * des.w kv *
                      (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re) *
                    (star w ⬝ᵥ (shadow (des.g kv) *ᵥ w)).re ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun kv _ => ?_
                  rw [recordLaw_sum_v P des VA VB hA hB ψ hψ i r kv, des.trace_povm_mul,
                    LAppGoodSamplesAux.re_nat_mul_ofReal_mul]
                  ring
              _ ≤ 2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * ρ.trace.re) :=
                  mul_le_mul_of_nonneg_left (des.shadow_second hρ w) (by norm_num)
              _ = 2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * pair.trace.re) := by rw [htr_eq]
          · have hstar_eq : (star (star w) ⬝ᵥ star w).re = (star w ⬝ᵥ w).re := by
              rw [star_star, dotProduct_comm]
            calc ∑ kv : Fin des.K, ∑ ku : Fin des.K,
                  law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                    (star w ⬝ᵥ (maskedEst des P.pattern true mask i (some (ku, kv)) *ᵥ w)).re ^ 2
                = ∑ kv : Fin des.K,
                    (∑ ku : Fin des.K,
                      law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv)))) *
                    (star (star w) ⬝ᵥ (shadow (des.g kv) *ᵥ star w)).re ^ 2 := by
                  refine Finset.sum_congr rfl fun kv _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ku _ => ?_
                  simp only [maskedEst, hm, if_true, estV, hpat, shadow_star]
                  rw [Design.quad_star w (shadow (des.g kv))]
              _ = 2⁻¹ * ∑ kv : Fin des.K,
                    ((Fintype.card (TC.Dat k) : ℝ) * des.w kv *
                      (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re) *
                    (star (star w) ⬝ᵥ (shadow (des.g kv) *ᵥ star w)).re ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun kv _ => ?_
                  rw [recordLaw_sum_v P des VA VB hA hB ψ hψ i r kv, des.trace_povm_mul,
                    LAppGoodSamplesAux.re_nat_mul_ofReal_mul]
                  ring
              _ ≤ 2⁻¹ * (3 * (star (star w) ⬝ᵥ star w).re ^ 2 * ρ.trace.re) :=
                  mul_le_mul_of_nonneg_left (des.shadow_second hρ (star w)) (by norm_num)
              _ = 2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * pair.trace.re) := by rw [hstar_eq, htr_eq]
      calc (∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              (star (y (Function.update r i x)) ⬝ᵥ
                (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ
                  y (Function.update r i x))).re ^ 2) / law.prefixMass i r
          ≤ (2⁻¹ * (3 * (star w ⬝ᵥ w).re ^ 2 * pair.trace.re)) / law.prefixMass i r :=
            div_le_div_of_nonneg_right hsum_le hpm_pos.le
        _ ≤ (2⁻¹ * (3 * (M ^ 2) ^ 2 * law.prefixMass i r)) / law.prefixMass i r := by
            refine div_le_div_of_nonneg_right ?_ hpm_pos.le
            have hsq : (star w ⬝ᵥ w).re ^ 2 ≤ (M ^ 2) ^ 2 :=
              pow_le_pow_left₀ hw_nn hw_norm_sq 2
            have hm1 : 3 * (star w ⬝ᵥ w).re ^ 2 * pair.trace.re ≤
                3 * (M ^ 2) ^ 2 * law.prefixMass i r :=
              mul_le_mul (by linarith) hpair_tr hpair_tr_nn (by positivity)
            linarith
        _ = (3 / 2 : ℝ) * M ^ 4 := by
            field_simp [hpm_pos.ne']
  · rw [if_neg hm]
    have hzero : ∀ r' : SampleSeq P.L des,
        (star (y r') ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y r')).re ^ 2 = 0 := by
      intro r'; simp [maskedEst, hm]
    simp only [hzero]
    rw [law.condExp_eq_sum_update (Records.dependsUpTo_const i 0) r]
    simp

/-- **Directional Freedman inequality `eq:freedman` for predictable vectors** (`[H9]` (2),
`[H11]` (3)): for any predictable vector process `y i` with squared norm `≤ M²`, `t ≥ 0`, and
`(3/2) · #{i | mask i} · M⁴ ≤ σ²`, the maximal centered partial sum exceeds `t` with probability
at most `2 exp(-t² / (2 (σ² + 2 n M² t / 3)))`. -/
theorem freedman_maskedEst_vec (isV : Bool) (mask : Fin P.L → Bool)
    (y : Fin P.L → SampleSeq P.L des → TC.Dat k → ℂ)
    (hy_pred : ∀ i, Records.DependsBefore (Rec := fun _ : Fin P.L => SampleRec des) i (y i))
    {M t σ2 : ℝ} (hy_norm : ∀ i r, ∑ a, ‖y i r a‖ ^ 2 ≤ M ^ 2) (ht : 0 ≤ t)
    (hσ : (3 / 2 : ℝ) * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) *
        M ^ 4 ≤ σ2) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure
        {r | ∃ j : Fin P.L,
          t ≤ |∑ i ∈ Finset.Iic j,
            ((star (y i r) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ y i r)).re -
              (recordLaw P des VA VB hA hB ψ hψ).condExp i
                (fun r' => (star (y i r') ⬝ᵥ
                  (maskedEst des P.pattern isV mask i (r' i) *ᵥ y i r')).re) r)|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(t ^ 2) / (2 * (σ2 + 2 * ((2 : ℝ) ^ k * M ^ 2) * t / 3)))) := by
  let law := recordLaw P des VA VB hA hB ψ hψ
  let f : Fin P.L → SampleSeq P.L des → ℝ :=
    fun i r => (star (y i r) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ y i r)).re
  let V : Fin P.L → SampleSeq P.L des → ℝ :=
    fun i _ => if mask i then (3 / 2 : ℝ) * M ^ 4 else 0
  have hadapt : ∀ i, Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i (f i) :=
    fun i r₁ r₂ h => by
      dsimp only [f]
      rw [(hy_pred i).dependsUpTo r₁ r₂ h, h i le_rfl]
  have hbd : ∀ i r, |f i r| ≤ (2 : ℝ) ^ k * M ^ 2 := fun i r =>
    (abs_re_quad_maskedEst_le des P.pattern isV mask i (r i) (y i r)).trans
      (mul_le_mul_of_nonneg_left (hy_norm i r) (by positivity))
  have hV : ∀ i r, law.condExp i (fun r' => f i r' ^ 2) r ≤ V i r := fun i r =>
    condExp_maskedEst_sq_le P des VA VB hA hB ψ hψ isV mask i (y i) (hy_pred i) (hy_norm i) r
  have hsum_V : ∀ (j : Fin P.L) (r : SampleSeq P.L des), ∑ i ∈ Finset.Iic j, V i r ≤ σ2 := by
    intro j r
    calc ∑ i ∈ Finset.Iic j, V i r
        ≤ ∑ i : Fin P.L, V i r :=
          Finset.sum_le_univ_sum_of_nonneg fun i => by dsimp only [V]; split_ifs <;> positivity
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true), (3 / 2 : ℝ) * M ^ 4 := by
          simp only [V, Finset.sum_filter]
      _ = (3 / 2 : ℝ) * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) *
            M ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ σ2 := hσ
  have hsub : {r | ∃ j : Fin P.L,
        t ≤ |∑ i ∈ Finset.Iic j, (f i r - law.condExp i (f i) r)|} ⊆
      {r | ∃ j : Fin P.L,
        (t ≤ |∑ i ∈ Finset.Iic j, (f i r - law.condExp i (f i) r)|) ∧
        (∑ i ∈ Finset.Iic j, V i r) ≤ σ2} :=
    fun r ⟨j, hj⟩ => ⟨j, hj, hsum_V j r⟩
  exact (MeasureTheory.measure_mono hsub).trans
    (law.freedman_centered (f := f) (V := V) (M := (2 : ℝ) ^ k * M ^ 2) t σ2 hadapt hbd hV ht)

/-- `freedman_maskedEst_vec` specialized to a `SampleList` (`uA`, `uB`, `v`), for `LAppCountsDir`
(`[H11]` (3): apply with `y i r = Ci … i r *ᵥ z` and `M = 2`). -/
theorem freedman_est_vec (ℓ : SampleList)
    (y : Fin P.L → SampleSeq P.L des → TC.Dat k → ℂ)
    (hy_pred : ∀ i, Records.DependsBefore (Rec := fun _ : Fin P.L => SampleRec des) i (y i))
    {M t σ2 : ℝ} (hy_norm : ∀ i r, ∑ a, ‖y i r a‖ ^ 2 ≤ M ^ 2) (ht : 0 ≤ t)
    (hσ : (3 / 2 : ℝ) * ((Finset.univ.filter fun i : Fin P.L =>
        inList P.pattern ℓ i = true).card : ℝ) * M ^ 4 ≤ σ2) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure
        {r | ∃ j : Fin P.L,
          t ≤ |∑ i ∈ Finset.Iic j,
            ((star (y i r) ⬝ᵥ (est des P.pattern ℓ i (r i) *ᵥ y i r)).re -
              (recordLaw P des VA VB hA hB ψ hψ).condExp i
                (fun r' => (star (y i r') ⬝ᵥ
                  (est des P.pattern ℓ i (r' i) *ᵥ y i r')).re) r)|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(t ^ 2) / (2 * (σ2 + 2 * ((2 : ℝ) ^ k * M ^ 2) * t / 3)))) := by
  have heq : ∀ i x, est des P.pattern ℓ i x =
      maskedEst des P.pattern (decide (ℓ = .v)) (inList P.pattern ℓ) i x :=
    fun i x => est_eq_maskedEst des P.pattern ℓ i x
  simp_rw [heq]
  exact freedman_maskedEst_vec P des VA VB hA hB ψ hψ (decide (ℓ = .v)) (inList P.pattern ℓ)
    y hy_pred hy_norm ht hσ

/-- **Single-list `1/4`-net + Freedman bound (`[H9]` (3))**: the probability that `maskedSi`
violates `-(2 t) • 1 ≤ maskedSi … s r` at some time `s : ℕ` is at most
`2 |𝒩| exp(-t² / (2 (σ² + 2 n t / 3)))`. -/
theorem maskedSi_bad_le (isV : Bool) (mask : Fin P.L → Bool) {t σ2 : ℝ} (ht : 0 ≤ t)
    (hσ : (3 / 2 : ℝ) * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) ≤ σ2) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure
        {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
          maskedSi des P.pattern isV mask s r)} ≤
      ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
        Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
  let law := recordLaw P des VA VB hA hB ψ hψ
  let ev : EuclideanSpace ℂ (TC.Dat k) → Set (SampleSeq P.L des) := fun z =>
    {r | ∃ j : Fin P.L,
      t ≤ |∑ i ∈ Finset.Iic j,
        ((star (WithLp.ofLp z) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ WithLp.ofLp z)).re -
          law.condExp i
            (fun r' => (star (WithLp.ofLp z) ⬝ᵥ
              (maskedEst des P.pattern isV mask i (r' i) *ᵥ WithLp.ofLp z)).re) r)|}
  have hsub : {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
        maskedSi des P.pattern isV mask s r)} ⊆ ⋃ z ∈ sphereNet (TC.Dat k), ev z := by
    rintro r ⟨s, hs⟩
    have hneg_le_zero : ((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, ← neg_smul, ← Complex.ofReal_neg, neg_neg]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
    have hs_pos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · exact absurd (by rwa [maskedSi_zero]) hs
      · exact h
    have hL_pos : 0 < P.L := by
      rcases Nat.eq_zero_or_pos P.L with hL | h
      · exfalso
        have hzero : maskedSi des P.pattern isV mask s r = 0 := by
          unfold maskedSi
          exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
        exact hs (hzero ▸ hneg_le_zero)
      · exact h
    let j : Fin P.L := ⟨min s P.L - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < s) = Finset.Iic j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
        Fin.le_iff_val_le_val, j]
      have := i.isLt
      omega
    have hSi_eq : maskedSi des P.pattern isV mask s r =
        ∑ i ∈ Finset.Iic j, maskedEst des P.pattern isV mask i (r i) := by
      rw [maskedSi, hfilt]
    let Q : CMatrix (TC.Dat k) :=
      ∑ i ∈ Finset.Iic j, condMeanMat P des VA VB hA hB ψ hψ isV mask i r
    have hQ_psd : Q.PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => condMeanMat_posSemidef P des VA VB hA hB ψ hψ isV mask i r
    have hnet : ∃ z ∈ sphereNet (TC.Dat k),
        t < |reQuad (maskedSi des P.pattern isV mask s r - Q) z| := by
      by_contra hcon
      push Not at hcon
      have hlo := neg_le_of_net_sub (maskedSi_isHermitian des P.pattern isV mask s r) hQ_psd ht hcon
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hlo
      exact hs hlo
    obtain ⟨z, hz, hlt⟩ := hnet
    refine Set.mem_iUnion₂.2 ⟨z, hz, j, hlt.le.trans_eq ?_⟩
    congr 1
    rw [reQuad_sub, hSi_eq]
    have hre_sum : ∀ (f : Fin P.L → CMatrix (TC.Dat k)),
        reQuad (∑ i ∈ Finset.Iic j, f i) z =
          ∑ i ∈ Finset.Iic j, (star (WithLp.ofLp z) ⬝ᵥ (f i *ᵥ WithLp.ofLp z)).re := fun f => by
      simp only [reQuad_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [hre_sum, hre_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact (condExp_maskedEst_vec P des VA VB hA hB ψ hψ isV mask i
      (fun _ => WithLp.ofLp z) (Records.dependsBefore_const i _) r).symm
  have hterm : ∀ z ∈ sphereNet (TC.Dat k),
      law.law.toOuterMeasure (ev z) ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
    intro z hz
    have hnorm_z : ∀ (_ : Fin P.L) (_ : SampleSeq P.L des),
        ∑ a, ‖WithLp.ofLp z a‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro _ _
      rw [← LAppGoodSamplesAux.re_star_dotProduct_self,
        show (star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z).re = reQuad (1 : CMatrix (TC.Dat k)) z by
          rw [reQuad_def, Matrix.one_mulVec],
        reQuad_one, norm_of_mem_sphereNet hz]
    have hf := freedman_maskedEst_vec P des VA VB hA hB ψ hψ isV mask
      (fun _ _ => WithLp.ofLp z) (fun i => Records.dependsBefore_const i _)
      (M := 1) hnorm_z ht (by simpa using hσ)
    simpa [ev] using hf
  calc law.law.toOuterMeasure
        {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
          maskedSi des P.pattern isV mask s r)}
      ≤ law.law.toOuterMeasure (⋃ z ∈ sphereNet (TC.Dat k), ev z) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ z ∈ sphereNet (TC.Dat k), law.law.toOuterMeasure (ev z) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ sphereNet (TC.Dat k),
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) :=
        Finset.sum_le_sum hterm
    _ = ((sphereNet (TC.Dat k)).card : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
          Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring

/-- **Union bound for `(Good des P.pattern T₀ K)ᶜ`**, raw Freedman form: union of
`maskedSi_bad_le` over the five lists (`uA`, `uB`, `v`, `vA`, `vB`) at `t = K T₀ / 2`. -/
theorem bad_mass_le_freedman {T₀ K σ2 : ℝ} (hT₀ : 0 ≤ T₀) (hK : 0 ≤ K)
    (hσ : (3 / 2 : ℝ) * (P.L : ℝ) ≤ σ2) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure (Good des P.pattern T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * ((sphereNet (TC.Dat k)).card : ℝ) *
        Real.exp (-((K * T₀ / 2) ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * (K * T₀ / 2) / 3)))) := by
  let law := recordLaw P des VA VB hA hB ψ hψ
  let t : ℝ := K * T₀ / 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have h2t : 2 * t = K * T₀ := by dsimp only [t]; ring
  let B : Bool → (Fin P.L → Bool) → Set (SampleSeq P.L des) := fun isV mask =>
    {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      maskedSi des P.pattern isV mask s r)}
  have hB_le : ∀ (isV : Bool) (mask : Fin P.L → Bool),
      law.law.toOuterMeasure (B isV mask) ≤
        ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
          Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
    intro isV mask
    have hcard : ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) ≤ (P.L : ℝ) := by
      have h := (Finset.card_filter_le (Finset.univ : Finset (Fin P.L))
        (fun i => mask i = true)).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      exact_mod_cast h
    exact maskedSi_bad_le P des VA VB hA hB ψ hψ isV mask ht (by linarith)
  have hsub : (Good des P.pattern T₀ K)ᶜ ⊆
      B false (inList P.pattern .uA) ∪ B false (inList P.pattern .uB) ∪
        B true (inList P.pattern .v) ∪
        B true (fun j => decide (P.pattern j = false)) ∪
        B true (fun j => decide (P.pattern j = true)) := by
    intro r hr
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    apply hr
    refine ⟨fun ℓ s => ?_, fun b s => ?_⟩
    · rw [Si_eq_maskedSi, ← h2t]
      cases ℓ
      · exact not_not.1 fun h => h1 ⟨s, h⟩
      · exact not_not.1 fun h => h2 ⟨s, h⟩
      · exact not_not.1 fun h => h3 ⟨s, h⟩
    · rw [SiVPart_eq_maskedSi, ← h2t]
      cases b
      · exact not_not.1 fun h => h4 ⟨s, h⟩
      · exact not_not.1 fun h => h5 ⟨s, h⟩
  let q : ℝ := 2 * ((sphereNet (TC.Dat k)).card : ℝ) *
    Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  calc law.law.toOuterMeasure (Good des P.pattern T₀ K)ᶜ
      ≤ law.law.toOuterMeasure (B false (inList P.pattern .uA) ∪ B false (inList P.pattern .uB) ∪
          B true (inList P.pattern .v) ∪
          B true (fun j => decide (P.pattern j = false)) ∪
          B true (fun j => decide (P.pattern j = true))) := MeasureTheory.measure_mono hsub
    _ ≤ law.law.toOuterMeasure (B false (inList P.pattern .uA) ∪
          B false (inList P.pattern .uB) ∪ B true (inList P.pattern .v) ∪
          B true (fun j => decide (P.pattern j = false))) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = true))) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ (law.law.toOuterMeasure (B false (inList P.pattern .uA) ∪
          B false (inList P.pattern .uB) ∪ B true (inList P.pattern .v)) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = false)))) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = true))) :=
        add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ ((law.law.toOuterMeasure (B false (inList P.pattern .uA) ∪
          B false (inList P.pattern .uB)) +
          law.law.toOuterMeasure (B true (inList P.pattern .v))) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = false)))) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = true))) :=
        add_le_add (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl
    _ ≤ (((law.law.toOuterMeasure (B false (inList P.pattern .uA)) +
          law.law.toOuterMeasure (B false (inList P.pattern .uB))) +
          law.law.toOuterMeasure (B true (inList P.pattern .v))) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = false)))) +
          law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = true))) :=
        add_le_add (add_le_add (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl)
          le_rfl
    _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q +
          ENNReal.ofReal q + ENNReal.ofReal q :=
        add_le_add (add_le_add (add_le_add (add_le_add (hB_le _ _) (hB_le _ _)) (hB_le _ _))
          (hB_le _ _)) (hB_le _ _)
    _ = ENNReal.ofReal (10 * ((sphereNet (TC.Dat k)).card : ℝ) *
          Real.exp (-((K * T₀ / 2) ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * (K * T₀ / 2) / 3)))) := by
        rw [← ENNReal.ofReal_add hq0 hq0, ← ENNReal.ofReal_add (by linarith) hq0,
          ← ENNReal.ofReal_add (by linarith) hq0, ← ENNReal.ofReal_add (by linarith) hq0]
        congr 1
        dsimp only [q, t]
        ring

/-- **`bad_mass_le`** (plan §5.4, `[H9]`): for `HP : TC.HighParams cs k`, `P.L ≤ 2 m`, and
`K ≥ 1`, the complement of `Good des P.pattern HP.T₀ K` has probability at most
`10 · 9^{2 n} exp(-(3 / 80) K b)`. -/
theorem bad_mass_le {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : P.L ≤ 2 * HP.m)
    {K : ℝ} (hK : 1 ≤ K) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * (9 : ℝ) ^ (2 * 2 ^ k) *
        Real.exp (-(3 / 80 : ℝ) * K * HP.b)) := by
  have hσ : (3 / 2 : ℝ) * (P.L : ℝ) ≤ 3 * (HP.b * (4 : ℝ) ^ k) := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    rw [HP.hm] at hL'
    linarith
  refine (bad_mass_le_freedman P des VA VB hA hB ψ hψ HP.T₀_pos.le (by linarith) hσ).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((sphereNet (TC.Dat k)).card : ℝ) ≤ (9 : ℝ) ^ (2 * 2 ^ k) := by
    have h := card_sphereNet_le (TC.Dat k)
    rw [LC.card_bits] at h
    exact_mod_cast h
  have hexp : Real.exp (-((K * HP.T₀ / 2) ^ 2) /
      (2 * (3 * (HP.b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3))) ≤
      Real.exp (-(3 / 80 : ℝ) * K * HP.b) :=
    Real.exp_le_exp.2 (LAppGoodSamplesAux.freedman_exp_good_le HP.b_pos hK)
  have hmul : ((sphereNet (TC.Dat k)).card : ℝ) *
      Real.exp (-((K * HP.T₀ / 2) ^ 2) /
        (2 * (3 * (HP.b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3))) ≤
      (9 : ℝ) ^ (2 * 2 ^ k) * Real.exp (-(3 / 80 : ℝ) * K * HP.b) :=
    mul_le_mul hcard hexp (Real.exp_pos _).le (by positivity)
  linarith

/-- **`bad_mass_le` with the `1/4`-net absorbed** (`[H9]`, using `2^k ≤ b` from `HP.n_le_b` and
`|𝒩| ≤ exp(5 n)` from `LAppNet.card_sphereNet_le_exp`): for `K ≥ 40`,
`P((Good K)ᶜ) ≤ 10 exp(-(1 / 16) K b)`. -/
theorem bad_mass_le_exp {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : P.L ≤ 2 * HP.m)
    {K : ℝ} (hK : 40 ≤ K) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) := by
  have hσ : (3 / 2 : ℝ) * (P.L : ℝ) ≤ 3 * (HP.b * (4 : ℝ) ^ k) := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    rw [HP.hm] at hL'
    linarith
  refine (bad_mass_le_freedman P des VA VB hA hB ψ hψ HP.T₀_pos.le (by linarith) hσ).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * (2 : ℝ) ^ k) := by
    simpa [LC.card_bits] using card_sphereNet_le_exp (TC.Dat k)
  have hexp : Real.exp (-((K * HP.T₀ / 2) ^ 2) /
      (2 * (3 * (HP.b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3))) ≤
      Real.exp (-(3 / 16 : ℝ) * K * HP.b) :=
    Real.exp_le_exp.2 (LAppGoodSamplesAux.freedman_exp_good_le_nine HP.b_pos (by linarith))
  have hcomb : ((sphereNet (TC.Dat k)).card : ℝ) *
      Real.exp (-((K * HP.T₀ / 2) ^ 2) /
        (2 * (3 * (HP.b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3))) ≤
      Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
    calc ((sphereNet (TC.Dat k)).card : ℝ) *
          Real.exp (-((K * HP.T₀ / 2) ^ 2) /
            (2 * (3 * (HP.b * (4 : ℝ) ^ k) + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3)))
        ≤ Real.exp (5 * (2 : ℝ) ^ k) * Real.exp (-(3 / 16 : ℝ) * K * HP.b) :=
          mul_le_mul hcard hexp (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (5 * (2 : ℝ) ^ k + -(3 / 16 : ℝ) * K * HP.b) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
          refine Real.exp_le_exp.2 ?_
          have hnb := HP.n_le_b
          have hb := HP.b_pos
          nlinarith
  linarith

/-- `bad_mass_le` for a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem bad_mass_le_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {K : ℝ} (hK : 1 ≤ K) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * (9 : ℝ) ^ (2 * 2 ^ k) *
        Real.exp (-(3 / 80 : ℝ) * K * HP.b)) := by
  have hL : P.L ≤ 2 * HP.m := by
    have h1 := P.countA_add_countB
    have h2 := HP.ℓ_le_m
    have h3 := hc.countA_le
    have h4 := hc.countB_le
    omega
  exact bad_mass_le P des VA VB hA hB ψ hψ HP hL hK

/-- `bad_mass_le_exp` for a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem bad_mass_le_exp_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {K : ℝ} (hK : 40 ≤ K) :
    (recordLaw P des VA VB hA hB ψ hψ).law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) := by
  have hL : P.L ≤ 2 * HP.m := by
    have h1 := P.countA_add_countB
    have h2 := HP.ℓ_le_m
    have h3 := hc.countA_le
    have h4 := hc.countB_le
    omega
  exact bad_mass_le_exp P des VA VB hA hB ψ hψ HP hL hK

end Probabilistic

end

end Indefinite.LApp
