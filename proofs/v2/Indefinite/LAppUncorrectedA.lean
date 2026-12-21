import Indefinite.LAppCounts

/-!
# Uncorrected Bell-test bound, part A: weight algebra, unweighted device, and martingale tail (`LAppUncorrectedA`, `[H14]`)

First, self-contained part of the Tier C module `LAppUncorrected` (claim `[H14]`, `eq:uncorrected`),
covering the auxiliary estimates.
`Indefinite.LAppUncorrected` imports and re-exports this file; consumers (`LAppSignedF`, and
transitively `LAppDerivG`) import only `Indefinite.LAppUncorrected`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:counts` ("From counts to Bell
tests", lines 186–196), eq. `(uncorrected)`:
* "Later `A` calls will also be tested against earlier `B` inputs before any weighting of those
  inputs.  For unsampled ordinary `B` positions before any fixed `s`,
  `∑_{t < s} E_{st} ≲ b I`."
* "In each direction the unsampled count minus the matching sampled estimate is a martingale with
  the bounds in `(freedman)`, by the fair coin.  Even for count `m` the gamma fluctuation is
  `O(T₀)` off a negligible tail.  A net shows that `Dᵀ` for this list differs by `O(T₀)` from the
  conjugated `B` contribution to `S_s^v`.  The other contribution is bounded below by `-O(T₀) I`.
  Sandwich by `R_s`, use `C_s^v S_s^v C_s^v = (C_s^v - (C_s^v)²)/a` and divide by `n`."

**Plan.**  Tier C outline Part 5.8 (row `LAppUncorrected`: imports `LAppCounts`; consumer
`LAppSignedF`); lower-bound appendix outline claim `[H14]` (Part 1.D and Part 2.D steps (1)–(5)) and
§5.4 entry `LAppUncorrected`.

## Contents

1. **Weight algebra for `[H14]` (3)–(5):**
   * `inv_one_add_mul_mul_inv_le`: for Hermitian `X`, `a > 0`, and `1 + a X ≻ 0`,
     `C := (1 + a X)⁻¹` satisfies `a C X C = C - C² ⪯ (1/4) I`, hence `C X C ⪯ (4 a)⁻¹ I`;
   * `norm_SiVPart_le`: `‖SiVPart des pat b t r‖ ≤ L · 2^k`;
   * `Rv_mul_SiVPart_mul_Rv_le_on_good`: on `Good des pat T₀ K`, combining `S_B = S_v - S_A`,
     `S_A ⪰ -K T₀ I`, `C_s^v S_s^v C_s^v ⪯ (4 a)⁻¹ I`, `av C_s^v ≥ (1 + 2λ)⁻¹`, and `‖R_s‖ ≤ 5/2`
     yields `R_s S_B R_s ⪯ (1/(2λ) + (25/4) K) T₀ I`.
2. **Unweighted ordinary-selection and directional-test devices (`[H14]` (1)–(2)):**
   * `uncorrMask pat s := fun t => decide (t < s ∧ pat t = true)`;
   * `unsampStepKraus`, `unsampKraus`, `unsampDevice`, `unsampOut` (projective split of unsampled
     masked slots into ordinary `.survive` vs non-ordinary `.discard`, with no `C_i/2` filter;
     parameterized by an arbitrary `mask : Fin L → Bool` so `LAppSignedF` can also reuse it on all
     unsampled ordinary `B` slots);
   * `unsampDirKraus`, `unsampDirDevice` (following `unsampDevice` by `dirTestStepKraus`);
   * `unsampDevice_refinesSample`, `unsampDirDevice_refinesSample`, `devFinal_unsamp_eq`,
     `devFinal_unsampDir_eq`.
3. **Directional martingale and Freedman tail (`[H14]` (2)):**
   * `uncorrDiff`: per-slot increment `1[survHit] - Re (z† X_i z)` on masked slots;
   * `abs_uncorrDiff_le` (`≤ 2^k`), `unsampDir_prob_eq`, `condExp_uncorrDiff_eq_zero`,
     `condExp_uncorrDiff_sq_le` (`≤ 25` via `LAppCountsDirA.condExp_weightedTraceEst_sq_le` at
     `a = 0`, where `Ci des pat 0 = 1`);
   * `uncorr_martingale_tail` (general `d ≥ 0`, `σ²`, arbitrary `ℓ` and `mask` inside `ℓ`) and
     `uncorr_martingale_tail_high` (at `d = u T₀`, `u ≥ 30`: tail `≤ 2 exp(-u b / 4)`).

## Conventions

* Reuses `SurvRec` and `DirTestRec` (`LAppCountsDirA`) so that `survSlots`, `survAddrs`,
  `hitCount`, `dirTestStepKraus`, and `dirTestOut` apply directly without new record types.
* All statements hold at edge cases `k = 0`, `L = 0`, `d = 0`, and for arbitrary isometric boxes
  `VA, VB` and any unit input `ψ`.
* Private helpers live in `Indefinite.LApp.LAppUncorrectedAAux`.

## Proof routes

* `inv_one_add_mul_mul_inv_le`: `hpos.isUnit` gives `C * (1 + (a : ℂ) • X) = 1`
  (`Matrix.nonsing_inv_mul`); multiplying on the right by `C` gives
  `(a : ℂ) • (C * X * C) = C - C ^ 2`.  Since `C.IsHermitian` (`hpos.inv.isHermitian`),
  `((4⁻¹ : ℝ) : ℂ) • 1 - (C - C ^ 2) = (C - ((2⁻¹ : ℝ) : ℂ) • 1)ᴴ * (C - ((2⁻¹ : ℝ) : ℂ) • 1) ≥ 0`
  (`Matrix.posSemidef_conjTranspose_mul_self`).  Scale by `a⁻¹ > 0`
  (`QIT.cMatrix_ofReal_smul_le_smul`).
* `norm_SiVPart_le`: `norm_sum_le` on `SiVPart`, then `‖estVPart des pat b j x‖ ≤ (2 : ℝ) ^ k`
  from `estVPart_isHermitian`, `exists_unit_abs_reQuad_eq_norm`, `abs_re_quad_maskedEst_le`
  (`mask = fun _ => true`, `isV = true`), and `Finset.card_filter_le`.
* `Rv_mul_SiVPart_mul_Rv_le_on_good`: `Si_v_eq_add_SiVPart` and `hr.SiVPart_ge false s` give
  `S_B ≤ S_v + ((K * T₀ : ℝ) : ℂ) • 1`.  Conjugate by the Hermitian `Rv`
  (`Matrix.PosSemidef.conjTranspose_mul_mul_same`).  On `Good`, `Ci_eq_inv_on_good` and
  `one_add_Si_ge_on_good` give `Cv = (1 + a S_v)⁻¹` with `1 + a S_v ≻ 0` (`posDef_of_scalar_le`),
  so `inv_one_add_mul_mul_inv_le` bounds `Cv * S_v * Cv ≤ ((4 * a)⁻¹ : ℂ) • 1`; scaling by
  `((avg Cv).re)⁻² ≤ (1 + 2 lam)² ≤ 25/16 ≤ 2` (`avg_Ci_ge`) gives `Rv * S_v * Rv ≤ (2 a)⁻¹ • 1 =
  (1 / (2 lam) * T₀) • 1`.  For the second term, `‖Rv‖ ≤ 2 (1 + 2 lam) ≤ 5/2` (`norm_Rv_le`) gives
  `Rv * Rv ≤ (25/4) • 1`.
* `unsampStepKraus_fiber_complete`: split on `r j = some (ku, kv)` (filter is `{.sampled ku kv}`)
  vs `r j = none` (filter is `{.discard, .survive}`; use `ordPairOp_one_isHermitian` and
  `ordPairOp_one_mul`).  `unsampKraus_complete`: `sum_survRec`, `unsampStepKraus_fiber_complete`,
  `regKraus_complete`.  `unsampDirKraus_complete`: exact mirror of `dirTestKraus_complete`.
* `abs_uncorrDiff_le`: case split on `r i` (`hitIndicator` and `est` are mutually exclusive);
  for `.sampled ku kv`, apply `est_eq_maskedEst`, `abs_re_quad_maskedEst_le`, and
  `LAppGoodSamplesAux.re_star_dotProduct_self`.
* `unsampDir_prob_eq`: mirror of `LAppCountsDir.density_prob_eq` + `dir_prob_eq` using
  `Records.condProb_next_eq`, `devLaw_prefixMass_succ`, `dirTestStepKraus_vecMulVec_hit`,
  `ordPairOp_mul_regKraus_none`, `trace_ordPairOp_mul_regState`, and the partial-trace identities.
* `condExp_uncorrDiff_eq_zero`: `Records.condExp_sub`, `hitIndicator_eq_indicator`,
  `unsampDir_prob_eq`, and `condExp_weightedTraceEst_of_refinesSample` at `a = 0` (`Ci_zero_step`,
  `weightedTraceEst_vecMulVec`).
* `condExp_uncorrDiff_sq_le`: pointwise `(uncorrDiff ... i r') ^ 2 = hitIndicator (r' i) ^ 2 +
  weightedTraceEst ... 0 ... ^ 2` (mutually exclusive), then `Q.condExp_add`, `Q.condExp_le_const`
  (`hitIndicator ^ 2 ≤ 1`), and `condExp_weightedTraceEst_sq_le` at `a = 0` (`≤ 24`, sum `≤ 25`).
* `uncorr_martingale_tail`: show `mask i = false → r i = .survHit → Q.law r = 0` (via
  `devLaw_mass`, `devFinal_eq`, `devOut` having a zero factor at `i`), deduce that on `Q.law r ≠ 0`
  the event matches `d ≤ |∑ i, uncorrDiff ... i r|`, and apply `Records.freedman_final_of_le` with
  `R = 2^k` and `V i _ = if mask i then 25 else 0`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppUncorrectedAAux

/-- At step size `a = 0`, the weight `Ci` is identically `1` (used to invoke
`LAppCountsDirA.condExp_weightedTraceEst_*` for the unweighted shadow estimate). -/
theorem Ci_zero_step {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) :
    Ci des pat 0 ℓ t r = 1 := by
  unfold Ci
  split_ifs <;> simp

/-- Elementary Freedman exponent bound for `LAppUncorrected`: at `t = u T₀ = u b 2^k`,
`σ² = 50 b 4^k`, and `R = 2^k`, for all `b > 0` and `u ≥ 30`,
`-(t² / (2 (σ² + R t / 3))) ≤ -(u b / 4)`. -/
theorem freedman_exp_uncorr_le {k : ℕ} {b u : ℝ} (hb : 0 < b) (hu : 30 ≤ u) :
    -((u * (b * (2 : ℝ) ^ k)) ^ 2) /
        (2 * (50 * (b * (4 : ℝ) ^ k) + (2 : ℝ) ^ k * (u * (b * (2 : ℝ) ^ k)) / 3)) ≤
      -(u * b / 4) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hD : 0 < 2 * (50 * (b * (4 : ℝ) ^ k) +
      (2 : ℝ) ^ k * (u * (b * (2 : ℝ) ^ k)) / 3) := by positivity
  rw [div_le_iff₀ hD, h4]
  have hpos : 0 ≤ u * (b * (2 : ℝ) ^ k) ^ 2 := by positivity
  have hu30 : 0 ≤ u - 30 := by linarith
  have hmul : 0 ≤ (u - 30) * (u * (b * (2 : ℝ) ^ k) ^ 2) := mul_nonneg hu30 hpos
  have hid : -(u * b / 4) *
      (2 * (50 * (b * ((2 : ℝ) ^ k) ^ 2) + (2 : ℝ) ^ k * (u * (b * (2 : ℝ) ^ k)) / 3)) -
      -((u * (b * (2 : ℝ) ^ k)) ^ 2) =
      (5 / 6 : ℝ) * ((u - 30) * (u * (b * (2 : ℝ) ^ k) ^ 2)) := by ring
  nlinarith

/-- `(A ⊗ₖ 1) * B` traced equals `(A * partialTraceB B).trace`. -/
theorem trace_kronecker_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : CMatrix α) (B : CMatrix (α × β)) :
    ((A ⊗ₖ (1 : CMatrix β)) * B).trace = (A * QIT.partialTraceB B).trace := by
  calc ((A ⊗ₖ (1 : CMatrix β)) * B).trace
      = ∑ a₁ : α, ∑ b : β, ∑ a₂ : α, A a₁ a₂ * B (a₂, b) (a₁, b) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ a₁ : α, ∑ a₂ : α, ∑ b : β, A a₁ a₂ * B (a₂, b) (a₁, b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (A * QIT.partialTraceB B).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QIT.partialTraceB, Finset.mul_sum]

/-- `(1 ⊗ₖ A) * B` traced equals `(A * partialTraceA B).trace`. -/
theorem trace_one_kronecker_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : CMatrix β) (B : CMatrix (α × β)) :
    (((1 : CMatrix α) ⊗ₖ A) * B).trace = (A * QIT.partialTraceA B).trace := by
  calc (((1 : CMatrix α) ⊗ₖ A) * B).trace
      = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, A b₁ b₂ * B (a, b₂) (a, b₁) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kronecker_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ a) hm
    _ = ∑ b₁ : β, ∑ a : α, ∑ b₂ : β, A b₁ b₂ * B (a, b₂) (a, b₁) := Finset.sum_comm
    _ = ∑ b₁ : β, ∑ b₂ : β, ∑ a : α, A b₁ b₂ * B (a, b₂) (a, b₁) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (A * QIT.partialTraceA B).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QIT.partialTraceA, Finset.mul_sum]

/-- Linearity of `reQuad` over finite sums. -/
theorem reQuad_sum {α ι : Type*} [Fintype ι] (s : Finset α) (A : α → CMatrix ι)
    (z : EuclideanSpace ℂ ι) :
    reQuad (∑ i ∈ s, A i) z = ∑ i ∈ s, reQuad (A i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reQuad_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reQuad_add, ih]

end LAppUncorrectedAAux

/-! ### Weight algebra for `[H14]` (3)–(5): bounding `R_s S_B R_s` on `Good` -/

section WeightAlgebra

/-- **Core algebraic identity and bound** (`sampling.tex` `app:counts`:
`C_s^v S_s^v C_s^v = (C_s^v - (C_s^v)²)/a ⪯ (4 a)⁻¹ I`): for any Hermitian `X`, `a > 0`, and
`1 + a X ≻ 0`, putting `C = (1 + a X)⁻¹` gives `C X C ⪯ (4 a)⁻¹ I`. -/
theorem inv_one_add_mul_mul_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : CMatrix ι} {a : ℝ} (ha : 0 < a) (hpos : (1 + (a : ℂ) • X).PosDef) :
    (1 + (a : ℂ) • X)⁻¹ * X * (1 + (a : ℂ) • X)⁻¹ ≤
      (((4 * a)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) := by
  let C : CMatrix ι := (1 + (a : ℂ) • X)⁻¹
  have hunit : IsUnit (1 + (a : ℂ) • X).det := (Matrix.isUnit_iff_isUnit_det _).1 hpos.isUnit
  have hmul : C * (1 + (a : ℂ) • X) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hmulC : (a : ℂ) • (C * X * C) = C - C * C := by
    have h1 : C * C + (a : ℂ) • (C * X * C) = C := by
      calc C * C + (a : ℂ) • (C * X * C)
          = (C * (1 + (a : ℂ) • X)) * C := by
            simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
              Matrix.smul_mul]
        _ = C := by rw [hmul, Matrix.one_mul]
    exact eq_sub_of_add_eq' h1
  have hCh : Cᴴ = C := hpos.inv.isHermitian.eq
  have hpsd : (0 : CMatrix ι) ≤ (((4 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) - (a : ℂ) • (C * X * C) := by
    have hsq : (((4 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) - (a : ℂ) • (C * X * C) =
        (C - (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι))ᴴ *
          (C - (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι)) := by
      rw [hmulC, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hCh, Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
      have h22 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (((4 : ℝ)⁻¹ : ℝ) : ℂ) := by
        norm_num
      have hhalf : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • C + (((2 : ℝ)⁻¹ : ℝ) : ℂ) • C = C := by
        rw [← add_smul]
        norm_num
      rw [h22]
      calc (((4 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) - (C - C * C)
          = C * C - C + (((4 : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by abel
        _ = C * C - ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • C + (((2 : ℝ)⁻¹ : ℝ) : ℂ) • C) +
              (((4 : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by rw [hhalf]
        _ = (C * C - (((2 : ℝ)⁻¹ : ℝ) : ℂ) • C) -
              ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • C - (((4 : ℝ)⁻¹ : ℝ) : ℂ) • 1) := by abel
    rw [hsq]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hle : (a : ℂ) • (C * X * C) ≤ (((4 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) :=
    sub_nonneg.1 hpsd
  have hscale := QIT.cMatrix_ofReal_smul_le_smul (inv_nonneg.2 ha.le) hle
  have hl : (a⁻¹ : ℂ) • ((a : ℂ) • (C * X * C)) = C * X * C := by
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul]
  have hr : ((a⁻¹ : ℝ) : ℂ) • ((((4 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι)) =
      (((4 * a)⁻¹ : ℝ) : ℂ) • (1 : CMatrix ι) := by
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [mul_inv, mul_comm]
  rw [← Complex.ofReal_inv] at hl
  rw [hl, hr] at hscale
  exact hscale

/-- Crude operator-norm bound on either part of the shared `v` list:
`‖SiVPart des pat b t r‖ ≤ L · 2^k`. -/
theorem norm_SiVPart_le {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (b : Bool) (t : ℕ) (r : SampleSeq L des) :
    ‖SiVPart des pat b t r‖ ≤ (L : ℝ) * (2 : ℝ) ^ k := by
  unfold SiVPart
  calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), estVPart des pat b j (r j)‖
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), ‖estVPart des pat b j (r j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨x, hx, hxq⟩ := exists_unit_abs_reQuad_eq_norm (estVPart_isHermitian des pat b j (r j))
        rw [← hxq, reQuad_def]
        have hm : estVPart des pat b j (r j) =
            maskedEst des pat true (fun i => decide (pat i = b)) j (r j) := by
          unfold estVPart maskedEst
          by_cases h : pat j = b <;> simp [h]
        rw [hm]
        have hb := abs_re_quad_maskedEst_le des pat true (fun i => decide (pat i = b)) j (r j)
          (WithLp.ofLp x)
        have hnorm : ∑ a, ‖WithLp.ofLp x a‖ ^ 2 = 1 := by
          rw [← LAppGoodSamplesAux.re_star_dotProduct_self,
            LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hx, Complex.one_re]
        rwa [hnorm, mul_one] at hb
    _ = ((Finset.univ.filter fun j : Fin L => (j : ℕ) < t).card : ℝ) * (2 : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * (2 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- **Sandwiched `B`-part bound on `Good`** (`[H14]` (3)–(5)): on `Good des pat T₀ K`,
`R_s S_B R_s ⪯ (1 / (2 λ) + (25 / 4) K) T₀ I`, where `S_B = SiVPart des pat true s r` is the
conjugated `B` contribution to `S_s^v` and `R_s = Rv des pat a s r`. -/
theorem Rv_mul_SiVPart_mul_Rv_le_on_good {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {a T₀ K lam : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀) (hK : 0 ≤ K) (hlam8 : lam ≤ 1 / 8)
    (hlam_eq : a * T₀ = lam) (hKlam : K * lam ≤ 1 / 4)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (s : Fin L) :
    Rv des pat a s r * SiVPart des pat true s r * Rv des pat a s r ≤
      (((1 / (2 * lam) + (25 / 4 : ℝ) * K) * T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have hlam_pos : 0 < lam := hlam_eq ▸ mul_pos ha hT₀
  set Cv := Cv des pat a s r
  set Rv := Rv des pat a s r
  set Sv := Si des pat .v s r
  set SA := SiVPart des pat false s r
  set SB := SiVPart des pat true s r
  have hSA_ge : ((-(K * T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ SA :=
    Good.SiVPart_ge hr false s
  have hSB_le : SB ≤ Sv + ((K * T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have hsplit : Sv = SA + SB := Si_v_eq_add_SiVPart des pat s r
    rw [Matrix.le_iff] at hSA_ge ⊢
    convert hSA_ge using 1
    rw [hsplit]
    push_cast
    rw [neg_smul]
    abel
  have hRv_h : Rvᴴ = Rv := (normWeight_isHermitian (Ci_isHermitian des pat a .v s r)).eq
  have hconj : Rv * SB * Rv ≤ Rv * Sv * Rv + ((K * T₀ : ℝ) : ℂ) • (Rv * Rv) := by
    rw [Matrix.le_iff] at hSB_le ⊢
    have h := hSB_le.conjTranspose_mul_mul_same Rv
    rw [hRv_h] at h
    convert h using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hα : a * (K * T₀) ≤ 1 / 4 := by
    calc a * (K * T₀) = K * (a * T₀) := by ring
      _ = K * lam := by rw [hlam_eq]
      _ ≤ 1 / 4 := hKlam
  have hCv_eq : Cv = (1 + (a : ℂ) • Sv)⁻¹ := Ci_eq_inv_on_good des pat ha.le hα hr .v s
  have hpos : (1 + (a : ℂ) • Sv).PosDef :=
    posDef_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4)
      (one_add_Si_ge_on_good des pat ha.le hα hr .v s)
  have hCSC : Cv * Sv * Cv ≤ (((4 * a)⁻¹ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    rw [hCv_eq]
    exact inv_one_add_mul_mul_inv_le ha hpos
  have havg_pos : 0 < (avg Cv).re := re_avg_pos (Cv_posDef des pat a s r)
  have havg_ge : (1 + 2 * lam)⁻¹ ≤ (avg Cv).re :=
    avg_Ci_ge des pat a ha.le hlam_pos.le hbd .v s r
  have hinv_le : ((avg Cv).re)⁻¹ ≤ 1 + 2 * lam := by
    have h := inv_anti₀ (by positivity : (0 : ℝ) < (1 + 2 * lam)⁻¹) havg_ge
    rwa [inv_inv] at h
  have hinv_sq : (((avg Cv).re)⁻¹) ^ 2 ≤ 2 := by
    have h0 : 0 ≤ ((avg Cv).re)⁻¹ := inv_nonneg.2 havg_pos.le
    nlinarith
  have hRSR : Rv * Sv * Rv ≤ ((1 / (2 * lam) * T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have hRv_eq : Rv = ((((avg Cv).re)⁻¹ : ℝ) : ℂ) • Cv := by
      show normWeight Cv = _
      rw [normWeight, Complex.ofReal_inv]
    have hmul : Rv * Sv * Rv = (((((avg Cv).re)⁻¹) ^ 2 : ℝ) : ℂ) • (Cv * Sv * Cv) := by
      rw [hRv_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, sq]
    rw [hmul]
    refine (QIT.cMatrix_ofReal_smul_le_smul (sq_nonneg _) hCSC).trans ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    refine LAppGoodSamplesAux.smul_one_le_smul_one ?_
    calc (((avg Cv).re)⁻¹) ^ 2 * (4 * a)⁻¹ ≤ 2 * (4 * a)⁻¹ :=
          mul_le_mul_of_nonneg_right hinv_sq (by positivity)
      _ = 1 / (2 * lam) * T₀ := by
          rw [← hlam_eq]
          field_simp [ha.ne', hT₀.ne']
          ring
  have hRR : Rv * Rv ≤ ((25 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have hRn : ‖Rv‖ ≤ 5 / 2 :=
      (norm_Rv_le des pat a ha.le hlam_pos.le hbd s r).trans (by linarith)
    have hRRh : (Rv * Rv).IsHermitian := by
      show (Rv * Rv)ᴴ = Rv * Rv
      rw [Matrix.conjTranspose_mul, hRv_h]
    have hRRn : ‖Rv * Rv‖ ≤ 25 / 4 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Rv])
    have hle := (neg_smul_one_le_of_norm_le hRRh hRRn).2
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hle
    exact hle
  have hKT : ((K * T₀ : ℝ) : ℂ) • (Rv * Rv) ≤
      ((((25 / 4 : ℝ) * K) * T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have h := QIT.cMatrix_ofReal_smul_le_smul (mul_nonneg hK hT₀.le) hRR
    rw [smul_smul, ← Complex.ofReal_mul] at h
    convert h using 3
    ring
  calc Rv * SB * Rv
      ≤ Rv * Sv * Rv + ((K * T₀ : ℝ) : ℂ) • (Rv * Rv) := hconj
    _ ≤ ((1 / (2 * lam) * T₀ : ℝ) : ℂ) • 1 + ((((25 / 4 : ℝ) * K) * T₀ : ℝ) : ℂ) • 1 :=
        add_le_add hRSR hKT
    _ = (((1 / (2 * lam) + (25 / 4 : ℝ) * K) * T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
        rw [← add_smul, ← Complex.ofReal_add]
        congr 2
        ring

end WeightAlgebra

/-! ### Unweighted ordinary-selection and directional-test devices (`[H14]` (1)–(2)) -/

section UnsampDevice

variable {k L : ℕ}

/-- Slot mask selecting all box-`B` slots strictly before `s` (`t < s ∧ pat t = true`). -/
def uncorrMask (pat : Fin L → Bool) (s : Fin L) : Fin L → Bool :=
  fun t => decide ((t : ℕ) < (s : ℕ) ∧ pat t = true)

theorem uncorrMask_eq_true (pat : Fin L → Bool) (s t : Fin L) :
    uncorrMask pat s t = true ↔ (t : ℕ) < (s : ℕ) ∧ pat t = true := by
  simp [uncorrMask]

theorem uncorrMask_self (pat : Fin L → Bool) (s : Fin L) :
    uncorrMask pat s s = false := by
  simp [uncorrMask]

theorem uncorrMask_inList_v (pat : Fin L → Bool) (s t : Fin L) :
    uncorrMask pat s t = true → inList pat .v t = true := by
  intro _; rfl

/-- Unweighted ordinary-selection step Kraus operator on register `i` (acting AFTER `sampleDevice`):
splits unsampled (`none`) masked slots projectively into ordinary (`.survive`) and non-ordinary
(`.discard`) without any `C_i / 2` filter. -/
def unsampStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (mask : Fin L → Bool)
    (i : Fin L) : SurvRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard     => if mask i then 1 - ordPairOp (pat i) 1 else 1
  | .survive     => if mask i then ordPairOp (pat i) 1 else 0

/-- Full Kraus operator of `sampleDevice` followed by unweighted ordinary selection at slot `i`. -/
def unsampKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (mask : Fin L → Bool)
    (i : Fin L) (x : SurvRec des) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  unsampStepKraus des pat mask i x * regKraus des x.sample

/-- **Fiber completeness of `unsampStepKraus`**: at every slot `j` and fixed sample sequence `r`,
the step Kraus operators over `{x | x.sample = r j}` satisfy `∑ K_x† K_x = 1`. -/
theorem unsampStepKraus_fiber_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (mask : Fin L → Bool) (j : Fin L) (r : SampleSeq L des) :
    ∑ x ∈ Finset.univ.filter (fun x : SurvRec des => x.sample = r j),
        (unsampStepKraus des pat mask j x)ᴴ * unsampStepKraus des pat mask j x = 1 := by
  cases h : r j with
  | some p =>
    rcases p with ⟨ku, kv⟩
    have hf : Finset.univ.filter (fun x : SurvRec des => x.sample = some (ku, kv)) =
        {.sampled ku kv} := by
      ext x; cases x <;> simp [SurvRec.sample]
    rw [hf, Finset.sum_singleton]
    simp [unsampStepKraus]
  | none =>
    have hf : Finset.univ.filter (fun x : SurvRec des => x.sample = none) =
        {.discard, .survive} := by
      ext x; cases x <;> simp [SurvRec.sample]
    rw [hf, Finset.sum_pair (by rintro ⟨⟩)]
    unfold unsampStepKraus
    cases hm : mask j
    · simp
    · simp only [if_true]
      have hPh : (ordPairOp (k := k) (pat j) 1)ᴴ = ordPairOp (pat j) 1 :=
        (ordPairOp_one_isHermitian (pat j)).eq
      have hPp : ordPairOp (k := k) (pat j) 1 * ordPairOp (pat j) 1 = ordPairOp (pat j) 1 :=
        ordPairOp_one_mul (pat j) 1
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]
      abel

/-- Completeness of `unsampKraus` at every slot `i`. -/
theorem unsampKraus_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (mask : Fin L → Bool)
    (i : Fin L) :
    ∑ x : SurvRec des, (unsampKraus des pat mask i x)ᴴ * unsampKraus des pat mask i x = 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun x : SurvRec des => x.sample) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : SampleRec des,
      ∑ x ∈ Finset.univ.filter (fun x : SurvRec des => x.sample = y),
          (unsampKraus des pat mask i x)ᴴ * unsampKraus des pat mask i x =
        (regKraus des y)ᴴ * regKraus des y := by
    intro y
    have heq : ∀ x ∈ Finset.univ.filter (fun x : SurvRec des => x.sample = y),
        (unsampKraus des pat mask i x)ᴴ * unsampKraus des pat mask i x =
          (regKraus des y)ᴴ *
            ((unsampStepKraus des pat mask i x)ᴴ * unsampStepKraus des pat mask i x) *
            regKraus des y := by
      intro x hx
      have hxy : x.sample = y := (Finset.mem_filter.mp hx).2
      simp only [unsampKraus, hxy, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, ← Finset.mul_sum,
      unsampStepKraus_fiber_complete des pat mask i (fun _ => y), Matrix.mul_one]
  simp_rw [hfib]
  exact regKraus_complete des

/-- **The unweighted ordinary-selection record device**: runs `sampleDevice` followed by the
projective split `{ordPairOp, 1 - ordPairOp}` on unsampled masked slots. -/
def unsampDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (mask : Fin L → Bool) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SurvRec des) where
  kraus j _ x := unsampKraus des pat mask j x
  adapted j := Records.dependsBefore_const j _
  complete j _ := unsampKraus_complete des pat mask j
  nonempty _ := ⟨.discard⟩

theorem unsampDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (mask : Fin L → Bool) :
    RefinesSample des (unsampDevice des pat mask) (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : SurvRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [SurvRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [unsampDevice, unsampKraus, unsampStepKraus, SurvRec.sample]

/-- Full Kraus operator of `sampleDevice` + unweighted ordinary selection + single-register binary
test `Z` on list `ℓ` at slot `i`. -/
def unsampDirKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (mask : Fin L → Bool) (Z : CMatrix (TC.Dat k)) (i : Fin L) (x : DirTestRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  dirTestStepKraus des pat ℓ Z i x * unsampKraus des pat mask i x.toSurv

theorem unsampDirKraus_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (mask : Fin L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (i : Fin L) :
    ∑ x : DirTestRec des,
        (unsampDirKraus des pat ℓ mask Z i x)ᴴ * unsampDirKraus des pat ℓ mask Z i x = 1 := by
  have hZe : (effTest pat ℓ i Z).PosSemidef := by
    unfold effTest; split_ifs
    · exact LAppCountsDirAux.posSemidef_transpose hZ
    · exact hZ
  have hZetr : (effTest pat ℓ i Z).trace.re ≤ 1 := by
    unfold effTest; split_ifs
    · simpa [Matrix.trace_transpose] using hZtr
    · exact hZtr
  have htest :
      (dirTestStepKraus des pat ℓ Z i .survMiss)ᴴ * dirTestStepKraus des pat ℓ Z i .survMiss +
        (dirTestStepKraus des pat ℓ Z i .survHit)ᴴ * dirTestStepKraus des pat ℓ Z i .survHit =
      ordPairOp (pat i) 1 := by
    simp only [dirTestStepKraus, ordPairOp_conjTranspose, liftList_conjTranspose, ← ordPairOp_mul,
      ← liftList_mul, ← ordPairOp_add, ← liftList_add, cfc_sqrt_test_complete hZe hZetr,
      liftList_one]
  have hS : ordPairOp (pat i) 1 * unsampKraus des pat mask i .survive =
      unsampKraus des pat mask i .survive := by
    simp only [unsampKraus, unsampStepKraus]
    split_ifs
    · rw [← Matrix.mul_assoc, ordPairOp_one_mul]
    · simp
  let S := unsampKraus des pat mask i .survive
  let A := dirTestStepKraus des pat ℓ Z i .survMiss
  let B := dirTestStepKraus des pat ℓ Z i .survHit
  have hcomb : (A * S)ᴴ * (A * S) + (B * S)ᴴ * (B * S) = Sᴴ * S := by
    calc (A * S)ᴴ * (A * S) + (B * S)ᴴ * (B * S)
        = Sᴴ * ((Aᴴ * A + Bᴴ * B) * S) := by
          simp only [Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = Sᴴ * (ordPairOp (pat i) 1 * S) := by rw [htest]
      _ = Sᴴ * S := by rw [hS]
  rw [sum_dirTestRec, ← unsampKraus_complete des pat mask i, sum_survRec]
  simp only [unsampDirKraus, DirTestRec.toSurv]
  have h1 : ∀ ku kv, dirTestStepKraus des pat ℓ Z i (.sampled ku kv) = 1 := fun _ _ => rfl
  have h2 : dirTestStepKraus des pat ℓ Z i .discard = 1 := rfl
  simp only [h1, h2, Matrix.one_mul]
  rw [add_assoc]
  exact congrArg (_ + ·) hcomb

/-- **The unweighted directional-test record device** (`[H14]` (2)): runs `unsampDevice` followed
by `dirTestStepKraus` on the unsampled ordinary masked slots. -/
def unsampDirDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (mask : Fin L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => DirTestRec des) where
  kraus j _ x := unsampDirKraus des pat ℓ mask Z j x
  adapted j := Records.dependsBefore_const j _
  complete j _ := unsampDirKraus_complete des pat ℓ mask hZ hZtr j
  nonempty _ := ⟨.discard⟩

theorem unsampDirDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (mask : Fin L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef)
    (hZtr : Z.trace.re ≤ 1) :
    RefinesSample des (unsampDirDevice des pat ℓ mask hZ hZtr) (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : DirTestRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [unsampDirDevice, unsampDirKraus, dirTestStepKraus, unsampKraus, unsampStepKraus,
    DirTestRec.toSurv, SurvRec.sample]

section OutputFactorization

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- Joint unweighted ordinary-selection operator on `LC.OmegaOut` (applied after `recFinal`). -/
def unsampOut (des : Design (TC.Dat k)) (mask : Fin P.L → Bool) (rs : Fin P.L → SurvRec des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun j => unsampStepKraus des P.pattern mask j (rs j)

/-- The unweighted-selection output factors as `unsampOut` applied to `recFinal`. -/
theorem devFinal_unsamp_eq (des : Design (TC.Dat k)) (mask : Fin P.L → Bool)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (rs : Fin P.L → SurvRec des) :
    devFinal P (unsampDevice des P.pattern mask) VA VB ψ rs =
      unsampOut P R des mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample) := by
  rw [devFinal_eq, recFinal, devFinal_eq, Matrix.mulVec_mulVec]
  congr 1
  exact envTensorOut_mul P R
    (fun j => unsampStepKraus des P.pattern mask j (rs j))
    (fun j => regKraus des (rs j).sample)

/-- The unweighted directional-test output factors as `dirTestOut` applied to `devFinal` of
`unsampDevice`. -/
theorem devFinal_unsampDir_eq (des : Design (TC.Dat k)) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (rd : Fin P.L → DirTestRec des) :
    devFinal P (unsampDirDevice des P.pattern ℓ mask hZ hZtr) VA VB ψ rd =
      dirTestOut P R des ℓ Z rd *ᵥ
        devFinal P (unsampDevice des P.pattern mask) VA VB ψ (fun j => (rd j).toSurv) := by
  rw [devFinal_eq, devFinal_eq, Matrix.mulVec_mulVec]
  congr 1
  exact envTensorOut_mul P R
    (fun j => dirTestStepKraus des P.pattern ℓ Z j (rd j))
    (fun j => unsampKraus des P.pattern mask j (rd j).toSurv)

end OutputFactorization

end UnsampDevice

/-! ### Directional martingale and Freedman tail (`[H14]` (2)) -/

section Martingale

variable {k L : ℕ}

/-- **Martingale increment** (`sampling.tex` `app:counts`, `[H14]` (2)): at each masked slot `i`,
the unweighted directional hit indicator minus the matching shadow estimate `Re (z† X_i z)` on
list `ℓ`. -/
def uncorrDiff (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (mask : Fin L → Bool) (z : TC.Dat k → ℂ) (i : Fin L) (r : Fin L → DirTestRec des) : ℝ :=
  if mask i then
    hitIndicator (r i) - (star z ⬝ᵥ (est des pat ℓ i (r i).sample *ᵥ z)).re
  else 0

theorem uncorrDiff_dependsUpTo (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (mask : Fin L → Bool) (z : TC.Dat k → ℂ) (i : Fin L) :
    Records.DependsUpTo i (uncorrDiff des pat ℓ mask z i) :=
  fun _ _ h => by simp only [uncorrDiff, h i le_rfl]

/-- Pointwise bound on `uncorrDiff`: `|Δ_i| ≤ 2^k` (since `hitIndicator` and `est` are mutually
exclusive and `1 ≤ 2^k`). -/
theorem abs_uncorrDiff_le (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (mask : Fin L → Bool) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin L)
    (r : Fin L → DirTestRec des) :
    |uncorrDiff des pat ℓ mask z i r| ≤ (2 : ℝ) ^ k := by
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  unfold uncorrDiff
  by_cases hm : mask i = true
  · rw [if_pos hm]
    cases hx : r i with
    | sampled ku kv =>
      have hhit : hitIndicator (DirTestRec.sampled ku kv : DirTestRec des) = 0 := by
        simp [hitIndicator]
      rw [hhit, zero_sub, abs_neg, est_eq_maskedEst]
      have hb := abs_re_quad_maskedEst_le des pat (decide (ℓ = .v)) (inList pat ℓ) i
        (DirTestRec.sampled ku kv : DirTestRec des).sample z
      have hnorm : ∑ a, ‖z a‖ ^ 2 = 1 := by
        rw [← LAppGoodSamplesAux.re_star_dotProduct_self, hz, Complex.one_re]
      rwa [hnorm, mul_one] at hb
    | discard =>
      simp [hitIndicator, DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample]
    | survMiss =>
      simp [hitIndicator, DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample]
    | survHit =>
      simpa [hitIndicator, DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample] using h1le
  · rw [if_neg hm, abs_zero]
    positivity

/-- On `uncorrMask pat s` and list `.v`, the masked sum of `est` is exactly `SiVPart pat true s`. -/
theorem sum_est_uncorrMask (des : Design (TC.Dat k)) (pat : Fin L → Bool) (s : Fin L)
    (r : SampleSeq L des) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => uncorrMask pat s i = true),
        est des pat .v i (r i) =
      SiVPart des pat true s r := by
  unfold SiVPart estVPart
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (i : ℕ) < (s : ℕ)
  · by_cases h2 : pat i = true
    · simp [uncorrMask, h1, h2, est_v]
    · simp [uncorrMask, h1, h2]
  · simp [uncorrMask, h1]

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (des : Design (TC.Dat k))
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
  (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)

/-- **Exact conditional hit probability** for `unsampDirDevice`: on a masked slot `i`, the
conditional probability of being unsampled, ordinary, and passing the directional test equals
`(2 * prefixMass)⁻¹ * Re (z† ρ_eff z)` (matching the conditional shadow mean by the fair coin). -/
theorem unsampDir_prob_eq (ℓ : SampleList) (mask : Fin P.L → Bool)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := unsampDirDevice des P.pattern ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    let ρ_eff := match ℓ with
      | .uA => QIT.partialTraceB pair
      | .uB => QIT.partialTraceB pair
      | .v  => if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair
    Q.condProb i {r' | r' i = .survHit} r =
      if mask i then
        (2 * Q.prefixMass i r)⁻¹ * (star z ⬝ᵥ (ρ_eff *ᵥ z)).re
      else 0 := by
  intro hZ hZtr dev Q pair ρ_eff
  rw [Records.condProb_next_eq, devLaw_prefixMass_succ]
  by_cases hm : mask i = true
  · rw [if_pos hm]
    let z_eff : TC.Dat k → ℂ := if ℓ = .v ∧ P.pattern i = true then star z else z
    have hzeff : star z_eff ⬝ᵥ z_eff = 1 := by
      dsimp only [z_eff]; split_ifs
      · rwa [star_star, dotProduct_comm]
      · exact hz
    let Z_eff : CMatrix (TC.Dat k) := Matrix.vecMulVec z_eff (star z_eff)
    have hZeff_h : Z_effᴴ = Z_eff := (Matrix.posSemidef_vecMulVec_self_star z_eff).isHermitian.eq
    have hZeff_sq : Z_eff * Z_eff = Z_eff := by
      simp only [Z_eff, Matrix.vecMulVec_mul_vecMulVec, hzeff, one_smul]
    have hK : dev.kraus i r .survHit =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp (P.pattern i) (liftList ℓ Z_eff) := by
      show dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z (star z)) i .survHit *
          (unsampStepKraus des P.pattern mask i .survive * regKraus des none) = _
      rw [dirTestStepKraus_vecMulVec_hit des P.pattern ℓ hz i]
      simp only [unsampStepKraus, hm, if_true]
      rw [← Matrix.mul_assoc, ordPairOp_mul_one, ordPairOp_mul_regKraus_none]
    have hKK : (dev.kraus i r .survHit)ᴴ * dev.kraus i r .survHit =
        ((2 : ℝ) : ℂ)⁻¹ • ordPairOp (P.pattern i) (liftList ℓ Z_eff) := by
      rw [hK, Matrix.conjTranspose_smul, ordPairOp_conjTranspose, liftList_conjTranspose,
        hZeff_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← ordPairOp_mul, ← liftList_mul,
        hZeff_sq]
      congr 1
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
    have htr : ((dev.kraus i r .survHit)ᴴ * dev.kraus i r .survHit *
        regState (X := Fin D × P.Mem) (R := R) i
          (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace.re =
        2⁻¹ * (star z ⬝ᵥ (ρ_eff *ᵥ z)).re := by
      rw [hKK, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_ordPairOp_mul_regState P i (liftList ℓ Z_eff)]
      have hpair : (liftList ℓ Z_eff * pair).trace = star z ⬝ᵥ (ρ_eff *ᵥ z) := by
        cases ℓ with
        | uA =>
          simp only [liftList, LAppUncorrectedAAux.trace_kronecker_one_mul, z_eff, Z_eff, ρ_eff,
            reduceCtorEq, false_and, ↓reduceIte]
          rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
        | uB =>
          simp only [liftList, LAppUncorrectedAAux.trace_kronecker_one_mul, z_eff, Z_eff, ρ_eff,
            reduceCtorEq, false_and, ↓reduceIte]
          rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
        | v =>
          cases hpat : P.pattern i
          · simp only [liftList, LAppUncorrectedAAux.trace_one_kronecker_mul, z_eff, Z_eff, ρ_eff,
              hpat, and_false, ↓reduceIte, Bool.false_eq_true]
            rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
          · simp only [liftList, LAppUncorrectedAAux.trace_one_kronecker_mul, z_eff, Z_eff, ρ_eff,
              hpat, and_self, ↓reduceIte]
            have hT : Matrix.vecMulVec (star z) (star (star z)) =
                (Matrix.vecMulVec z (star z))ᵀ := by
              rw [Matrix.transpose_vecMulVec, star_star]
            rw [hT, ← Matrix.trace_transpose ((Matrix.vecMulVec z (star z))ᵀ * QIT.partialTraceA pair),
              Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      rw [hpair, show ((2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [htr, show (2 * Q.prefixMass i r)⁻¹ = 2⁻¹ * (Q.prefixMass i r)⁻¹ by rw [mul_inv]]
    ring
  · rw [if_neg hm]
    have hK : dev.kraus i r .survHit = 0 := by
      show dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z (star z)) i .survHit *
          (unsampStepKraus des P.pattern mask i .survive * regKraus des none) = 0
      simp [unsampStepKraus, hm]
    simp [hK]

/-- **Martingale property (`[H14]` (2))**: by the fair coin, `uncorrDiff` has conditional mean `0`
at every slot `i` and every past `r`. -/
theorem condExp_uncorrDiff_eq_zero (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := unsampDirDevice des P.pattern ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.condExp i (uncorrDiff des P.pattern ℓ mask z i) r = 0 := by
  intro hZ hZtr dev Q
  by_cases hm : mask i = true
  · have hfn : uncorrDiff des P.pattern ℓ mask z i = fun r' =>
        ({r'' : Fin P.L → DirTestRec des | r'' i = .survHit}).indicator (fun _ => (1 : ℝ)) r' -
          weightedTraceEst des P.pattern 0 ℓ (Matrix.vecMulVec z (star z)) i
            (fun j => (r' j).sample) := by
      funext r'
      simp only [uncorrDiff, hm, if_true, hitIndicator_eq_indicator,
        weightedTraceEst_vecMulVec, LAppUncorrectedAAux.Ci_zero_step, Matrix.one_mulVec]
    rw [hfn, Q.condExp_sub]
    have h1 : Q.condExp i
        (({r'' : Fin P.L → DirTestRec des | r'' i = .survHit}).indicator fun _ => (1 : ℝ)) r =
        Q.condProb i {r'' | r'' i = .survHit} r := rfl
    rw [h1, unsampDir_prob_eq P des VA VB hA hB ψ hψ ℓ mask hz i r]
    have h2 := condExp_weightedTraceEst_of_refinesSample P des dev (fun _ x => x.sample)
      VA VB hA hB ψ hψ (unsampDirDevice_refinesSample des P.pattern ℓ mask hZ hZtr)
      0 ℓ (Matrix.vecMulVec z (star z)) i r
    rw [if_pos hm]
    change _ - (devLaw P dev VA VB hA hB ψ hψ).condExp i
        (fun r' => weightedTraceEst des P.pattern 0 ℓ (Matrix.vecMulVec z (star z)) i
          (fun j => (r' j).sample)) r = 0
    rw [h2, if_pos (hmask i hm)]
    dsimp only
    rw [LAppUncorrectedAAux.Ci_zero_step, Matrix.one_mul, Matrix.mul_one]
    apply sub_eq_zero.2
    congr 1
    congr 1
    symm
    rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rfl
  · have hfn : uncorrDiff des P.pattern ℓ mask z i = fun _ => (0 : ℝ) := by
      funext r'; simp [uncorrDiff, hm]
    rw [hfn]
    by_cases h0 : Q.prefixMass i r = 0
    · exact Q.condExp_of_prefixMass_eq_zero h0 _
    · exact Q.condExp_const_of_ne h0 0

/-- **Conditional second-moment bound**: `E[Δ_i² | before i] ≤ 25` on masked slots and `0` off
them (combining `hitIndicator ^ 2 ≤ 1` with `condExp_weightedTraceEst_sq_le` at `a = 0`). -/
theorem condExp_uncorrDiff_sq_le (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := unsampDirDevice des P.pattern ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.condExp i (fun r' => uncorrDiff des P.pattern ℓ mask z i r' ^ 2) r ≤
      if mask i then 25 else 0 := by
  intro hZ hZtr dev Q
  by_cases hm : mask i = true
  · rw [if_pos hm]
    have hfn : (fun r' => uncorrDiff des P.pattern ℓ mask z i r' ^ 2) = fun r' =>
        hitIndicator (r' i) ^ 2 +
          weightedTraceEst des P.pattern 0 ℓ (Matrix.vecMulVec z (star z)) i
            (fun j => (r' j).sample) ^ 2 := by
      funext r'
      simp only [uncorrDiff, hm, if_true, weightedTraceEst_vecMulVec,
        LAppUncorrectedAAux.Ci_zero_step, Matrix.one_mulVec]
      cases h : r' i <;> simp [hitIndicator, DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample]
    rw [hfn, Q.condExp_add]
    have h1 : Q.condExp i (fun r' => hitIndicator (r' i) ^ 2) r ≤ 1 :=
      Q.condExp_le_const zero_le_one
        (fun r' => by
          have h0 := hitIndicator_nonneg (r' i)
          have h1' := hitIndicator_le_one (r' i)
          nlinarith) r
    have hmar := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample)
      VA VB hA hB ψ hψ (unsampDirDevice_refinesSample des P.pattern ℓ mask hZ hZtr) ℓ
    have h2 : Q.condExp i
        (fun r' => weightedTraceEst des P.pattern 0 ℓ (Matrix.vecMulVec z (star z)) i
          (fun j => (r' j).sample) ^ 2) r ≤ 24 := by
      simpa only [hmask i hm, if_true] using
        condExp_weightedTraceEst_sq_le des Q (fun _ x => x.sample) P.pattern 0 ℓ hmar hZ hZtr i r
    linarith
  · rw [if_neg hm]
    have hfn : (fun r' => uncorrDiff des P.pattern ℓ mask z i r' ^ 2) = fun _ => (0 : ℝ) := by
      funext r'; simp [uncorrDiff, hm]
    rw [hfn]
    exact Q.condExp_le_const le_rfl (fun _ => le_rfl) r

/-- **Freedman tail for the unweighted directional martingale (`[H14]` (2))**: for any list `ℓ`,
mask inside `ℓ`, unit vector `z`, `d ≥ 0`, and variance budget `25 · #{mask} ≤ σ²`, the deviation
between the unweighted directional hit count and the matching masked shadow sum exceeds `d` with
probability at most `2 exp(-d² / (2 (σ² + 2^k d / 3)))`. -/
theorem uncorr_martingale_tail (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1)
    {d σ2 : ℝ} (hd : 0 ≤ d)
    (hσ : 25 * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) ≤ σ2) :
    let hZ : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star _
    let hZtr : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm,
        LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz, Complex.one_re]
    let dev := unsampDirDevice des P.pattern ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | d ≤ |(hitCount r : ℝ) -
          reQuad (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true),
            est des P.pattern ℓ i (r i).sample) z|} ≤
      ENNReal.ofReal (2 * Real.exp (-(d ^ 2) / (2 * (σ2 + (2 : ℝ) ^ k * d / 3)))) := by
  intro hZ hZtr dev Q
  have hz' : star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 :=
    LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz
  let Δ : Fin P.L → (Fin P.L → DirTestRec des) → ℝ :=
    uncorrDiff des P.pattern ℓ mask (WithLp.ofLp z)
  let V : Fin P.L → (Fin P.L → DirTestRec des) → ℝ :=
    fun i _ => if mask i then 25 else 0
  have hzero : ∀ r : Fin P.L → DirTestRec des, (∃ i, mask i = false ∧ r i = .survHit) →
      Q.law r = 0 := by
    rintro r ⟨i, hmi, hri⟩
    by_contra hne
    have hpos : 0 < Q.mass r := (Q.mass_pos_iff r).2 hne
    have hKi : dev.kraus i r (r i) = 0 := by
      show dirTestStepKraus des P.pattern ℓ _ i (r i) *
          (unsampStepKraus des P.pattern mask i (r i).toSurv * regKraus des (r i).sample) = 0
      simp [hri, DirTestRec.toSurv, unsampStepKraus, hmi]
    have hdev : devOut P R dev r = 0 := by
      ext ω' ω
      simp only [devOut, Matrix.of_apply, Matrix.zero_apply]
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hKi])
      · rfl
    have hmass : Q.mass r = 0 := by
      rw [devLaw_mass, devMass, devFinal_eq, hdev]
      simp
    linarith
  have hsum_V : ∀ r, ∑ i : Fin P.L, V i r ≤ σ2 := fun _ => by
    have : ∑ i : Fin P.L, (if mask i = true then (25 : ℝ) else 0) =
        25 * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact this.trans_le hσ
  have hsub : {r : Fin P.L → DirTestRec des | d ≤ |(hitCount r : ℝ) -
      reQuad (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true),
        est des P.pattern ℓ i (r i).sample) z|} ⊆
      {r | d ≤ |∑ i, Δ i r| ∧ ∑ i, V i r ≤ σ2} ∪ {r | Q.law r = 0} := by
    intro r hr
    by_cases hbad : ∃ i, mask i = false ∧ r i = .survHit
    · exact Or.inr (hzero r hbad)
    · push Not at hbad
      refine Or.inl ⟨?_, hsum_V r⟩
      have heq : ∑ i : Fin P.L, Δ i r = (hitCount r : ℝ) -
          reQuad (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true),
            est des P.pattern ℓ i (r i).sample) z := by
        rw [LAppUncorrectedAAux.reQuad_sum, Finset.sum_filter]
        have hhit : ∑ i : Fin P.L, (if mask i = true then hitIndicator (r i) else 0) =
            (hitCount r : ℝ) := by
          rw [← sum_hitIndicator_eq_hitCount]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases hm : mask i
          · simp [hitIndicator, hbad i hm]
          · simp
        rw [← hhit, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hm : mask i <;> simp [Δ, uncorrDiff, hm, reQuad_def]
      rwa [heq]
  have hnull : Q.law.toOuterMeasure {r | Q.law r = 0} = 0 := by
    rw [Q.toOuterMeasure_eq_ofReal_expect]
    have h0 : Q.expect (({r | Q.law r = 0} : Set _).indicator fun _ => 1) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : Q.law r = 0
      · simp [Records.mass, hr]
      · simp [Set.indicator_of_notMem (show r ∉ {r | Q.law r = 0} from hr)]
    rw [h0, ENNReal.ofReal_zero]
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  rw [hnull, add_zero]
  exact Q.freedman_final_of_le (Δ := Δ) (V := V) d σ2
    (fun i => uncorrDiff_dependsUpTo des P.pattern ℓ mask (WithLp.ofLp z) i)
    (fun i r => condExp_uncorrDiff_eq_zero P des VA VB hA hB ψ hψ ℓ mask hmask hz' i r)
    (fun i r => abs_uncorrDiff_le des P.pattern ℓ mask hz' i r)
    (fun i r => condExp_uncorrDiff_sq_le P des VA VB hA hB ψ hψ ℓ mask hmask hz' i r) hd

/-- **`uncorr_martingale_tail` specialized to `TC.HighParams` and `uncorrMask P.pattern s`**:
for `P.L ≤ 2 m` and `u ≥ 30`, the deviation between the directional hit count on unsampled ordinary
`B` slots `< s` and `z† (SiVPart true s) z` exceeds `u T₀` with probability at most
`2 exp(-u b / 4)`. -/
theorem uncorr_martingale_tail_high {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (s : Fin P.L)
    {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1) {u : ℝ} (hu : 30 ≤ u) :
    let hZ : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star _
    let hZtr : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm,
        LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz, Complex.one_re]
    let dev := unsampDirDevice des P.pattern .v (uncorrMask P.pattern s) hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | u * HP.T₀ ≤ |(hitCount r : ℝ) -
          reQuad (SiVPart des P.pattern true s (fun j => (r j).sample)) z|} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * HP.b / 4))) := by
  have hσ : 25 * ((Finset.univ.filter fun i : Fin P.L =>
      uncorrMask P.pattern s i = true).card : ℝ) ≤ 50 * (HP.b * (4 : ℝ) ^ k) := by
    have hcard : (Finset.univ.filter fun i : Fin P.L => uncorrMask P.pattern s i = true).card ≤
        2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
    have hcardR : ((Finset.univ.filter fun i : Fin P.L =>
        uncorrMask P.pattern s i = true).card : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hcard
    rw [HP.hm] at hcardR
    linarith
  have hd : 0 ≤ u * HP.T₀ := mul_nonneg (by linarith) HP.T₀_pos.le
  have htail := uncorr_martingale_tail P des VA VB hA hB ψ hψ .v (uncorrMask P.pattern s)
    (uncorrMask_inList_v P.pattern s) hz hd hσ
  have hset :
      {r : Fin P.L → DirTestRec des | u * HP.T₀ ≤ |(hitCount r : ℝ) -
        reQuad (SiVPart des P.pattern true s (fun j => (r j).sample)) z|} =
      {r : Fin P.L → DirTestRec des | u * HP.T₀ ≤ |(hitCount r : ℝ) -
        reQuad (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => uncorrMask P.pattern s i = true),
          est des P.pattern .v i (r i).sample) z|} := by
    ext r
    simp only [Set.mem_setOf_eq, sum_est_uncorrMask des P.pattern s (fun j => (r j).sample)]
  rw [hset]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp := Real.exp_le_exp.2 (LAppUncorrectedAAux.freedman_exp_uncorr_le (k := k) HP.b_pos hu)
  simpa only [TC.HighParams.T₀] using mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2)

end Martingale

end

end Indefinite.LApp
